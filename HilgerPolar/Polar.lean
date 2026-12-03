/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import ErgodicPlane.HilgerPlane

/-!
# A polar representation of the Hilger complex plane (§2, eq. (2.1))

This file formalizes Section 2 (up to eq. (2.1) and the Jacobian `dz_p`) of
Billy J. Jackson, John M. Davis, and Dylan Poulsen, *A Polar Representation of the Hilger
Complex Plane*, International Journal of Difference Equations **15** (2020), no. 2, 419–427.

The Hilger real part `Re_h`, imaginary part `Im_h`, and the Hilger plane `ℂ_h` are reused from
`ErgodicPlane.HilgerPlane` (AFTS-2026-001); §1 of the paper (the Hilger decomposition
`z = Re_h(z) ⊕_h ι̊ Im_h(z)`) is `ErgodicPlane.hilger_decomp` there.

## Main definitions

* `HilgerPolar.polar h R ω` (`z_p`): the polar form
  `z_p = -1/h + (R + 1/h) e^{i ω h}` of eq. (2.1), written via Mathlib's `circleMap` so that
  it plugs directly into `∮ z in C(c, r), f z`.

## Main results

* `HilgerPolar.hilgerRe_eq_iff` (**eq. (2.1)**): for `h > 0` and `R > -1/h`, the locus
  `Γ = {z : Re_h(z) = R}` is exactly `{z_p(R, ω) : -π/h < ω ≤ π/h}`.
* `HilgerPolar.hilgerRe_polar`, `HilgerPolar.hilgerIm_polar`: `R = Re_h(z_p)`, `ω = Im_h(z_p)`.
* `HilgerPolar.one_add_mul_polar`: `1 + h z_p = (1 + hR) e^{iωh}` (the identity behind (2.2)).
* `HilgerPolar.hasDerivAt_polar`: the Jacobian `dz_p = i (1 + hR) e^{iωh} dω` (§2, p. 423).

## Implementation notes

The paper writes `-π/μ ≤ ω ≤ π/μ`; both endpoints give the same point, so we use the half-open
range `Ioc (-π/h) (π/h)`, matching the range of `Complex.arg`. The hypothesis `R > -1/h`, implicit
in the paper, excludes the degenerate circle `{-1/h}` (the point removed from `ℂ_h`).
-/

@[expose] public section

open Complex Set Metric ErgodicPlane

namespace HilgerPolar

/-- `R > -1/h` (with `h > 0`) is equivalent to `1 + h R > 0`; we use the forward direction. -/
theorem one_add_mul_pos_of_gt {h R : ℝ} (hh : 0 < h) (hR : -h⁻¹ < R) : 0 < 1 + h * R := by
  have := mul_lt_mul_of_pos_left hR hh
  rw [mul_neg, mul_inv_cancel₀ hh.ne'] at this
  linarith

/-- The polar form (2.1): `z_p(R, ω) = -1/h + (R + 1/h) e^{i ω h}`. -/
noncomputable def polar (h R ω : ℝ) : ℂ :=
  circleMap (-(h : ℂ)⁻¹) (R + h⁻¹) (ω * h)

theorem polar_re (h R ω : ℝ) :
    (polar h R ω).re = -h⁻¹ + (R + h⁻¹) * Real.cos (ω * h) := by
  simp [polar, circleMap, Complex.exp_re, Complex.add_re, Complex.mul_re]

theorem polar_im (h R ω : ℝ) :
    (polar h R ω).im = (R + h⁻¹) * Real.sin (ω * h) := by
  simp [polar, circleMap, Complex.exp_im, Complex.add_im, Complex.mul_im]

/-- `1 + h z_p = (1 + h R) e^{i ω h}`. This is the computation in eq. (2.2). -/
theorem one_add_mul_polar {h : ℝ} (hh : h ≠ 0) (R ω : ℝ) :
    1 + (h : ℂ) * polar h R ω = ((1 + h * R : ℝ) : ℂ) * exp ((ω * h : ℝ) * I) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  simp only [polar, circleMap]
  push_cast
  field_simp
  ring

theorem polar_mem_hilgerPlane {h R : ℝ} (hh : 0 < h) (hR : -h⁻¹ < R) (ω : ℝ) :
    polar h R ω ∈ hilgerPlane h := by
  change 1 + (h : ℂ) * polar h R ω ≠ 0
  rw [one_add_mul_polar hh.ne']
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  have : 0 < 1 + h * R := by
    have := mul_lt_mul_of_pos_left hR hh
    rw [mul_neg, mul_inv_cancel₀ hh.ne'] at this
    linarith
  exact_mod_cast this.ne'

/-- The Hilger real part of `z_p(R, ω)` is `R`. -/
theorem hilgerRe_polar {h R : ℝ} (hh : 0 < h) (hR : -h⁻¹ < R) (ω : ℝ) :
    hilgerRe h (polar h R ω) = R := by
  have hpos : 0 < 1 + h * R := by
    have := mul_lt_mul_of_pos_left hR hh
    rw [mul_neg, mul_inv_cancel₀ hh.ne'] at this
    linarith
  rw [hilgerRe_of_ne_zero hh.ne' (polar_mem_hilgerPlane hh hR ω), one_add_mul_polar hh.ne',
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpos]
  field_simp
  ring

/-- The Hilger imaginary part of `z_p(R, ω)` is `ω`, for `ω` in the principal range. -/
theorem hilgerIm_polar {h R ω : ℝ} (hh : 0 < h) (hR : -h⁻¹ < R)
    (hω : ω ∈ Ioc (-(Real.pi / h)) (Real.pi / h)) :
    hilgerIm h (polar h R ω) = ω := by
  have hpos : 0 < 1 + h * R := by
    have := mul_lt_mul_of_pos_left hR hh
    rw [mul_neg, mul_inv_cancel₀ hh.ne'] at this
    linarith
  have hθ : ω * h ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    obtain ⟨h1, h2⟩ := hω
    constructor
    · have := mul_lt_mul_of_pos_right h1 hh
      rwa [neg_mul, div_mul_cancel₀ _ hh.ne'] at this
    · have := mul_le_mul_of_nonneg_right h2 hh.le
      rw [div_mul_cancel₀ _ hh.ne'] at this
      linarith
  rw [hilgerIm, localFreq_of_ne_zero hh.ne', one_add_mul_polar hh.ne',
    Complex.arg_real_mul _ hpos, Complex.arg_exp_mul_I, (toIocMod_eq_self _).mpr hθ]
  field_simp

/-- Every `z ∈ ℂ_h` is the polar point with `R = Re_h(z)` and `ω = Im_h(z)` (Figure 2.1). -/
theorem polar_hilgerRe_hilgerIm {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ hilgerPlane h) :
    polar h (hilgerRe h z) (hilgerIm h z) = z := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have key : 1 + (h : ℂ) * polar h (hilgerRe h z) (hilgerIm h z) = 1 + (h : ℂ) * z := by
    rw [one_add_mul_polar hh.ne', hilgerRe_of_ne_zero hh.ne' hz, hilgerIm,
      localFreq_of_ne_zero hh.ne']
    have h1 : 1 + h * ((‖1 + (h : ℂ) * z‖ - 1) / h) = ‖1 + (h : ℂ) * z‖ := by
      field_simp; ring
    have h2 : (1 + (h : ℂ) * z).arg / h * h = (1 + (h : ℂ) * z).arg := by
      field_simp
    rw [h1, h2, Complex.norm_mul_exp_arg_mul_I]
  have := congrArg (fun w ↦ (w - 1) / (h : ℂ)) key
  simpa [mul_div_cancel_left₀ _ hhC] using this

/-- **Eq. (2.1).** For `h > 0` and `R > -1/h`, the level set `Γ = {z ∈ ℂ_h : Re_h(z) = R}` is
parametrized by `ω ↦ z_p(R, ω)` on `(-π/h, π/h]`. -/
theorem hilgerRe_eq_iff {h R : ℝ} (hh : 0 < h) (hR : -h⁻¹ < R) {z : ℂ} :
    (z ∈ hilgerPlane h ∧ hilgerRe h z = R) ↔
      ∃ ω ∈ Ioc (-(Real.pi / h)) (Real.pi / h), z = polar h R ω := by
  constructor
  · rintro ⟨hz, rfl⟩
    refine ⟨hilgerIm h z, ?_, (polar_hilgerRe_hilgerIm hh hz).symm⟩
    rw [hilgerIm, localFreq_of_ne_zero hh.ne']
    obtain ⟨h1, h2⟩ := Complex.arg_mem_Ioc (1 + (h : ℂ) * z)
    exact ⟨by rw [← neg_div]; exact div_lt_div_of_pos_right h1 hh,
      div_le_div_of_nonneg_right h2 hh.le⟩
  · rintro ⟨ω, -, rfl⟩
    exact ⟨polar_mem_hilgerPlane hh hR ω, hilgerRe_polar hh hR ω⟩

/-- `Γ` is the circle of radius `R + 1/h` about `-1/h` (Figure 2.1). -/
theorem setOf_hilgerRe_eq {h R : ℝ} (hh : 0 < h) (hR : -h⁻¹ < R) :
    {z | z ∈ hilgerPlane h ∧ hilgerRe h z = R} = sphere (-(h : ℂ)⁻¹) (R + h⁻¹) := by
  have hr : 0 < R + h⁻¹ := by linarith
  have hnorm : ∀ z : ℂ, ‖1 + (h : ℂ) * z‖ = h * ‖z - -(h : ℂ)⁻¹‖ := by
    intro z
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    rw [show 1 + (h : ℂ) * z = (h : ℂ) * (z - -(h : ℂ)⁻¹) by field_simp; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  ext z
  simp only [mem_ofPred_eq, mem_sphere_iff_norm]
  constructor
  · rintro ⟨hz, hR'⟩
    rw [hilgerRe_of_ne_zero hh.ne' hz, hnorm] at hR'
    rw [← hR']
    field_simp
    ring
  · intro hd
    have hz : z ∈ hilgerPlane h := by
      change 1 + (h : ℂ) * z ≠ 0
      rw [← norm_ne_zero_iff, hnorm, hd]
      positivity
    refine ⟨hz, ?_⟩
    rw [hilgerRe_of_ne_zero hh.ne' hz, hnorm, hd]
    field_simp
    ring

/-- **The Jacobian (§2, p. 423).** `dz_p = i (1 + h R) e^{i ω h} dω`. -/
theorem hasDerivAt_polar {h : ℝ} (hh : h ≠ 0) (R ω : ℝ) :
    HasDerivAt (polar h R) (I * ((1 + h * R : ℝ) : ℂ) * exp ((ω * h : ℝ) * I)) ω := by
  have hc := (hasDerivAt_circleMap (-(h : ℂ)⁻¹) (R + h⁻¹) (ω * h)).scomp ω
    (hasDerivAt_mul_const h)
  have hfun : polar h R = circleMap (-(h : ℂ)⁻¹) (R + h⁻¹) ∘ fun x ↦ x * h := rfl
  rw [hfun]
  convert hc using 1
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  simp only [circleMap, zero_add, Complex.real_smul]
  push_cast
  field_simp
  ring

end HilgerPolar
