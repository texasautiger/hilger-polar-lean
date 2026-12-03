/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import HilgerPolar.Polar

/-!
# Example 2.1: the region of convergence on `P_{a,b}`

Following [Jackson–Davis, *An ergodic approach to Laplace transforms on time scales*], the
boundary of the region of convergence (ROC) of the Laplace transform on `P_{a,b}` for functions
of exponential order `c` is the curve `f(x, y) = 1`. We take that curve as a definition. The
results of [13] themselves (that this curve *is* the ROC boundary, and that the ROC disconnects
exactly when the curve meets the real axis away from `c`) are not formalized here.

## Main results

* `HilgerPolar.mem_rocBoundary_iff` (**eq. (2.9)**): on the boundary,
  `x = c - (1/a) log((1 + bR)/(1 + bc))` with `R = Re_b(z)`.
* `HilgerPolar.polar_mem_rocBoundary_iff`: in polar coordinates the boundary is the
  transcendental equation `u e^{(a/b) cos(bω) u} = (1 + bc) e^{a(bc+1)/b}`, `u = 1 + bR`.
  Multiplying by `(a/b) cos(bω)` gives the paper's Lambert-W formulas for `R(ω)`.
* `HilgerPolar.real_mem_rocBoundary_of_gt`: the only boundary point on `(-1/b, ∞)` is `c`
  (the paper's "positive argument for `W₀` reduces to `R = c`").
* `HilgerPolar.exists_real_mem_rocBoundary_lt_iff`: a boundary point on `(-∞, -1/b)` (the
  disconnection points `R₁, R₂`) exists iff `v e^v ≤ 1/e` with `v = a(1 + bc)/b`, i.e.
  `c ≤ (b W₀(1/e) - a)/(ab)`.

## Notes on the paper

* The displayed `f(x, y)` has denominator `(1 + bx)² + (1 + by)²`. The subsequent computation
  `(x + 1/b)² + y² = (R + 1/b)²` requires `|1 + bz|² = (1 + bx)² + (by)²`. We use the latter.
* Mathlib (at `v4.36.0`) has no Lambert `W` function, so the results are stated through the
  defining equation `v e^v = w`. Defining `W₀`, `W₋₁` here is an optional extension.
-/

@[expose] public section

open Complex Set ErgodicPlane

namespace HilgerPolar

/-- The ROC boundary curve on `P_{a,b}` for exponential order `c`:
`e^{2a(c - x)} (1 + bc)² = |1 + b z|²`. -/
def rocBoundary (a b c : ℝ) : Set ℂ :=
  {z | Real.exp (2 * a * (c - z.re)) * (1 + b * c) ^ 2 = Complex.normSq (1 + (b : ℂ) * z)}

/-- **Eq. (2.9).** -/
theorem mem_rocBoundary_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : -b⁻¹ < c) {z : ℂ}
    (hz : z ∈ hilgerPlane b) :
    z ∈ rocBoundary a b c ↔
      z.re = c - a⁻¹ * Real.log ((1 + b * hilgerRe b z) / (1 + b * c)) := by
  have hc' : 0 < 1 + b * c := one_add_mul_pos_of_gt hb hc
  have hN : 1 + b * hilgerRe b z = ‖1 + (b : ℂ) * z‖ := by
    rw [hilgerRe_of_ne_zero hb.ne' hz]; field_simp; ring
  have hNpos : 0 < ‖1 + (b : ℂ) * z‖ := norm_pos_iff.mpr hz
  rw [hN]
  change Real.exp (2 * a * (c - z.re)) * (1 + b * c) ^ 2 = Complex.normSq (1 + (b : ℂ) * z) ↔ _
  have e2 : Real.exp (2 * a * (c - z.re)) = Real.exp (a * (c - z.re)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [Complex.normSq_eq_norm_sq, e2, ← mul_pow, sq_eq_sq₀ (by positivity) hNpos.le,
    ← eq_div_iff hc'.ne']
  constructor <;> intro h
  · rw [← h, Real.log_exp]; field_simp; ring
  · have hL : a * (c - z.re) = Real.log (‖1 + (b : ℂ) * z‖ / (1 + b * c)) := by
      rw [h]; field_simp; ring
    rw [hL, Real.exp_log (div_pos hNpos hc')]

/-- The boundary in polar coordinates (the equation behind the Lambert-W formulas for `R(ω)`). -/
theorem polar_mem_rocBoundary_iff {a b c R : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : -b⁻¹ < c)
    (hR : -b⁻¹ < R) (ω : ℝ) :
    polar b R ω ∈ rocBoundary a b c ↔
      (1 + b * R) * Real.exp (a / b * Real.cos (ω * b) * (1 + b * R)) =
        (1 + b * c) * Real.exp (a * (b * c + 1) / b) := by
  have hc' : 0 < 1 + b * c := one_add_mul_pos_of_gt hb hc
  have hu : 0 < 1 + b * R := one_add_mul_pos_of_gt hb hR
  rw [mem_rocBoundary_iff ha hb hc (polar_mem_hilgerPlane hb hR ω), hilgerRe_polar hb hR ω,
    polar_re]
  have key : ((1 + b * R) * Real.exp (a / b * Real.cos (ω * b) * (1 + b * R)) =
      (1 + b * c) * Real.exp (a * (b * c + 1) / b)) ↔
      Real.log ((1 + b * R) / (1 + b * c)) =
        a * (b * c + 1) / b - a / b * Real.cos (ω * b) * (1 + b * R) := by
    have e1 : ((1 + b * R) * Real.exp (a / b * Real.cos (ω * b) * (1 + b * R)) =
        (1 + b * c) * Real.exp (a * (b * c + 1) / b)) ↔
        (1 + b * R) / (1 + b * c) =
          Real.exp (a * (b * c + 1) / b - a / b * Real.cos (ω * b) * (1 + b * R)) := by
      rw [Real.exp_sub, div_eq_div_iff hc'.ne' (Real.exp_pos _).ne']
      constructor <;> intro h <;> linarith
    rw [e1]
    exact ⟨fun h ↦ by rw [h, Real.log_exp],
      fun h ↦ by rw [← h, Real.exp_log (div_pos hu hc')]⟩
  rw [key]
  generalize Real.log ((1 + b * R) / (1 + b * c)) = L
  constructor <;> intro h
  · have hL : L = a * (c + b⁻¹ - (R + b⁻¹) * Real.cos (ω * b)) := by
      have : a⁻¹ * L = c + b⁻¹ - (R + b⁻¹) * Real.cos (ω * b) := by linarith
      rw [← this]; field_simp
    rw [hL]; field_simp; ring
  · rw [h]; field_simp; ring

/-- On the real half-line `x > -1/b`, the only boundary point is `x = c`. -/
theorem real_mem_rocBoundary_of_gt {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : -b⁻¹ < c)
    (hx : -b⁻¹ < x) :
    (x : ℂ) ∈ rocBoundary a b c ↔ x = c := by
  have hc' : 0 < 1 + b * c := one_add_mul_pos_of_gt hb hc
  have hx' : 0 < 1 + b * x := one_add_mul_pos_of_gt hb hx
  have hz : (x : ℂ) ∈ hilgerPlane b := by
    change 1 + (b : ℂ) * x ≠ 0; exact_mod_cast hx'.ne'
  have hre : hilgerRe b x = x := by
    rw [hilgerRe_of_ne_zero hb.ne' hz, show (1 + (b : ℂ) * x) = ((1 + b * x : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx']
    field_simp; ring
  rw [mem_rocBoundary_iff ha hb hc hz, hre, Complex.ofReal_re]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hL : Real.log ((1 + b * x) / (1 + b * c)) < 0 :=
        Real.log_neg (div_pos hx' hc') ((div_lt_one hc').mpr (by nlinarith))
      have := mul_neg_of_pos_of_neg (inv_pos.mpr ha) hL
      linarith
    · have hL : 0 < Real.log ((1 + b * x) / (1 + b * c)) :=
        Real.log_pos ((one_lt_div hc').mpr (by nlinarith))
      have := mul_pos (inv_pos.mpr ha) hL
      linarith
  · rintro rfl
    simp [div_self hc'.ne']

/-- A real point `x < -1/b` lies on the boundary iff `w e^{-w} = v e^v`, where
`w = -(a/b)(1 + bx) > 0` and `v = a(1 + bc)/b`. -/
private theorem mem_rocBoundary_lt_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : -b⁻¹ < c)
    {x : ℝ} (hx : x < -b⁻¹) :
    (x : ℂ) ∈ rocBoundary a b c ↔
      -(a / b) * (1 + b * x) * Real.exp (-(-(a / b) * (1 + b * x))) =
        a * (1 + b * c) / b * Real.exp (a * (1 + b * c) / b) := by
  have hc' : 0 < 1 + b * c := one_add_mul_pos_of_gt hb hc
  have hu : 0 < -(1 + b * x) := by
    have := mul_lt_mul_of_pos_left hx hb
    rw [mul_neg, mul_inv_cancel₀ hb.ne'] at this
    linarith
  have hz : (x : ℂ) ∈ hilgerPlane b := by
    change 1 + (b : ℂ) * x ≠ 0
    exact_mod_cast (show 1 + b * x ≠ 0 by linarith)
  have hre : 1 + b * hilgerRe b x = -(1 + b * x) := by
    rw [hilgerRe_of_ne_zero hb.ne' hz, show (1 + (b : ℂ) * x) = ((1 + b * x : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    field_simp; ring
  rw [mem_rocBoundary_iff ha hb hc hz, hre, Complex.ofReal_re]
  have step : (x = c - a⁻¹ * Real.log (-(1 + b * x) / (1 + b * c))) ↔
      -(1 + b * x) / (1 + b * c) = Real.exp (a * (c - x)) := by
    rw [← Real.exp_log (div_pos hu hc'), Real.exp_eq_exp, Real.exp_log (div_pos hu hc')]
    generalize Real.log (-(1 + b * x) / (1 + b * c)) = L
    constructor <;> intro h
    · rw [h]; field_simp; ring
    · have : a⁻¹ * L = c - x := by rw [h]; field_simp
      linarith
  rw [step, show a * (c - x) = a * (1 + b * c) / b + -(a / b) * (1 + b * x) by
    field_simp; ring, Real.exp_add, div_eq_iff hc'.ne']
  have hE := Real.exp_pos (-(a / b) * (1 + b * x))
  rw [Real.exp_neg]
  constructor <;> intro h
  · calc -(a / b) * (1 + b * x) * (Real.exp (-(a / b) * (1 + b * x)))⁻¹
        = a / b * -(1 + b * x) * (Real.exp (-(a / b) * (1 + b * x)))⁻¹ := by ring
      _ = a / b * (Real.exp (a * (1 + b * c) / b) * Real.exp (-(a / b) * (1 + b * x)) *
            (1 + b * c)) * (Real.exp (-(a / b) * (1 + b * x)))⁻¹ := by rw [h]
      _ = a * (1 + b * c) / b * Real.exp (a * (1 + b * c) / b) := by
          field_simp
  · have : -(1 + b * x) = b / a * (-(a / b) * (1 + b * x) * (Real.exp (-(a / b) * (1 + b * x)))⁻¹) *
        Real.exp (-(a / b) * (1 + b * x)) := by
      field_simp
    rw [this, h]
    field_simp

/-- **Disconnection criterion.** A boundary point on `x < -1/b` exists iff
`v e^v ≤ e⁻¹` for `v = a(1 + bc)/b`, i.e. iff `c ≤ (b W₀(1/e) - a)/(ab)`. -/
theorem exists_real_mem_rocBoundary_lt_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : -b⁻¹ < c) :
    (∃ x < -b⁻¹, (x : ℂ) ∈ rocBoundary a b c) ↔
      a * (1 + b * c) / b * Real.exp (a * (1 + b * c) / b) ≤ Real.exp (-1) := by
  have hc' : 0 < 1 + b * c := one_add_mul_pos_of_gt hb hc
  set v := a * (1 + b * c) / b with hv_def
  have hv : 0 < v := by positivity
  have hg : ∀ w, w * Real.exp (-w) ≤ Real.exp (-1) := by
    intro w
    have h1 := Real.add_one_le_exp (w - 1)
    have h2 : Real.exp (w - 1) * Real.exp (-w) = Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos (-w)]
  constructor
  · rintro ⟨x, hx, hmem⟩
    rw [mem_rocBoundary_lt_iff ha hb hc hx] at hmem
    rw [← hmem]
    exact hg _
  · intro hle
    have hcont : ContinuousOn (fun w ↦ w * Real.exp (-w)) (Icc 0 1) := by fun_prop
    have hy : v * Real.exp v ∈ Icc ((fun w ↦ w * Real.exp (-w)) 0)
        ((fun w ↦ w * Real.exp (-w)) 1) := by
      simp only [zero_mul, one_mul]
      exact ⟨by positivity, hle⟩
    obtain ⟨w, ⟨hw0, -⟩, hw⟩ := intermediate_value_Icc zero_le_one hcont hy
    simp only at hw
    have hwpos : 0 < w := by
      rcases hw0.lt_or_eq with h | h
      · exact h
      · subst h
        have := mul_pos hv (Real.exp_pos v)
        simp at hw
        linarith
    have hx : -w / a - b⁻¹ < -b⁻¹ := by
      have := div_pos hwpos ha
      rw [neg_div]
      linarith
    refine ⟨-w / a - b⁻¹, hx, ?_⟩
    rw [mem_rocBoundary_lt_iff ha hb hc hx]
    have hw' : -(a / b) * (1 + b * (-w / a - b⁻¹)) = w := by
      field_simp; ring
    rw [hw', hw]

end HilgerPolar
