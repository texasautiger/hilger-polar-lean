/-
Copyright (c) 2026 YOUR NAME. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: YOUR NAME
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
  sorry

/-- The boundary in polar coordinates (the equation behind the Lambert-W formulas for `R(ω)`). -/
theorem polar_mem_rocBoundary_iff {a b c R : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : -b⁻¹ < c)
    (hR : -b⁻¹ < R) (ω : ℝ) :
    polar b R ω ∈ rocBoundary a b c ↔
      (1 + b * R) * Real.exp (a / b * Real.cos (ω * b) * (1 + b * R)) =
        (1 + b * c) * Real.exp (a * (b * c + 1) / b) := by
  sorry

/-- On the real half-line `x > -1/b`, the only boundary point is `x = c`. -/
theorem real_mem_rocBoundary_of_gt {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : -b⁻¹ < c)
    (hx : -b⁻¹ < x) :
    (x : ℂ) ∈ rocBoundary a b c ↔ x = c := by
  sorry

/-- **Disconnection criterion.** A boundary point on `x < -1/b` exists iff
`v e^v ≤ e⁻¹` for `v = a(1 + bc)/b`, i.e. iff `c ≤ (b W₀(1/e) - a)/(ab)`. -/
theorem exists_real_mem_rocBoundary_lt_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : -b⁻¹ < c) :
    (∃ x < -b⁻¹, (x : ℂ) ∈ rocBoundary a b c) ↔
      a * (1 + b * c) / b * Real.exp (a * (1 + b * c) / b) ≤ Real.exp (-1) := by
  sorry

end HilgerPolar
