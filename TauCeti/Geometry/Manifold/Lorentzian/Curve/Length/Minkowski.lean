/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Length.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski

/-!
# Lorentzian length in Minkowski space

In Minkowski space `ℝ × E` the Lorentzian length of a curve `γ = (t, x)` is `∫ √(t'² - ‖x'‖²)`. The
affine segment `s ↦ p + s • v` on `[a, b]` has length `(b - a) √(v₁² - ‖v₂‖²)`. The checks in
`ℝ^{1+1}` at the end of the file show that null segments have length `0`, and that running through
the segment from `(0, 0)` to `(2, 0)` at speed `1` or `2` gives the same length.

## Main results

* `TauCeti.Manifold.lorentzianLength_minkowskiMetric`: the length as an integral of derivatives.
* `TauCeti.Manifold.lorentzianLength_minkowskiMetric_add_smul`: affine segments.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω}

/-- The Lorentzian length of a curve in Minkowski space. -/
theorem lorentzianLength_minkowskiMetric (γ : ℝ → ℝ × E) (a b : ℝ) :
    lorentzianLength (minkowskiMetric E k) γ a b =
      ∫ t in a..b, √((deriv γ t).1 ^ 2 - ‖(deriv γ t).2‖ ^ 2) := by
  rw [lorentzianLength_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [curveVelocity_eq_deriv]
  rw [minkowskiMetric_apply_eq_inner, real_inner_self_eq_norm_sq]
  ring_nf

/-- **The Lorentzian length of an affine segment** `s ↦ p + s • v` on `[a, b]` in Minkowski space is
`(b - a) √(v₁² - ‖v₂‖²)`. It is `0` if `v` is not timelike. -/
@[simp]
theorem lorentzianLength_minkowskiMetric_add_smul (p v : ℝ × E) (a b : ℝ) :
    lorentzianLength (minkowskiMetric E k) (fun s ↦ p + s • v) a b =
      (b - a) * √(v.1 ^ 2 - ‖v.2‖ ^ 2) := by
  have hd (t : ℝ) : deriv (fun s : ℝ ↦ p + s • v) t = v := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add p).deriv
  rw [lorentzianLength_minkowskiMetric]
  simp only [hd, intervalIntegral.integral_const, smul_eq_mul]

/-! ### Checks in `ℝ^{1+1}` -/

/-- The null line `s ↦ (s, s)` has length `0`. -/
example : lorentzianLength (minkowskiMetric ℝ k) (fun s ↦ (s, s)) 0 1 = 0 := by
  have h : (fun s : ℝ ↦ (s, s)) = fun s ↦ (0 : ℝ × ℝ) + s • ((1, 1) : ℝ × ℝ) := by
    ext s <;> simp
  rw [h, lorentzianLength_minkowskiMetric_add_smul]
  simp

/-- The segment `s ↦ (s, 0)` on `[0, 2]` has length `2`. -/
example : lorentzianLength (minkowskiMetric ℝ k) (fun s ↦ (s, 0)) 0 2 = 2 := by
  have h : (fun s : ℝ ↦ (s, (0 : ℝ))) = fun s ↦ (0 : ℝ × ℝ) + s • ((1, 0) : ℝ × ℝ) := by
    ext s <;> simp
  rw [h, lorentzianLength_minkowskiMetric_add_smul]
  simp

/-- The same segment run through at speed `2`, `s ↦ (2 * s, 0)` on `[0, 1]`, has length `2` too. -/
example : lorentzianLength (minkowskiMetric ℝ k) (fun s ↦ (2 * s, 0)) 0 1 = 2 := by
  have h : (fun s : ℝ ↦ (2 * s, (0 : ℝ))) = fun s ↦ (0 : ℝ × ℝ) + s • ((2, 0) : ℝ × ℝ) := by
    ext s <;> simp [mul_comm]
  rw [h, lorentzianLength_minkowskiMetric_add_smul]
  simp

end TauCeti.Manifold
