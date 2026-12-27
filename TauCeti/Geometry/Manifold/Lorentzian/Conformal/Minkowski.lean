/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Conformal.Length
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Conformal changes of the Minkowski metric

For a metric `ĝ = Ω² g` conformal to the Minkowski metric `g` of `ℝ × E`, `Ω > 0`, this file gives
the values of `ĝ` and the length of the affine segments `s ↦ p + s • v`, which for the segments in
the time direction is `∫ Ω(t, x) dt`.

The examples at the end are on `ℝ^{1+1}`: the factors `Ω(t, x) = e^x` and `Ω = 2` keep the
characters of vectors and change lengths, and the factor `Ω(t, x) = t²`, which has zeros, does not
give a Lorentzian metric.

## Main results

* `TauCeti.Manifold.LorentzianMetric.IsConformalChange.apply_eq_minkowski`: the values of `ĝ`.
* `TauCeti.Manifold.LorentzianMetric.IsConformalChange.lorentzianLength_add_smul`: the length of an
  affine segment.
* `TauCeti.Manifold.LorentzianMetric.IsConformalChange.lorentzianLength_prodMk_const_eq_integral`:
  the length of a segment in the time direction.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.Manifold

open LorentzianMetric

variable {k k' : ℕ∞ω}

namespace LorentzianMetric.IsConformalChange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g' : LorentzianMetric 𝓘(ℝ, ℝ × E) (ℝ × E) k'} {Ω : ℝ × E → ℝ}

/-- The values of a metric conformal to the Minkowski metric. -/
theorem apply_eq_minkowski (h : (minkowskiMetric E k).IsConformalChange g' Ω) (p v w : ℝ × E) :
    g' p v w = Ω p ^ 2 * (-(v.1 * w.1) + inner ℝ v.2 w.2) :=
  (h.apply_eq p v w).trans (congrArg _ (minkowskiMetric_apply_eq_inner p v w))

/-- For a metric conformal to the Minkowski metric with factor `Ω`, the length of the affine
segment `s ↦ p + s • v` on `[a, b]` is `√(v₁² - ‖v₂‖²) ∫ Ω(p + s • v) ds`. It is `0` if `v` is not
timelike. -/
theorem lorentzianLength_add_smul (h : (minkowskiMetric E k).IsConformalChange g' Ω)
    (p v : ℝ × E) (a b : ℝ) :
    lorentzianLength g' (fun s ↦ p + s • v) a b =
      √(v.1 ^ 2 - ‖v.2‖ ^ 2) * ∫ s in a..b, Ω (p + s • v) := by
  rw [h.lorentzianLength_eq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [curveVelocity_eq_deriv, deriv_const_add_smul]
  rw [minkowskiMetric_apply_eq_inner, real_inner_self_eq_norm_sq]
  ring_nf

/-- For a metric conformal to the Minkowski metric with factor `Ω`, the length of the segment from
`(a, x)` to `(b, x)` is `∫ Ω(t, x) dt` over `[a, b]`. -/
theorem lorentzianLength_prodMk_const_eq_integral
    (h : (minkowskiMetric E k).IsConformalChange g' Ω) (x : E) (a b : ℝ) :
    lorentzianLength g' (fun t ↦ (t, x)) a b = ∫ t in a..b, Ω (t, x) := by
  simpa using h.lorentzianLength_add_smul (0, x) (1, 0) a b

end LorentzianMetric.IsConformalChange

/-! ### Examples on `ℝ^{1+1}` -/

variable {g' : LorentzianMetric 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) k'}

/-- For `Ω(t, x) = e^x` the null vector `(1, 1)` stays null. -/
example (h : (minkowskiMetric ℝ k).IsConformalChange g' fun p ↦ Real.exp p.2) (p : ℝ × ℝ) :
    g' p ((1, 1) : ℝ × ℝ) ((1, 1) : ℝ × ℝ) = 0 :=
  (h.apply_eq_minkowski p _ _).trans (by simp)

/-- For `Ω(t, x) = e^x` the timelike vector `(1, 0)` has square `-e^{2x}`. -/
example (h : (minkowskiMetric ℝ k).IsConformalChange g' fun p ↦ Real.exp p.2) (p : ℝ × ℝ) :
    g' p ((1, 0) : ℝ × ℝ) ((1, 0) : ℝ × ℝ) = -Real.exp (2 * p.2) :=
  (h.apply_eq_minkowski p _ _).trans (by simp [two_mul, Real.exp_add, sq])

/-- For `Ω(t, x) = e^x` the segment from `(0, 0)` to `(1, 0)` keeps its length `1`. -/
example (h : (minkowskiMetric ℝ k).IsConformalChange g' fun p ↦ Real.exp p.2) :
    lorentzianLength g' (fun t ↦ (t, 0)) 0 1 = 1 := by
  simp [h.lorentzianLength_prodMk_const_eq_integral]

/-- For `Ω(t, x) = e^x` the segment from `(0, 1)` to `(1, 1)`, of length `1` for `g`, has
length `e`. -/
example (h : (minkowskiMetric ℝ k).IsConformalChange g' fun p ↦ Real.exp p.2) :
    lorentzianLength g' (fun t ↦ (t, 1)) 0 1 = Real.exp 1 := by
  simp [h.lorentzianLength_prodMk_const_eq_integral]

/-- For `ĝ = 4 g`, that is `Ω = 2`, the segment from `(0, 0)` to `(1, 0)` has length `2`. -/
example (h : (minkowskiMetric ℝ k).IsConformalChange g' fun _ ↦ 2) :
    lorentzianLength g' (fun t ↦ (t, 0)) 0 1 = 2 := by
  simp [h.lorentzianLength_prodMk_const_eq_integral]

/-- For `ĝ = 4 g` the vector `(1, 1)` stays null. -/
example (h : (minkowskiMetric ℝ k).IsConformalChange g' fun _ ↦ 2) (p : ℝ × ℝ) :
    g' p ((1, 1) : ℝ × ℝ) ((1, 1) : ℝ × ℝ) = 0 :=
  (h.apply_eq_minkowski p _ _).trans (by simp)

/-- The factor `Ω(t, x) = t²` is not allowed: it vanishes at `t = 0`, where `Ω² g` is
degenerate. No Lorentzian metric is `Ω² g` there. -/
example : ¬∃ g' : LorentzianMetric 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) k', ∀ (p : ℝ × ℝ) (v w : ℝ × ℝ),
    g' p v w = (p.1 ^ 2) ^ 2 * minkowskiMetric ℝ k p v w := by
  rintro ⟨g', hg'⟩
  obtain ⟨v, hv⟩ := (g'.isLorentzian (0, 0)).exists_apply_self_neg
  rw [ContinuousLinearMap.toBilinForm_apply] at hv
  exact hv.ne ((hg' (0, 0) v v).trans (by simp))

end TauCeti.Manifold
