/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import TauCeti.Analysis.InnerProductSpace.UnitVector

/-!
# A tangent chord estimate for Gaussian perimeter comparison

Suppose two points `a` and `b` lie on a hyperplane with unit normal `ν`, at signed distance
`u` from the origin. An exponential comparison between the normal distance, the length of
`b`, and a strip radius `p` bounds the chord `a - b` when a larger radius `w` satisfies
`w² - p² ≤ log 4` and `w² - ‖a‖² ≥ d > log 4`. It also forces `d ≤ 2 log 4`.

This is the geometric estimate used to exclude the exceptional large-gap case in the planar
Gaussian width–perimeter argument. There `a = (x, y)` is a point of tangency and `b = (0, s)`
is the tangent's vertical intercept. Bounding the chord also bounds the horizontal coordinate
`x`. The estimate is stated in a real inner product space, since its orthogonal decomposition
does not depend on dimension. The supporting-half-plane mass estimate supplies the displayed
exponential hypothesis in applications.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 2, the claim following equation (15)
  and the tangent triangle estimate following equation (18).
-/

public section

open Real
open scoped RealInnerProductSpace

namespace TauCeti.Probability

private theorem normal_gap_le_of_exp_comparison {A B U P W d : ℝ}
    (hB : U ≤ B) (hstrip : W ≤ P + log 4) (hgap : d ≤ W - A)
    (hmix : 1 ≤ exp ((U - B) / 2) / 2 + exp ((U - P) / 2)) :
    A - U ≤ 2 * log 4 - d := by
  have he : exp ((U - B) / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hp : (1 / 2 : ℝ) ≤ exp ((U - P) / 2) := by linarith
  have hl := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1 / 2)).mpr hp
  rw [log_div (by norm_num) (by norm_num), log_one] at hl
  rw [log_four_eq] at hstrip ⊢
  linarith

private theorem intercept_gap_le_of_exp_comparison {A B U P W d : ℝ}
    (hd : log 4 < d) (hA : U ≤ A) (hstrip : W ≤ P + log 4)
    (hgap : d ≤ W - A)
    (hmix : 1 ≤ exp ((U - B) / 2) / 2 + exp ((U - P) / 2)) :
    B - U ≤ -2 * log (2 - 4 * exp (-d / 2)) := by
  have hpos : 0 < 2 - 4 * exp (-d / 2) := by
    have he : exp (-d / 2) < exp (-log 2) := exp_lt_exp.mpr (by
      rw [log_four_eq] at hd
      linarith)
    rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)] at he
    linarith
  have he : exp ((U - P) / 2) ≤ 2 * exp (-d / 2) := by
    calc
      _ ≤ exp (log 2 - d / 2) := exp_le_exp.mpr (by
        rw [log_four_eq] at hstrip
        linarith)
      _ = _ := by rw [sub_eq_add_neg, exp_add, exp_log (by norm_num), neg_div]
  have hl := (log_le_iff_le_exp hpos).mpr
    (show 2 - 4 * exp (-d / 2) ≤ exp ((U - B) / 2) by linarith)
  linarith

/-- **Tangent chord bound in the large-gap regime.** Two points on the same hyperplane satisfy
this bound if the strip-radius gap is at most `log 4`, the gap to the first point is at least
`d > log 4`, and the displayed exponential comparison holds. In the planar Gaussian
perimeter argument the points are the contact point and the vertical intercept of a tangent,
and the exponential comparison is the density consequence of its supporting-half-plane bound.
The hypotheses also force `d ≤ 2 log 4`, so the first radicand is nonnegative.
The estimate holds in every real seminormed inner product space. -/
theorem le_and_norm_sub_le_of_tangent_exp_comparison {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b ν : E} (hν : ‖ν‖ = 1)
    (hab : ⟪a, ν⟫ = ⟪b, ν⟫) {p w d : ℝ} (hd : log 4 < d)
    (hstrip : w ^ 2 ≤ p ^ 2 + log 4) (hgap : d ≤ w ^ 2 - ‖a‖ ^ 2)
    (hmix : 1 ≤ exp ((⟪a, ν⟫ ^ 2 - ‖b‖ ^ 2) / 2) / 2 +
      exp ((⟪a, ν⟫ ^ 2 - p ^ 2) / 2)) :
    d ≤ 2 * log 4 ∧
      ‖a - b‖ ≤ sqrt (2 * log 4 - d) + sqrt (-2 * log (2 - 4 * exp (-d / 2))) := by
  have ha := TauCeti.inner_sq_add_norm_sub_sq_eq_norm_sq a hν
  have hb := TauCeti.inner_sq_add_norm_sub_sq_eq_norm_sq b hν
  rw [← hab] at hb
  have hA : ⟪a, ν⟫ ^ 2 ≤ ‖a‖ ^ 2 := by nlinarith [sq_nonneg ‖a - ⟪a, ν⟫ • ν‖]
  have hB : ⟪a, ν⟫ ^ 2 ≤ ‖b‖ ^ 2 := by nlinarith [sq_nonneg ‖b - ⟪a, ν⟫ • ν‖]
  have h₁ := normal_gap_le_of_exp_comparison hB hstrip hgap hmix
  have h₂ := intercept_gap_le_of_exp_comparison hd hA hstrip hgap hmix
  refine ⟨by linarith, ?_⟩
  calc
    ‖a - b‖ = ‖(a - ⟪a, ν⟫ • ν) - (b - ⟪a, ν⟫ • ν)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖a - ⟪a, ν⟫ • ν‖ + ‖b - ⟪a, ν⟫ • ν‖ := norm_sub_le _ _
    _ ≤ sqrt (2 * log 4 - d) + sqrt (-2 * log (2 - 4 * exp (-d / 2))) := by
      exact add_le_add (le_sqrt_of_sq_le (by linarith)) (le_sqrt_of_sq_le (by linarith))

end TauCeti.Probability
