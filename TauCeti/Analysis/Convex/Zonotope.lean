/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner

/-!
# Mean width of segments and zonotopes

Let `E` be a real inner product space of finite dimension `d`, and let
`m_d = TauCeti.Probability.sphereAbsMean d` be the average of `|⟪e, u⟫|` over the unit sphere for
a unit vector `e`. The width of the segment `[x, y]` in the direction `u` is `|⟪x - y, u⟫|`
(`Set.widthFunction_segment`), so its mean width is `m_d ‖x - y‖` (`Set.meanWidth_segment`).
A Minkowski sum `∑ i ∈ s, [x i, y i]` of segments over a finite index set `s` is a Minkowski sum
of nonempty bounded sets, so its mean width is the sum `m_d ∑ i ∈ s, ‖x i - y i‖` of the mean
widths of its segments (`Set.meanWidth_sum_segment`). For the zonotope `∑ i ∈ s, [-w i, w i]`
this is `2 m_d ∑ i ∈ s, ‖w i‖` (`Set.meanWidth_sum_segment_neg`).

For example, the cube `{x | ∀ j, |⟪b j, x⟫| ≤ 1}` of an orthonormal basis `b`, the zonotope of
that basis, has mean width `2 d m_d` (`Set.meanWidth_setOf_abs_inner_le_one`).

## Main statements

* `Set.meanWidth_segment`: `meanWidth [x, y] = m_d ‖x - y‖`.
* `Set.meanWidth_sum_segment`: `meanWidth (∑ i ∈ s, [x i, y i]) = m_d ∑ i ∈ s, ‖x i - y i‖`.
* `Set.meanWidth_sum_segment_neg`: `meanWidth (∑ i ∈ s, [-w i, w i]) = 2 m_d ∑ i ∈ s, ‖w i‖`.
* `Set.meanWidth_setOf_abs_inner_le_one`: the cube of an orthonormal basis has mean width
  `2 d m_d`.

-/

public section

noncomputable section

open Bornology Module TauCeti.Probability
open scoped Pointwise RealInnerProductSpace

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mean width of the segment `[x, y]` is `m_d ‖x - y‖`, where `d = finrank ℝ E` and
`m_d = sphereAbsMean d`. -/
@[simp] theorem meanWidth_segment (x y : E) :
    meanWidth (segment ℝ x y) = sphereAbsMean (finrank ℝ E) * ‖x - y‖ := by
  simp only [meanWidth_def, widthFunction_segment, integral_abs_inner_uniformSphereMeasure]

/-- **Mean width of a Minkowski sum of segments.** The Minkowski sum of the segments
`[x i, y i]` over a finite index set `s` has mean width `m_d ∑ i ∈ s, ‖x i - y i‖`, where
`d = finrank ℝ E` and `m_d = sphereAbsMean d`. -/
theorem meanWidth_sum_segment {ι : Type*} (s : Finset ι) (x y : ι → E) :
    meanWidth (∑ i ∈ s, segment ℝ (x i) (y i)) =
      sphereAbsMean (finrank ℝ E) * ∑ i ∈ s, ‖x i - y i‖ := by
  have hb (i : ι) : IsBounded (segment ℝ (x i) (y i)) :=
    Metric.isBounded_closedBall.subset (segment_subset_closedBall_left _ _)
  rw [meanWidth_sum s (fun i _ ↦ ⟨x i, left_mem_segment ℝ _ _⟩) (fun i _ ↦ hb i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ meanWidth_segment _ _

/-- **Mean width of a zonotope.** The Minkowski sum of the segments `[-w i, w i]` over a finite
index set `s` has mean width `2 m_d ∑ i ∈ s, ‖w i‖`, where `d = finrank ℝ E` and
`m_d = sphereAbsMean d`. -/
theorem meanWidth_sum_segment_neg {ι : Type*} (s : Finset ι) (w : ι → E) :
    meanWidth (∑ i ∈ s, segment ℝ (-w i) (w i)) =
      2 * sphereAbsMean (finrank ℝ E) * ∑ i ∈ s, ‖w i‖ := by
  have hnorm (i : ι) : ‖-w i - w i‖ = 2 * ‖w i‖ := by
    rw [show -w i - w i = -((2 : ℝ) • w i) by module, norm_neg, norm_smul, Real.norm_two]
  rw [meanWidth_sum_segment, Finset.sum_congr rfl fun i _ ↦ hnorm i, ← Finset.mul_sum]
  ring

/-- **The mean width of a cube.** The cube `{x | ∀ j, |⟪b j, x⟫| ≤ 1}` of an orthonormal basis
`b` of a `d`-dimensional space has mean width `2 d m_d`, where `m_d = sphereAbsMean d`. -/
@[simp] theorem meanWidth_setOf_abs_inner_le_one {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    meanWidth {x | ∀ j, |⟪b j, x⟫| ≤ 1} = 2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) := by
  -- The cube lies in the closed ball of radius `card ι`.
  have hbdd : IsBounded {x : E | ∀ j, |⟪b j, x⟫| ≤ 1} := by
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := Fintype.card ι)).subset
      fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, ← b.sum_repr' x]
    refine (norm_sum_le _ _).trans ?_
    simpa [norm_smul, b.orthonormal.1] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hx j
  have hint := integral_sum_mul_abs_inner_uniformSphereMeasure (E := E) Finset.univ b
    (fun _ ↦ 1)
  simp only [one_mul, b.orthonormal.1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hint
  simp only [meanWidth_eq_two_mul_integral_realSupportFunction hbdd,
    realSupportFunction_setOf_abs_inner_le_one, hint, ← finrank_eq_card_basis b.toBasis]
  ring

end Set
