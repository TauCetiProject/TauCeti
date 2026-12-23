/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Zonotopes: mean width and inscribed balls

Let `E` be a real inner product space of finite dimension `d`, and let
`m_d = TauCeti.Probability.sphereAbsMean d` be the average of `|⟪e, u⟫|` over the unit sphere for
a unit vector `e`. The width of the segment `[x, y]` in the direction `u` is `|⟪x - y, u⟫|`
(`Set.widthFunction_segment`), so its mean width is `m_d ‖x - y‖` (`Set.meanWidth_segment`).
A Minkowski sum `∑ i ∈ s, [x i, y i]` of segments over a finite index set `s` is a Minkowski sum
of nonempty bounded sets, so its mean width is the sum `m_d ∑ i ∈ s, ‖x i - y i‖` of the mean
widths of its segments (`Set.meanWidth_sum_segment`). For the zonotope `∑ i ∈ s, [-w i, w i]`
this is `2 m_d ∑ i ∈ s, ‖w i‖` (`Set.meanWidth_sum_segment_neg`).

For example, the cube `[-1, 1]^d`, the zonotope of an orthonormal basis, has mean width `2 d m_d`.

In any real normed space, the support function of the zonotope `∑ i, [-w i, w i]` in the direction
of a functional `f` is `∑ i, |f (w i)|`. If it is at least `r ‖f‖` for every `f`, the zonotope
contains the closed ball of radius `r`, by the Hahn–Banach separation theorem
(`TauCeti.exists_sum_smul_eq_of_forall_mul_norm_le_sum_abs`).

## Main statements

* `Set.meanWidth_segment`: `meanWidth [x, y] = m_d ‖x - y‖`.
* `Set.meanWidth_sum_segment`: `meanWidth (∑ i ∈ s, [x i, y i]) = m_d ∑ i ∈ s, ‖x i - y i‖`.
* `Set.meanWidth_sum_segment_neg`: `meanWidth (∑ i ∈ s, [-w i, w i]) = 2 m_d ∑ i ∈ s, ‖w i‖`.
* `TauCeti.exists_sum_smul_eq_of_forall_mul_norm_le_sum_abs`: a zonotope whose support function
  dominates `r ‖f‖` contains the closed ball of radius `r`.

-/

public section

noncomputable section

open Bornology Module TauCeti.Probability
open scoped Pointwise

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

end Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Balls inside zonotopes.** Let `w` be a finite family in a real normed space whose zonotope
`∑ i, [-w i, w i]` has support function `f ↦ ∑ i, |f (w i)|` at least `r * ‖f‖` in every
direction `f`. Then every vector `v` with `‖v‖ ≤ r` lies in the zonotope: it is a combination
`∑ i, c i • w i` with all `|c i| ≤ 1`. -/
theorem exists_sum_smul_eq_of_forall_mul_norm_le_sum_abs {ι : Type*} [Fintype ι] (w : ι → E)
    {r : ℝ} (hw : ∀ f : StrongDual ℝ E, r * ‖f‖ ≤ ∑ i, |f (w i)|) {v : E} (hv : ‖v‖ ≤ r) :
    ∃ c : ι → ℝ, (∀ i, |c i| ≤ 1) ∧ ∑ i, c i • w i = v := by
  set Z := Fintype.linearCombination ℝ w '' Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
  suffices hvZ : v ∈ Z by
    obtain ⟨c, hc, rfl⟩ := hvZ
    exact ⟨c, fun i ↦ abs_le.2 (hc i (Set.mem_univ i)),
      (Fintype.linearCombination_apply ℝ w c).symm⟩
  have hconv : Convex ℝ Z :=
    (convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1).linear_image (Fintype.linearCombination ℝ w)
  have hcomp : IsCompact Z :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (LinearMap.continuous_of_finiteDimensional (Fintype.linearCombination ℝ w))
  by_contra hvZ
  obtain ⟨f, u, hfv, hfZ⟩ := geometric_hahn_banach_point_closed hconv hcomp.isClosed hvZ
  -- the vertex of the zonotope minimizing `f` has value `-∑ i, |f (w i)|`
  set c : ι → ℝ := fun i ↦ -SignType.sign (f (w i)) with hc
  have hcZ : Fintype.linearCombination ℝ w c ∈ Z := ⟨c, fun i _ ↦ by
    rcases lt_trichotomy (f (w i)) 0 with h | h | h <;> simp [hc, h], rfl⟩
  have hfc : f (Fintype.linearCombination ℝ w c) = -∑ i, |f (w i)| := by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul, hc,
      ← Finset.sum_neg_distrib, neg_mul, sign_mul_self]
  have h₁ := hfZ _ hcZ
  have h₂ : -f v ≤ ‖f‖ * ‖v‖ := (neg_le_abs _).trans (f.le_opNorm v)
  nlinarith [hw f, norm_nonneg f]

end TauCeti
