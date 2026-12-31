/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Additional lemmas on group seminorms

This file extends `Mathlib.Analysis.Normed.Group.Seminorm` with helper lemmas for additive group
seminorms.

## Main results

* `TauCeti.map_add_eq_left_of_map_eq_zero`: adding an element where an additive group seminorm
  vanishes leaves the seminorm unchanged.
* `TauCeti.map_tsum_le`: a group seminorm of the sum of a series is at most the sum of the
  seminorms of its terms, when it is lower semicontinuous at the sum and the series of seminorms
  converges; the analogue of `norm_tsum_le_tsum_norm`.
* `AddGroupNorm.toUniformSpace_eq_comap_of_forall_eq_norm_rpow`: a group norm of the form
  `x ↦ ‖ρ x‖ ^ α` with `0 < α` defines the uniform structure induced by the homomorphism `ρ`.
* `Topology.IsClosedEmbedding.exists_addGroupNorm_eq_norm_rpow`: a closed embedding `ρ` into a
  complete ultrametric group pulls every positive power of the norm back to a complete ultrametric
  norm that defines the topology.
-/

public section

namespace TauCeti

/-- Adding an element on which an additive group seminorm vanishes leaves the seminorm
unchanged. -/
theorem map_add_eq_left_of_map_eq_zero {F α β : Type*} [AddGroup α] [AddCommMonoid β]
    [PartialOrder β] [FunLike F α β] [AddGroupSeminormClass F α β] (p : F) (x : α) {y : α}
    (hy : p y = 0) : p (x + y) = p x :=
  le_antisymm
    (by simpa [hy] using map_add_le_add p x y)
    (by simpa [hy] using map_add_le_add p (x + y) (-y))

/-- A group seminorm of the sum of a series is at most the sum of the seminorms of its terms,
provided that the series of seminorms converges and the seminorm is lower semicontinuous at the
sum (for instance, continuous). This is the analogue of `norm_tsum_le_tsum_norm`; compare
`LowerSemicontinuous.le_tsum_of_hasSum` for subadditive functions with values in `ℝ≥0∞`. -/
theorem map_tsum_le {F E β : Type*} [AddCommGroup E] [TopologicalSpace E] [FunLike F E ℝ]
    [AddGroupSeminormClass F E ℝ] {q : F} {f : β → E}
    (hq : LowerSemicontinuousAt q (∑' b, f b)) (hqf : Summable fun b ↦ q (f b)) :
    q (∑' b, f b) ≤ ∑' b, q (f b) := by
  by_cases hf : Summable f
  · refine le_of_not_gt fun h ↦ ?_
    -- Some partial sum has seminorm above `∑' b, q (f b)`, which subadditivity rules out.
    obtain ⟨s, hs⟩ := (hf.hasSum.eventually (hq _ h)).exists
    exact hs.not_ge <| (Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) s f).trans
      (hqf.sum_le_tsum s fun b _ ↦ apply_nonneg q (f b))
  · rw [tsum_eq_zero_of_not_summable hf, map_zero]
    exact tsum_nonneg fun b ↦ apply_nonneg q (f b)

end TauCeti

section Rpow

variable {G V : Type*} [AddCommGroup G]

/-- If a group norm `N` on `G` is a positive power of the norm of `V`, pulled back along a
homomorphism `ρ : G → V`, then it defines the uniform structure induced by `ρ`. -/
theorem AddGroupNorm.toUniformSpace_eq_comap_of_forall_eq_norm_rpow [SeminormedAddCommGroup V]
    {ρ : G →+ V} {α : ℝ} (hα : 0 < α) {N : AddGroupNorm G} (hN : ∀ x, N x = ‖ρ x‖ ^ α) :
    N.toNormedAddCommGroup.toUniformSpace = .comap ρ inferInstance := by
  let _ := N.toNormedAddCommGroup
  have hdist (x y : G) : dist x y = dist (ρ x) (ρ y) ^ α := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    -- The norm of `N.toNormedAddCommGroup` is `N` by definition.
    exact hN _
  refine (Metric.isUniformInducing_iff.2 ⟨Metric.uniformContinuous_iff.2 fun ε hε ↦
    ⟨ε ^ α, Real.rpow_pos_of_pos hε α, fun x y h ↦ ?_⟩,
    fun δ hδ ↦ ⟨δ ^ α⁻¹, Real.rpow_pos_of_pos hδ _, fun {x y} h ↦ ?_⟩⟩).comap_uniformSpace.symm
  · exact (Real.rpow_lt_rpow_iff dist_nonneg hε.le hα).1 (hdist x y ▸ h)
  · rw [hdist, ← Real.rpow_inv_rpow hδ.le hα.ne']
    exact Real.rpow_lt_rpow dist_nonneg h hα

/-- A closed embedding `ρ` of a topological group into a complete ultrametric normed group pulls
back every positive power of the norm to a complete ultrametric norm that defines the topology. -/
theorem Topology.IsClosedEmbedding.exists_addGroupNorm_eq_norm_rpow [t : TopologicalSpace G]
    [NormedAddCommGroup V] [IsUltrametricDist V] [CompleteSpace V] {ρ : G →+ V}
    (hρ : IsClosedEmbedding ρ) {α : ℝ} (hα : 0 < α) :
    ∃ N : AddGroupNorm G, (∀ x, N x = ‖ρ x‖ ^ α) ∧ (∀ x y, N (x + y) ≤ max (N x) (N y)) ∧
      N.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace = t ∧
        @CompleteSpace G N.toNormedAddCommGroup.toUniformSpace := by
  have hmax (x y : G) : ‖ρ (x + y)‖ ^ α ≤ max (‖ρ x‖ ^ α) (‖ρ y‖ ^ α) := by
    rw [map_add, ← (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hα.le).map_max
      (norm_nonneg (ρ x)) (norm_nonneg (ρ y))]
    exact Real.rpow_le_rpow (norm_nonneg _) (IsUltrametricDist.norm_add_le_max _ _) hα.le
  let N : AddGroupNorm G :=
    { toFun x := ‖ρ x‖ ^ α
      map_zero' := by simp [hα.ne']
      add_le' x y := (hmax x y).trans (max_le_add_of_nonneg (by positivity) (by positivity))
      neg' x := by simp
      eq_zero_of_map_eq_zero' x hx := hρ.injective <| by
        simpa using (Real.rpow_eq_zero (norm_nonneg _) hα.ne').1 hx }
  have hN (x : G) : N x = ‖ρ x‖ ^ α := rfl
  refine ⟨N, hN, hmax, ?_⟩
  rw [AddGroupNorm.toUniformSpace_eq_comap_of_forall_eq_norm_rpow hα hN]
  let _ : UniformSpace G := .comap ρ inferInstance
  exact ⟨hρ.isInducing.eq_induced.symm, (completeSpace_iff_isComplete_range
    (isUniformInducing_iff_uniformSpace.2 rfl)).2 hρ.isClosed_range.isComplete⟩

end Rpow
