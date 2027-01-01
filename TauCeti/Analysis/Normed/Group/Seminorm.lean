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
* `TauCeti.abs_map_add_sq_sub_map_sub_sq_le`: the squares of the seminorms of `a + b` and `a - b`
  differ by at most `4 * (p a * p b)`.
* `Topology.IsClosedEmbedding.exists_nonarchAddGroupNorm_eq_norm_rpow`: a closed embedding `ρ`
  into a complete ultrametric group pulls every positive power of the norm back to a complete
  ultrametric norm that defines the topology.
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

/-- The squares of the seminorms of `a + b` and `a - b` differ by at most `4 * (p a * p b)`. The
seminorm may take values in any linearly ordered commutative ring. Equality holds for the absolute
value on such a ring. -/
theorem abs_map_add_sq_sub_map_sub_sq_le {F α β : Type*} [AddGroup α] [CommRing β] [LinearOrder β]
    [IsStrictOrderedRing β] [FunLike F α β] [AddGroupSeminormClass F α β] (p : F) (a b : α) :
    |p (a + b) ^ 2 - p (a - b) ^ 2| ≤ 4 * (p a * p b) := by
  have h1 := pow_le_pow_left₀ (apply_nonneg p _) (map_add_le_add p a b) 2
  have h2 := pow_le_pow_left₀ (apply_nonneg p _) (map_sub_le_add p a b) 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_map_le_sub p a b) 2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_map_le_sub p a (-b)) 2
  rw [sq_abs] at h3 h4
  rw [map_neg_eq_map, sub_neg_eq_add] at h4
  rw [abs_le]
  constructor <;> linarith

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

/-- A closed embedding `ρ` of a topological group into a complete ultrametric normed group pulls
back every positive power of the norm to a complete ultrametric norm that defines the topology. -/
theorem Topology.IsClosedEmbedding.exists_nonarchAddGroupNorm_eq_norm_rpow {G V : Type*}
    [AddGroup G] [t : TopologicalSpace G] [NormedAddGroup V] [IsUltrametricDist V] [CompleteSpace V]
    {ρ : G →+ V} (hρ : IsClosedEmbedding ρ) {α : ℝ} (hα : 0 < α) :
    ∃ N : NonarchAddGroupNorm G, (∀ x, N x = ‖ρ x‖ ^ α) ∧
      (AddGroupNorm.ofClass N).toNormedAddGroup.toUniformSpace.toTopologicalSpace = t ∧
        @CompleteSpace G (AddGroupNorm.ofClass N).toNormedAddGroup.toUniformSpace := by
  obtain ⟨N, hN⟩ : ∃ N : NonarchAddGroupNorm G, ∀ x, N x = ‖ρ x‖ ^ α := ⟨
    { toFun x := ‖ρ x‖ ^ α
      map_zero' := by simp [hα.ne']
      add_le_max' x y := by
        rw [map_add, ← (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hα.le).map_max
          (norm_nonneg (ρ x)) (norm_nonneg (ρ y))]
        exact Real.rpow_le_rpow (norm_nonneg _) (IsUltrametricDist.norm_add_le_max _ _) hα.le
      neg' x := by simp
      eq_zero_of_map_eq_zero' x hx := hρ.injective <| by
        simpa using (Real.rpow_eq_zero (norm_nonneg _) hα.ne').1 hx },
    fun _ ↦ rfl⟩
  let _ := (AddGroupNorm.ofClass N).toNormedAddGroup
  -- The norm of `(AddGroupNorm.ofClass N).toNormedAddGroup` is `N` by definition.
  have hnorm (x : G) : ‖x‖ = ‖ρ x‖ ^ α := hN x
  have hdist (x y : G) : dist x y = dist (ρ x) (ρ y) ^ α := by
    rw [dist_eq_norm_neg_add, dist_eq_norm_neg_add, ← map_neg, ← map_add, hnorm]
  -- The balls of radius `ε ^ α` for `N` are the preimages of the balls of radius `ε`.
  have hu : IsUniformInducing ρ := ⟨(Metric.uniformity_basis_dist.comap _).ext
    (Metric.mk_uniformity_basis (fun ε hε ↦ Real.rpow_pos_of_pos hε α) fun ε hε ↦
      ⟨ε ^ α⁻¹, Real.rpow_pos_of_pos hε _, (Real.rpow_inv_rpow hε.le hα.ne').le⟩)
    (fun ε hε ↦ ⟨ε, hε, fun _ h ↦ (Real.rpow_lt_rpow_iff dist_nonneg hε.le hα).1 (hdist .. ▸ h)⟩)
    fun ε hε ↦ ⟨ε, hε, fun x h ↦ (hdist x.1 x.2).trans_lt (Real.rpow_lt_rpow dist_nonneg h hα)⟩⟩
  refine ⟨N, hN, ?_, (completeSpace_iff_isComplete_range hu).2 hρ.isClosed_range.isComplete⟩
  rw [← hu.comap_uniformSpace, UniformSpace.toTopologicalSpace_comap, ← hρ.isInducing.eq_induced]
