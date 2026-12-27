/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.RelativeSkeleton

/-!
# Classifying relative skeleta of a Liouville completion

A closed invariant set containing the skeleton is determined by its trace on the boundary
of the Liouville domain. Taking this trace identifies such sets, ordered by inclusion, with
closed stops. In particular, one can detect stop removal by comparing relative skeleta.
-/

public section

open Set
open scoped Manifold

namespace TauCeti.IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  {Z : (x : M) → TangentSpace I x} {W S : Set M}
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)

include h hZ in
/-- The boundary trace recovers any invariant superset of the skeleton, even without
closedness. Each non-skeletal orbit meets the frontier. -/
theorem relativeLiouvilleSkeleton_of_invariant (hs : liouvilleSkeleton Z ⊆ S)
    (hi : IsInvariant (flowOf Z) S) :
    relativeLiouvilleSkeleton Z (S ∩ frontier W) = S := by
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rcases mem_relativeLiouvilleSkeleton.mp hx with hx | ⟨t, ht, -⟩
    · exact hs hx
    simpa only [h.flowOf_flowOf hZ, neg_add_cancel, flowOf_zero Z] using hi (-t) ht
  · by_cases hx' : x ∈ liouvilleSkeleton Z
    · exact liouvilleSkeleton_subset_relativeLiouvilleSkeleton hx'
    obtain ⟨t, ht, -⟩ := h.existsUnique_flowOf_mem_frontier hZ hx'
    exact mem_relativeLiouvilleSkeleton.mpr (.inr ⟨t, hi t hx, ht⟩)

/-- Closed stops correspond in order to closed invariant supersets of the skeleton.
The inverse intersects with the frontier of the chosen Liouville domain. -/
def relativeLiouvilleSkeletonOrderIso :
    {F : Set M // IsClosed F ∧ F ⊆ frontier W} ≃o
      {S : Set M // IsClosed S ∧ liouvilleSkeleton Z ⊆ S ∧ IsInvariant (flowOf Z) S} where
  toFun F := ⟨relativeLiouvilleSkeleton Z F,
    (h.isClosed_relativeLiouvilleSkeleton_iff hZ F.property.2).mpr F.property.1,
    liouvilleSkeleton_subset_relativeLiouvilleSkeleton, by
      intro t x hx
      have := h.finiteDimensional x
      have h₁ : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
      rw [flowOf_eq_globalFlow h₁ (h.isCompleteVectorField hZ)]
      exact isInvariant_relativeLiouvilleSkeleton h₁ (h.isCompleteVectorField hZ) t hx⟩
  invFun S := ⟨S.val ∩ frontier W, S.property.1.inter isClosed_frontier, inter_subset_right⟩
  left_inv F := Subtype.ext (h.relativeLiouvilleSkeleton_inter_frontier hZ F.property.2)
  right_inv S := Subtype.ext
    (h.relativeLiouvilleSkeleton_of_invariant hZ S.property.2.1 S.property.2.2)
  map_rel_iff' := by
    intro F G
    refine ⟨fun hFG ↦ ?_, fun hFG ↦ relativeLiouvilleSkeleton_mono hFG⟩
    change F.val ⊆ G.val
    rw [← h.relativeLiouvilleSkeleton_inter_frontier hZ G.property.2]
    exact subset_inter (subset_relativeLiouvilleSkeleton.trans hFG) F.property.2

/-- The forward map takes a stop to its relative skeleton. -/
@[simp] theorem coe_relativeLiouvilleSkeletonOrderIso_apply
    (F : {F : Set M // IsClosed F ∧ F ⊆ frontier W}) :
    (h.relativeLiouvilleSkeletonOrderIso hZ F).val = relativeLiouvilleSkeleton Z F.val :=
  by rfl

/-- The inverse reads off the stop on the chosen boundary. -/
@[simp] theorem coe_relativeLiouvilleSkeletonOrderIso_symm_apply
    (S : {S : Set M // IsClosed S ∧ liouvilleSkeleton Z ⊆ S ∧ IsInvariant (flowOf Z) S}) :
    ((h.relativeLiouvilleSkeletonOrderIso hZ).symm S).val = S.val ∩ frontier W :=
  by rfl

end TauCeti.IsLiouvilleCompletion
