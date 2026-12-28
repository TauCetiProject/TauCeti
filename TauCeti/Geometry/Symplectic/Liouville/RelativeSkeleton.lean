/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Flow.BoundaryTime
public import TauCeti.Topology.Algebra.Module.HalfLine
import TauCeti.Geometry.Manifold.Flow.SetFlowOut
import TauCeti.Geometry.Manifold.Flow.NormedSpace

/-!
# The relative skeleton of a stopped Liouville completion

Represent the ideal boundary by the frontier of a Liouville domain. A stop is a closed
subset of this frontier. The relative skeleton adds to the ordinary skeleton all trajectories
meeting the stop. Off the skeleton, the unique crossing of the frontier detects membership.
This gives closedness even though the union of the added trajectories need not itself be closed.
Boundary trace identifies closed invariant supersets of the skeleton with closed stops,
preserving inclusion in both directions.

See Ganatra, Pardon and Shende, *Covariantly functorial wrapped Floer theory on Liouville
sectors*, Remark 2.16.
-/

public section

open Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x} {F G W : Set M} {x : M}

/-- The ordinary skeleton together with all trajectories meeting the stop `F`. -/
def relativeLiouvilleSkeleton (Z : (x : M) → TangentSpace I x) (F : Set M) : Set M :=
  liouvilleSkeleton Z ∪ flowOut Z F

/-- A point is skeletal or its trajectory meets the stop. -/
theorem mem_relativeLiouvilleSkeleton :
    x ∈ relativeLiouvilleSkeleton Z F ↔ x ∈ liouvilleSkeleton Z ∨ ∃ t : ℝ, flowOf Z t x ∈ F :=
  or_congr_right mem_flowOut

/-- The ordinary skeleton lies in the relative skeleton for every stop. -/
theorem liouvilleSkeleton_subset_relativeLiouvilleSkeleton :
    liouvilleSkeleton Z ⊆ relativeLiouvilleSkeleton Z F :=
  subset_union_left

/-- The relative skeleton contains the stop. -/
theorem subset_relativeLiouvilleSkeleton : F ⊆ relativeLiouvilleSkeleton Z F :=
  subset_flowOut.trans subset_union_right

/-- Removing all stops recovers the ordinary skeleton. -/
@[simp] theorem relativeLiouvilleSkeleton_empty :
    relativeLiouvilleSkeleton Z ∅ = liouvilleSkeleton Z := by
  ext
  simp [mem_relativeLiouvilleSkeleton]

/-- A trajectory meets a union of stops precisely when it meets at least one of them. -/
theorem relativeLiouvilleSkeleton_union :
    relativeLiouvilleSkeleton Z (F ∪ G) =
      relativeLiouvilleSkeleton Z F ∪ relativeLiouvilleSkeleton Z G := by
  ext x
  simp only [mem_union, mem_relativeLiouvilleSkeleton, exists_or]
  tauto

/-- Enlarging the stop enlarges the relative skeleton. -/
theorem relativeLiouvilleSkeleton_mono (hFG : F ⊆ G) :
    relativeLiouvilleSkeleton Z F ⊆ relativeLiouvilleSkeleton Z G :=
  union_subset_union_right _ (flowOut_mono hFG)

/-- The relative skeleton is invariant under the flow of a complete `C¹` field. -/
theorem isInvariant_relativeLiouvilleSkeleton [T2Space M] [BoundarylessManifold I M]
    [IsManifold I 1 M] [CompleteSpace E] (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hc : IsCompleteVectorField Z) :
    IsInvariant (globalFlow Z hZ hc) (relativeLiouvilleSkeleton Z F) := by
  rintro s x (hx | hx)
  · exact liouvilleSkeleton_subset_relativeLiouvilleSkeleton
      (isInvariant_liouvilleSkeleton hZ hc s hx)
  · rw [← flowOf_eq_globalFlow hZ hc]
    exact Or.inr ((flowOf_mem_flowOut_iff (flowOf_flowOf hZ hc) s).mpr hx)

open scoped Pointwise

/-- For positive dilation the relative skeleton is the cone on the stop, including the
origin even for an empty stop. -/
theorem relativeLiouvilleSkeleton_dilation {c : ℝ} (hc : 0 < c) (F : Set E) :
    relativeLiouvilleSkeleton (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y) F =
      insert 0 (Ioi (0 : ℝ) • F) := by
  ext x
  refine (mem_relativeLiouvilleSkeleton (I := 𝓘(ℝ, E)) (Z := fun y : E ↦ c • y)
    (F := F) (x := x)).trans ?_
  rw [liouvilleSkeleton_dilation hc]
  simp only [mem_singleton_iff, flowOf_dilation, mem_insert_iff, Set.mem_smul, mem_Ioi]
  apply or_congr_right
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, inv_pos.mpr (Real.exp_pos (c * t)), _, ht, inv_smul_smul₀ (Real.exp_pos _).ne' x⟩
  · rintro ⟨r, hr, v, hv, rfl⟩
    refine ⟨-Real.log r / c, ?_⟩
    rwa [mul_div_cancel₀ _ hc.ne', Real.exp_neg, Real.exp_log hr, inv_smul_smul₀ hr.ne']

/-- A single stop gives the closed ray through it. Taking `c = 1 / 2` and a unit vector
in the plane gives the radial Liouville example. -/
theorem relativeLiouvilleSkeleton_dilation_singleton {c : ℝ} (hc : 0 < c) (v : E) :
    relativeLiouvilleSkeleton (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y) {v} = halfLine 0 v := by
  rw [relativeLiouvilleSkeleton_dilation hc]
  ext x
  simp only [mem_insert_iff, Set.mem_smul, mem_Ioi, mem_singleton_iff, exists_eq_left,
    mem_halfLine, zero_add]
  constructor
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨0, le_rfl, zero_smul ℝ v⟩
    · exact ⟨r, hr.le, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact hr.eq_or_lt.elim (fun h ↦ Or.inl (by rw [← h, zero_smul])) fun h ↦ Or.inr ⟨r, h, rfl⟩

/-- Two opposite stops for a positive dilation give the full line through them. -/
theorem relativeLiouvilleSkeleton_dilation_pair_neg {c : ℝ} (hc : 0 < c) (v : E) :
    relativeLiouvilleSkeleton (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y) {v, -v} =
      (ℝ ∙ v : Set E) := by
  rw [← singleton_union,
    relativeLiouvilleSkeleton_union (I := 𝓘(ℝ, E)) (Z := fun y : E ↦ c • y),
    relativeLiouvilleSkeleton_dilation_singleton hc,
    relativeLiouvilleSkeleton_dilation_singleton hc, halfLine_zero_union_halfLine_zero_neg]

/-- In the stabilization plane, stopping the radial flow at the two ends of the real
axis gives the real axis as relative skeleton. -/
theorem relativeLiouvilleSkeleton_dilation_realAxis {c : ℝ} (hc : 0 < c) :
    relativeLiouvilleSkeleton (I := 𝓘(ℝ, ℂ)) (fun z : ℂ ↦ c • z) {1, -1} =
      range Complex.ofReal := by
  rw [relativeLiouvilleSkeleton_dilation_pair_neg hc]
  ext z
  simp [Submodule.mem_span_singleton, Complex.real_smul]

namespace IsLiouvilleCompletion

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
include h hZ

/-- An escaping trajectory belongs to the relative skeleton precisely when its boundary
representative lies in the stop. -/
theorem mem_relativeLiouvilleSkeleton_iff (hF : F ⊆ frontier W) (hx : x ∉ liouvilleSkeleton Z) :
    x ∈ relativeLiouvilleSkeleton Z F ↔ flowOf Z (-liouvilleBoundaryTime Z W x) x ∈ F := by
  simp only [mem_relativeLiouvilleSkeleton, hx, false_or]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ht ↦ ⟨_, ht⟩⟩
  rw [(h.existsUnique_flowOf_mem_frontier hZ hx).unique
    (h.flowOf_neg_liouvilleBoundaryTime_mem_frontier hZ hx) (hF ht)]
  exact ht

/-- The complement consists of trajectories escaping to infinity in an unstopped direction. -/
theorem notMem_relativeLiouvilleSkeleton_iff (hF : F ⊆ frontier W) :
    x ∉ relativeLiouvilleSkeleton Z F ↔
      Tendsto (fun t ↦ flowOf Z t x) atTop (cocompact M) ∧
        flowOf Z (-liouvilleBoundaryTime Z W x) x ∈ frontier W \ F := by
  rw [← h.notMem_liouvilleSkeleton_iff hZ]
  constructor
  · intro hx
    have hs : x ∉ liouvilleSkeleton Z :=
      fun hsk ↦ hx (liouvilleSkeleton_subset_relativeLiouvilleSkeleton hsk)
    exact ⟨hs, h.flowOf_neg_liouvilleBoundaryTime_mem_frontier hZ hs,
      (h.mem_relativeLiouvilleSkeleton_iff hZ hF hs).not.mp hx⟩
  · rintro ⟨hs, -, hf⟩
    exact (h.mem_relativeLiouvilleSkeleton_iff hZ hF hs).not.mpr hf

/-- Intersecting the relative skeleton with the chosen boundary recovers the stop. -/
theorem relativeLiouvilleSkeleton_inter_frontier (hF : F ⊆ frontier W) :
    relativeLiouvilleSkeleton Z F ∩ frontier W = F := by
  refine Subset.antisymm (fun x ⟨hx, hw⟩ ↦ ?_) fun x hx ↦
    ⟨subset_relativeLiouvilleSkeleton hx, hF hx⟩
  have hf := (h.mem_relativeLiouvilleSkeleton_iff hZ hF
    (h.notMem_liouvilleSkeleton_of_mem_frontier hZ hw)).mp hx
  rwa [h.liouvilleBoundaryTime_of_mem_frontier hZ hw, neg_zero, flowOf_zero Z] at hf

/-- The relative skeleton is closed exactly when the boundary stop is closed. -/
theorem isClosed_relativeLiouvilleSkeleton_iff (hF : F ⊆ frontier W) :
    IsClosed (relativeLiouvilleSkeleton Z F) ↔ IsClosed F := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [← h.relativeLiouvilleSkeleton_inter_frontier hZ hF]
    exact hc.inter isClosed_frontier
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hs : x ∉ liouvilleSkeleton Z :=
    fun hsk ↦ hx (liouvilleSkeleton_subset_relativeLiouvilleSkeleton hsk)
  have hf := (h.mem_relativeLiouvilleSkeleton_iff hZ hF hs).not.mp hx
  filter_upwards [(h.isCompact_liouvilleSkeleton hZ).isClosed.isOpen_compl.mem_nhds hs,
    (h.contMDiffAt_flowOf_neg_liouvilleBoundaryTime hZ hs).continuousAt
      (hc.isOpen_compl.mem_nhds hf)] with y hy hyF
  exact (h.mem_relativeLiouvilleSkeleton_iff hZ hF hy).not.mpr hyF

/-- For a boundary stop the relative skeleton is compact exactly when the stop is empty. -/
theorem isCompact_relativeLiouvilleSkeleton_iff (hF : F ⊆ frontier W) :
    IsCompact (relativeLiouvilleSkeleton Z F) ↔ F = ∅ := by
  refine ⟨fun hc ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, ?_⟩
  · apply h.notMem_liouvilleSkeleton_of_mem_frontier hZ (hF hx)
    refine mem_liouvilleSkeleton.mpr ⟨_, hc, fun t _ ↦
      mem_relativeLiouvilleSkeleton.mpr (Or.inr ⟨-t, ?_⟩)⟩
    rwa [h.flowOf_flowOf hZ, neg_add_cancel, flowOf_zero Z]
  · rintro rfl
    rw [relativeLiouvilleSkeleton_empty]
    exact h.isCompact_liouvilleSkeleton hZ

/-- The boundary trace recovers any invariant superset of the skeleton, even without
closedness. Each non-skeletal orbit meets the frontier. -/
theorem relativeLiouvilleSkeleton_of_invariant {S : Set M} (hs : liouvilleSkeleton Z ⊆ S)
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
      {S : Set M // IsClosed S ∧ liouvilleSkeleton Z ⊆ S ∧ IsInvariant (flowOf Z) S} :=
  Equiv.toOrderIso
    { toFun F := ⟨relativeLiouvilleSkeleton Z F,
        (h.isClosed_relativeLiouvilleSkeleton_iff hZ F.property.2).mpr F.property.1,
        liouvilleSkeleton_subset_relativeLiouvilleSkeleton, by
          intro t x hx
          have := h.finiteDimensional x
          have h₁ : ContMDiff I I.tangent 1 (T% Z) :=
            (h.contMDiff_of_interior_eq hZ).of_le (by simp)
          rw [flowOf_eq_globalFlow h₁ (h.isCompleteVectorField hZ)]
          exact isInvariant_relativeLiouvilleSkeleton h₁ (h.isCompleteVectorField hZ) t hx⟩
      invFun S := ⟨S.val ∩ frontier W, S.property.1.inter isClosed_frontier, inter_subset_right⟩
      left_inv F := Subtype.ext (h.relativeLiouvilleSkeleton_inter_frontier hZ F.property.2)
      right_inv S := Subtype.ext
        (h.relativeLiouvilleSkeleton_of_invariant hZ S.property.2.1 S.property.2.2) }
    (fun _ _ hFG ↦ relativeLiouvilleSkeleton_mono hFG)
    (fun _ _ hST ↦ inter_subset_inter_left (frontier W) hST)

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

end IsLiouvilleCompletion

end TauCeti
