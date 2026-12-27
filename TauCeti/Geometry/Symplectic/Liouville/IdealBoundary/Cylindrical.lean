/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.CylindricalSet
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Basic

/-!
# The ideal boundary of a cylindrical set

A direction belongs to the boundary at infinity of a set if its trajectory eventually stays
in the set. On a Liouville completion, this boundary determines a cylindrical set up to
modification on a compact set.
-/

public section

open Filter Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x} {s u : Set M}

/-- The boundary at infinity of a subset consists of the classes of trajectories off the
skeleton with a forward tail contained in the subset. -/
def liouvilleBoundaryAtInfinity (Z : (x : M) → TangentSpace I x) (s : Set M) :
    Set (IdealContactBoundary Z) :=
  IdealContactBoundary.mk '' {x : ↥(liouvilleSkeleton Z)ᶜ | ∀ᶠ t in atTop, flowOf Z t x ∈ s}

/-- The boundary is the image of the points whose forward trajectories eventually stay in
the set. -/
theorem liouvilleBoundaryAtInfinity_def :
    liouvilleBoundaryAtInfinity Z s =
      IdealContactBoundary.mk '' {x : ↥(liouvilleSkeleton Z)ᶜ | ∀ᶠ t in atTop, flowOf Z t x ∈ s} := by
  rw [liouvilleBoundaryAtInfinity]

/-- A direction belongs to the boundary if some representative has a forward tail in the set. -/
theorem mem_liouvilleBoundaryAtInfinity_iff {q : IdealContactBoundary Z} :
    q ∈ liouvilleBoundaryAtInfinity Z s ↔
      ∃ x : ↥(liouvilleSkeleton Z)ᶜ, (∀ᶠ t in atTop, flowOf Z t x ∈ s) ∧
        IdealContactBoundary.mk x = q := by
  simp only [liouvilleBoundaryAtInfinity_def, mem_image, Set.mem_ofPred_eq]

/-- For a complete C¹ field, the tail condition can be tested on any representative. -/
theorem mk_mem_liouvilleBoundaryAtInfinity_iff [IsManifold I 1 M] [T2Space M]
    [BoundarylessManifold I M] (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hc : IsCompleteVectorField Z) (x : ↥(liouvilleSkeleton Z)ᶜ) :
    IdealContactBoundary.mk x ∈ liouvilleBoundaryAtInfinity Z s ↔
      ∀ᶠ t in atTop, flowOf Z t x ∈ s := by
  rw [mem_liouvilleBoundaryAtInfinity_iff]
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  obtain ⟨a, ha⟩ := (IdealContactBoundary.mk_eq_mk_iff hZ).mp he
  filter_upwards [(tendsto_atTop_add_const_right atTop a tendsto_id).eventually hy] with t ht
  rw [← ha, flowOf_flowOf hZ hc]
  exact ht

namespace IsLiouvilleCompletion

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
include h hZ

/-- Changing a subset on a compact set preserves its boundary at infinity, since each
trajectory off the skeleton eventually leaves that compact set. -/
theorem liouvilleBoundaryAtInfinity_congr (he : ∀ᶠ x in cocompact M, x ∈ s ↔ x ∈ u) :
    liouvilleBoundaryAtInfinity Z s = liouvilleBoundaryAtInfinity Z u := by
  rw [liouvilleBoundaryAtInfinity_def, liouvilleBoundaryAtInfinity_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  exact eventually_congr (((h.notMem_liouvilleSkeleton_iff hZ).mp x.property).eventually he)

/-- Two cylindrical sets have the same ideal boundary precisely when they agree outside
some compact set. -/
theorem liouvilleBoundaryAtInfinity_eq_iff (hs : IsCylindricalAtInfinity Z s)
    (hu : IsCylindricalAtInfinity Z u) :
    liouvilleBoundaryAtInfinity Z s = liouvilleBoundaryAtInfinity Z u ↔
      ∀ᶠ x in cocompact M, x ∈ s ↔ x ∈ u := by
  constructor
  · intro he
    rw [isCylindricalAtInfinity_def] at hs hu
    filter_upwards [hs, hu, (h.isCompact_liouvilleSkeleton hZ).compl_mem_cocompact]
      with x hxs hxu hx
    have test (v : Set M) (hv : ∀ t : ℝ, 0 ≤ t → (flowOf Z t x ∈ v ↔ x ∈ v)) :
        IdealContactBoundary.mk ⟨x, hx⟩ ∈ liouvilleBoundaryAtInfinity Z v ↔ x ∈ v := by
      rw [mk_mem_liouvilleBoundaryAtInfinity_iff
        ((h.contMDiff_of_interior_eq hZ).of_le (by simp)) (h.isCompleteVectorField hZ)]
      exact (eventually_congr ((eventually_ge_atTop (0 : ℝ)).mono hv)).trans eventually_const
    rw [← test s hxs, he, test u hxu]
  · exact h.liouvilleBoundaryAtInfinity_congr hZ

end IsLiouvilleCompletion

end TauCeti
