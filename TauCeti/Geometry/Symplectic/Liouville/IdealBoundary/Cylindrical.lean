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

namespace IsLiouvilleCompletion

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
include h hZ

/-- On a Liouville completion, the tail condition can be tested on any representative. -/
theorem mk_mem_liouvilleBoundaryAtInfinity_iff
    (x : ↥(liouvilleSkeleton Z)ᶜ) :
    IdealContactBoundary.mk x ∈ liouvilleBoundaryAtInfinity Z s ↔
      ∀ᶠ t in atTop, flowOf Z t x ∈ s := by
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  obtain ⟨a, ha⟩ := (IdealContactBoundary.mk_eq_mk_iff
    ((h.contMDiff_of_interior_eq hZ).of_le (by simp))).mp he
  change ∀ᶠ t in atTop, flowOf Z t y ∈ s at hy
  filter_upwards [(tendsto_atTop_add_const_right atTop a tendsto_id).eventually hy] with t ht
  rw [← ha, h.flowOf_flowOf hZ]
  exact ht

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
      rw [h.mk_mem_liouvilleBoundaryAtInfinity_iff hZ]
      refine ⟨fun ht ↦ ?_, fun hvx ↦ (eventually_ge_atTop 0).mono fun t ht ↦ (hv t ht).2 hvx⟩
      obtain ⟨t, ht, htx⟩ := ((eventually_ge_atTop 0).and ht).exists
      exact (hv t ht).1 htx
    rw [← test s hxs, he, test u hxu]
  · intro he
    ext q
    obtain ⟨x, rfl⟩ := IdealContactBoundary.mk_surjective q
    have ht := ((h.notMem_liouvilleSkeleton_iff hZ).mp x.property).eventually he
    rw [h.mk_mem_liouvilleBoundaryAtInfinity_iff hZ,
      h.mk_mem_liouvilleBoundaryAtInfinity_iff hZ]
    exact eventually_congr ht

end IsLiouvilleCompletion

end TauCeti
