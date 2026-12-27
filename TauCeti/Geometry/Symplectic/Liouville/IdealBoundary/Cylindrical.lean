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
modification on a compact set. It is the quotient image of the cylindrical part outside
any compact set witnessing cylindricality.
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
      IdealContactBoundary.mk '' {x : ↥(liouvilleSkeleton Z)ᶜ |
        ∀ᶠ t in atTop, flowOf Z t x ∈ s} := by
  rw [liouvilleBoundaryAtInfinity]

/-- A direction belongs to the boundary if some representative has a forward tail in the set. -/
theorem mem_liouvilleBoundaryAtInfinity_iff {q : IdealContactBoundary Z} :
    q ∈ liouvilleBoundaryAtInfinity Z s ↔
      ∃ x : ↥(liouvilleSkeleton Z)ᶜ, (∀ᶠ t in atTop, flowOf Z t x ∈ s) ∧
        IdealContactBoundary.mk x = q := by
  simp only [liouvilleBoundaryAtInfinity_def, mem_image, Set.mem_ofPred_eq]

/-- The empty set has no directions at infinity. -/
@[simp] theorem liouvilleBoundaryAtInfinity_empty :
    liouvilleBoundaryAtInfinity Z ∅ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun q hq ↦ ?_
  obtain ⟨x, hx, _⟩ := mem_liouvilleBoundaryAtInfinity_iff.mp hq
  exact hx.exists.choose_spec

/-- Every direction belongs to the boundary of the whole manifold. -/
@[simp] theorem liouvilleBoundaryAtInfinity_univ :
    liouvilleBoundaryAtInfinity Z univ = univ := by
  ext q
  obtain ⟨x, rfl⟩ := IdealContactBoundary.mk_surjective q
  exact iff_of_true (mem_liouvilleBoundaryAtInfinity_iff.mpr
    ⟨x, Eventually.of_forall fun _ ↦ mem_univ _, rfl⟩) (mem_univ _)

/-- Inclusion of subsets induces inclusion of their boundaries at infinity. -/
@[gcongr] theorem liouvilleBoundaryAtInfinity_mono (hs : s ⊆ u) :
    liouvilleBoundaryAtInfinity Z s ⊆ liouvilleBoundaryAtInfinity Z u := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := mem_liouvilleBoundaryAtInfinity_iff.mp hq
  exact mem_liouvilleBoundaryAtInfinity_iff.mpr ⟨x, hx.mono fun _ ht ↦ hs ht, rfl⟩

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

/-- If forward flow preserves membership at a point, the point itself tests its direction. -/
theorem mk_mem_liouvilleBoundaryAtInfinity_iff_of_invariant [IsManifold I 1 M] [T2Space M]
    [BoundarylessManifold I M] (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hc : IsCompleteVectorField Z) (x : ↥(liouvilleSkeleton Z)ᶜ)
    (hs : ∀ t : ℝ, 0 ≤ t → (flowOf Z t x ∈ s ↔ (x : M) ∈ s)) :
    IdealContactBoundary.mk x ∈ liouvilleBoundaryAtInfinity Z s ↔ (x : M) ∈ s := by
  rw [mk_mem_liouvilleBoundaryAtInfinity_iff hZ hc]
  exact (eventually_congr ((eventually_ge_atTop (0 : ℝ)).mono hs)).trans eventually_const

/-- A trajectory eventually lies in an intersection exactly when it does so in each set. -/
theorem liouvilleBoundaryAtInfinity_inter [IsManifold I 1 M] [T2Space M]
    [BoundarylessManifold I M] (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hc : IsCompleteVectorField Z) :
    liouvilleBoundaryAtInfinity Z (s ∩ u) =
      liouvilleBoundaryAtInfinity Z s ∩ liouvilleBoundaryAtInfinity Z u := by
  ext q
  obtain ⟨x, rfl⟩ := IdealContactBoundary.mk_surjective q
  simp only [mem_inter_iff, mk_mem_liouvilleBoundaryAtInfinity_iff hZ hc, eventually_and]

/-- The boundary is the quotient image of the cylindrical part outside a compact set.
It suffices that points of the set starting outside the exceptional region stay in the set
for all forward time. The exceptional region may be any subset of a compact set. -/
theorem liouvilleBoundaryAtInfinity_eq_image [IsManifold I 1 M] [T2Space M]
    [BoundarylessManifold I M] (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hc : IsCompleteVectorField Z) {K : Set M} (hK : Kᶜ ∈ cocompact M)
    (hs : ∀ x ∈ s \ K, ∀ t : ℝ, 0 ≤ t → flowOf Z t x ∈ s) :
    liouvilleBoundaryAtInfinity Z s =
      IdealContactBoundary.mk '' {x : ↥(liouvilleSkeleton Z)ᶜ | (x : M) ∈ s \ K} := by
  ext q
  constructor
  · intro hq
    obtain ⟨x, hx, rfl⟩ := mem_liouvilleBoundaryAtInfinity_iff.mp hq
    obtain ⟨a, ha⟩ := eventually_atTop.1 hx
    obtain ⟨C, hC, hCK⟩ := mem_cocompact.mp hK
    have hcont := (hc.isMIntegralCurve_flowOf hZ x).continuous
    obtain ⟨t, hat, ht⟩ :=
      hcont.continuousOn.exists_flowOf_notMem_of_notMem_liouvilleSkeleton a x.property hC
    have hy : flowOf Z t x ∉ liouvilleSkeleton Z := by
      intro hy
      obtain ⟨B, hB, htrap⟩ := mem_liouvilleSkeleton.mp hy
      obtain ⟨u, hu, hnot⟩ :=
        hcont.continuousOn.exists_flowOf_notMem_of_notMem_liouvilleSkeleton t x.property hB
      apply hnot
      simpa only [flowOf_flowOf hZ hc, sub_add_cancel] using htrap (u - t) (sub_nonneg.mpr hu)
    exact ⟨⟨flowOf Z t x, hy⟩, ⟨ha t hat, hCK ht⟩,
      (IdealContactBoundary.mk_eq_mk_of_flowOf_eq (x := x) (t := t) rfl).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_liouvilleBoundaryAtInfinity_iff.mpr
      ⟨x, (eventually_ge_atTop (0 : ℝ)).mono (hs x hx), rfl⟩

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

end IsLiouvilleCompletion

section

variable [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]
  (hZ : ContMDiff I I.tangent 1 (T% Z)) (hc : IsCompleteVectorField Z)
include hZ hc

/-- Membership in a cylindrical set stabilizes along each trajectory off the skeleton. -/
theorem eventually_mem_iff_of_isCylindricalAtInfinity (hs : IsCylindricalAtInfinity Z s)
    (x : ↥(liouvilleSkeleton Z)ᶜ) :
    ∀ᶠ t in atTop, flowOf Z t x ∈ s ↔
      IdealContactBoundary.mk x ∈ liouvilleBoundaryAtInfinity Z s := by
  obtain ⟨K, hK, hs⟩ := isCylindricalAtInfinity_iff_exists_isCompact.mp hs
  have hcont := (hc.isMIntegralCurve_flowOf hZ x).continuous
  obtain ⟨a, _, ha⟩ :=
    hcont.continuousOn.exists_flowOf_notMem_of_notMem_liouvilleSkeleton 0 x.property hK
  have he : ∀ᶠ t in atTop, flowOf Z t x ∈ s ↔ flowOf Z a x ∈ s := by
    filter_upwards [eventually_ge_atTop a] with t ht
    simpa only [flowOf_flowOf hZ hc, sub_add_cancel] using hs _ ha (t - a) (sub_nonneg.mpr ht)
  rw [mk_mem_liouvilleBoundaryAtInfinity_iff hZ hc,
    eventually_congr he, eventually_const]
  exact he

/-- Complementing a cylindrical set complements its directions at infinity. -/
theorem liouvilleBoundaryAtInfinity_compl (hs : IsCylindricalAtInfinity Z s) :
    liouvilleBoundaryAtInfinity Z sᶜ = (liouvilleBoundaryAtInfinity Z s)ᶜ := by
  ext q
  obtain ⟨x, rfl⟩ := IdealContactBoundary.mk_surjective q
  rw [mk_mem_liouvilleBoundaryAtInfinity_iff hZ hc]
  exact (eventually_congr ((eventually_mem_iff_of_isCylindricalAtInfinity hZ hc hs x).mono
    fun _ ht ↦ not_congr ht)).trans eventually_const

/-- The boundary distributes over a union if just the first set is cylindrical. -/
theorem liouvilleBoundaryAtInfinity_union (hs : IsCylindricalAtInfinity Z s) :
    liouvilleBoundaryAtInfinity Z (s ∪ u) =
      liouvilleBoundaryAtInfinity Z s ∪ liouvilleBoundaryAtInfinity Z u := by
  ext q
  obtain ⟨x, rfl⟩ := IdealContactBoundary.mk_surjective q
  have test := mk_mem_liouvilleBoundaryAtInfinity_iff hZ hc (s := u) x
  rw [mem_union, test, mk_mem_liouvilleBoundaryAtInfinity_iff hZ hc]
  exact (eventually_congr ((eventually_mem_iff_of_isCylindricalAtInfinity hZ hc hs x).mono
    fun _ ht ↦ or_congr ht Iff.rfl)).trans eventually_or_distrib_left

/-- If the skeleton lies in a compact set, two cylindrical sets have the same ideal
boundary precisely when they agree outside some compact set. -/
theorem liouvilleBoundaryAtInfinity_eq_iff
    (hK : (liouvilleSkeleton Z)ᶜ ∈ cocompact M)
    (hs : IsCylindricalAtInfinity Z s)
    (hu : IsCylindricalAtInfinity Z u) :
    liouvilleBoundaryAtInfinity Z s = liouvilleBoundaryAtInfinity Z u ↔
      ∀ᶠ x in cocompact M, x ∈ s ↔ x ∈ u := by
  constructor
  · intro he
    rw [isCylindricalAtInfinity_def] at hs hu
    filter_upwards [hs, hu, hK]
      with x hxs hxu hx
    rw [← mk_mem_liouvilleBoundaryAtInfinity_iff_of_invariant hZ hc ⟨x, hx⟩ hxs, he,
      mk_mem_liouvilleBoundaryAtInfinity_iff_of_invariant hZ hc ⟨x, hx⟩ hxu]
  · intro he
    obtain ⟨K, hk, h⟩ := hasBasis_cocompact.eventually_iff.mp he
    ext q
    obtain ⟨x, rfl⟩ := IdealContactBoundary.mk_surjective q
    obtain ⟨b, hb⟩ := eventually_atTop.mp
      ((eventually_mem_iff_of_isCylindricalAtInfinity hZ hc hs x).and
        (eventually_mem_iff_of_isCylindricalAtInfinity hZ hc hu x))
    have hcont := (hc.isMIntegralCurve_flowOf hZ x).continuous
    obtain ⟨t, ht, hx⟩ :=
      hcont.continuousOn.exists_flowOf_notMem_of_notMem_liouvilleSkeleton b x.property hk
    exact (hb t ht).1.symm.trans ((h hx).trans (hb t ht).2)

end

end TauCeti
