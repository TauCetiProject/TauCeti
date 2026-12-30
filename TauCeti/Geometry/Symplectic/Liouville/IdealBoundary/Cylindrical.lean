/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.CylindricalSet.Basic
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Basic

/-!
# The ideal boundary of a cylindrical set

For a complete C¹ field, a direction belongs to the boundary at infinity of a set when its
trajectory eventually stays in the set. For incomplete fields the test includes the default
values of `flowOf` outside the maximal flow domain.

On a Liouville completion, this boundary determines a cylindrical set up to
modification on a compact set. It is the quotient image of the cylindrical part outside
any compact set witnessing cylindricality. The boundary of an open cylindrical set is open, and that
of a closed cylindrical set is compact.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.2.
-/

public section

open Filter Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x} {s u : Set M}

/-- The boundary at infinity of `s` consists of the classes with some representative `x` off
the skeleton such that `flowOf Z t x ∈ s` for all sufficiently large `t`.

The intended setting is a complete field. Outside the maximal flow domain, `flowOf Z t x`
defaults to `x`. Thus after finite forward blowup the test reduces to `x ∈ s`, even if the
trajectory immediately leaves `s`. The test can then depend on the representative. -/
def liouvilleBoundaryAtInfinity (Z : (x : M) → TangentSpace I x) (s : Set M) :
    Set (IdealContactBoundary Z) :=
  IdealContactBoundary.mk '' {x : ↥(liouvilleSkeleton Z)ᶜ | ∀ᶠ t in atTop, flowOf Z t x ∈ s}

/-- The boundary is the quotient image of the points off the skeleton for which
`flowOf` eventually takes values in the set. -/
theorem liouvilleBoundaryAtInfinity_def :
    liouvilleBoundaryAtInfinity Z s =
      IdealContactBoundary.mk '' {x : ↥(liouvilleSkeleton Z)ᶜ |
        ∀ᶠ t in atTop, flowOf Z t x ∈ s} := by
  rw [liouvilleBoundaryAtInfinity]

/-- A direction belongs to the boundary if some representative passes the eventual `flowOf` test. -/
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
    (hZ : ContMDiff I I.tangent 1 (T% Z))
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

/-- For a complete C¹ field, a point tests membership of its direction in the boundary
at infinity if forward flow preserves and reflects membership at that point. -/
theorem mk_mem_liouvilleBoundaryAtInfinity_iff_of_invariant [IsManifold I 1 M] [T2Space M]
    (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hc : IsCompleteVectorField Z) (x : ↥(liouvilleSkeleton Z)ᶜ)
    (hs : ∀ t : ℝ, 0 ≤ t → (flowOf Z t x ∈ s ↔ (x : M) ∈ s)) :
    IdealContactBoundary.mk x ∈ liouvilleBoundaryAtInfinity Z s ↔ (x : M) ∈ s := by
  rw [mk_mem_liouvilleBoundaryAtInfinity_iff hZ hc]
  exact (eventually_congr ((eventually_ge_atTop (0 : ℝ)).mono hs)).trans eventually_const

/-- For a complete C¹ field, the boundary at infinity of an intersection is the
intersection of the boundaries at infinity. -/
theorem liouvilleBoundaryAtInfinity_inter [IsManifold I 1 M] [T2Space M]
    (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hc : IsCompleteVectorField Z) :
    liouvilleBoundaryAtInfinity Z (s ∩ u) =
      liouvilleBoundaryAtInfinity Z s ∩ liouvilleBoundaryAtInfinity Z u := by
  ext q
  obtain ⟨x, rfl⟩ := IdealContactBoundary.mk_surjective q
  simp only [mem_inter_iff, mk_mem_liouvilleBoundaryAtInfinity_iff hZ hc, eventually_and]

/-- For a complete C¹ field, the boundary at infinity is the quotient image of the
cylindrical part outside the exceptional region.
It suffices that points of the set starting outside the exceptional region stay in the set
for all forward time. The exceptional region may be any subset of a compact set. -/
theorem liouvilleBoundaryAtInfinity_eq_image [IsManifold I 1 M] [T2Space M]
    (hZ : ContMDiff I I.tangent 1 (T% Z))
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
    have hy := (flowOf_mem_liouvilleSkeleton_iff hZ t).not.2 x.property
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

/-- On a Liouville completion, subsets agreeing outside a compact set have the same
boundary at infinity. -/
theorem liouvilleBoundaryAtInfinity_congr (he : ∀ᶠ x in cocompact M, x ∈ s ↔ x ∈ u) :
    liouvilleBoundaryAtInfinity Z s = liouvilleBoundaryAtInfinity Z u := by
  rw [liouvilleBoundaryAtInfinity_def, liouvilleBoundaryAtInfinity_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  exact eventually_congr (((h.notMem_liouvilleSkeleton_iff hZ).mp x.property).eventually he)

end IsLiouvilleCompletion

section

variable [IsManifold I 1 M] [T2Space M]
  (hZ : ContMDiff I I.tangent 1 (T% Z)) (hc : IsCompleteVectorField Z)
include hZ hc

omit hc in
/-- For a point off the skeleton, membership of `flowOf` in a cylindrical set eventually
agrees with membership at a fixed time. After finite forward blowup both values of `flowOf`
can be taken to be the starting point. -/
theorem IsCylindricalAtInfinity.exists_eventually_flowOf_mem_iff
    (hs : IsCylindricalAtInfinity Z s) (x : ↥(liouvilleSkeleton Z)ᶜ) :
    ∃ a : ℝ, ∀ᶠ t in atTop, flowOf Z t x ∈ s ↔ flowOf Z a x ∈ s := by
  by_cases hd : ∀ t : ℝ, 0 ≤ t → (t, (x : M)) ∈ flowDomain Z
  · obtain ⟨K, hK, hs⟩ := isCylindricalAtInfinity_iff_exists_isCompact.mp hs
    obtain ⟨a, ha, hout⟩ : ∃ a : ℝ, 0 ≤ a ∧ flowOf Z a x ∉ K := by
      by_contra! h
      exact x.property (mem_liouvilleSkeleton.mpr ⟨K, hK, h⟩)
    refine ⟨a, ?_⟩
    filter_upwards [eventually_ge_atTop a] with t ht
    have he := (mem_flowDomain_flowOf_and_flowOf_eq_add hZ (hd t (ha.trans ht))
      (hd a ha) right_mem_uIcc).2
    simpa only [he, add_sub_cancel] using hs _ hout (t - a) (sub_nonneg.mpr ht)
  · push Not at hd
    obtain ⟨a, ha, hout⟩ := hd
    refine ⟨a, ?_⟩
    filter_upwards [eventually_ge_atTop a] with t ht
    have ht' : (t, (x : M)) ∉ flowDomain Z := fun h ↦
      hout (uIcc_subset_setOf_mem_flowDomain h (Icc_subset_uIcc ⟨ha, ht⟩))
    rw [flowOf_of_notMem ht', flowOf_of_notMem hout]

/-- For a complete field, membership in a cylindrical set stabilizes to membership of the
direction in the boundary at infinity. -/
theorem IsCylindricalAtInfinity.eventually_flowOf_mem_iff
    (hs : IsCylindricalAtInfinity Z s)
    (x : ↥(liouvilleSkeleton Z)ᶜ) :
    ∀ᶠ t in atTop, flowOf Z t x ∈ s ↔
      IdealContactBoundary.mk x ∈ liouvilleBoundaryAtInfinity Z s := by
  obtain ⟨a, he⟩ := hs.exists_eventually_flowOf_mem_iff hZ x
  rw [mk_mem_liouvilleBoundaryAtInfinity_iff hZ hc,
    eventually_congr he, eventually_const]
  exact he

/-- For a complete C¹ field, complementing a cylindrical set complements its
directions at infinity. -/
theorem liouvilleBoundaryAtInfinity_compl (hs : IsCylindricalAtInfinity Z s) :
    liouvilleBoundaryAtInfinity Z sᶜ = (liouvilleBoundaryAtInfinity Z s)ᶜ := by
  ext q
  obtain ⟨x, rfl⟩ := IdealContactBoundary.mk_surjective q
  rw [mk_mem_liouvilleBoundaryAtInfinity_iff hZ hc]
  exact (eventually_congr ((hs.eventually_flowOf_mem_iff hZ hc x).mono
    fun _ ht ↦ not_congr ht)).trans eventually_const

omit hc in
/-- The boundary at infinity distributes over a union if the first set is cylindrical.
This holds even when the eventual membership test uses the default values of `flowOf`. -/
theorem liouvilleBoundaryAtInfinity_union (hs : IsCylindricalAtInfinity Z s) :
    liouvilleBoundaryAtInfinity Z (s ∪ u) =
      liouvilleBoundaryAtInfinity Z s ∪ liouvilleBoundaryAtInfinity Z u := by
  refine Subset.antisymm ?_ (union_subset (liouvilleBoundaryAtInfinity_mono subset_union_left)
    (liouvilleBoundaryAtInfinity_mono subset_union_right))
  intro q hq
  obtain ⟨x, hx, rfl⟩ := mem_liouvilleBoundaryAtInfinity_iff.mp hq
  obtain ⟨a, he⟩ := hs.exists_eventually_flowOf_mem_iff hZ x
  by_cases ha : flowOf Z a x ∈ s
  · exact Or.inl (mem_liouvilleBoundaryAtInfinity_iff.mpr
      ⟨x, he.mono fun _ ht ↦ ht.mpr ha, rfl⟩)
  · exact Or.inr (mem_liouvilleBoundaryAtInfinity_iff.mpr
      ⟨x, (hx.and he).mono fun _ ht ↦ ht.1.resolve_left (mt ht.2.mp ha), rfl⟩)

/-- Cylindrical sets agreeing outside a compact set have the same boundary at infinity
for any complete C¹ field, even when the skeleton is noncompact. -/
theorem IsCylindricalAtInfinity.liouvilleBoundaryAtInfinity_congr
    (hs : IsCylindricalAtInfinity Z s) (hu : IsCylindricalAtInfinity Z u)
    (he : ∀ᶠ x in cocompact M, x ∈ s ↔ x ∈ u) :
    liouvilleBoundaryAtInfinity Z s = liouvilleBoundaryAtInfinity Z u := by
  obtain ⟨K, hk, h⟩ := hasBasis_cocompact.eventually_iff.mp he
  ext q
  obtain ⟨x, rfl⟩ := IdealContactBoundary.mk_surjective q
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    ((hs.eventually_flowOf_mem_iff hZ hc x).and
      (hu.eventually_flowOf_mem_iff hZ hc x))
  have hcont := (hc.isMIntegralCurve_flowOf hZ x).continuous
  obtain ⟨t, ht, hx⟩ :=
    hcont.continuousOn.exists_flowOf_notMem_of_notMem_liouvilleSkeleton b x.property hk
  exact (hb t ht).1.symm.trans ((h hx).trans (hb t ht).2)

/-- For a complete C¹ field whose skeleton lies in a compact set, two cylindrical sets
have the same boundary at infinity precisely when they agree outside some compact set. -/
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
  · exact hs.liouvilleBoundaryAtInfinity_congr hZ hc hu

end

namespace IsLiouvilleCompletion

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
include h hZ

/-- On a Liouville completion, the boundary at infinity of an open cylindrical set is open. -/
theorem isOpen_liouvilleBoundaryAtInfinity (hs : IsCylindricalAtInfinity Z s) (ho : IsOpen s) :
    IsOpen (liouvilleBoundaryAtInfinity Z s) := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  have hc := h.isCompleteVectorField hZ
  refine IdealContactBoundary.isQuotientMap_mk.isOpen_preimage.1
    (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_)
  have := h.finiteDimensional x
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K, hK, hKs⟩ := isCylindricalAtInfinity_iff_exists_isCompact.1 hs
  -- Flow `x` out of `K`. Nearby points are then in `s` and outside `K` too, so they stay in `s`.
  obtain ⟨a, ha⟩ := (((mk_mem_liouvilleBoundaryAtInfinity_iff hZ1 hc x).1 hx).and
    (((h.notMem_liouvilleSkeleton_iff hZ).1 x.property).eventually hK.compl_mem_cocompact)).exists
  have hcont : Continuous fun y : ↥(liouvilleSkeleton Z)ᶜ ↦ flowOf Z a y := by
    rw [flowOf_eq_globalFlow hZ1 hc]
    exact ((globalFlow Z hZ1 hc).continuous_toFun a).comp continuous_subtypeVal
  filter_upwards [((ho.inter hK.isClosed.isOpen_compl).preimage hcont).mem_nhds ha] with y hy
  rw [mem_preimage, mk_mem_liouvilleBoundaryAtInfinity_iff hZ1 hc]
  filter_upwards [eventually_ge_atTop a] with t ht
  rw [← sub_add_cancel t a, ← h.flowOf_flowOf hZ]
  exact (hKs _ hy.2 (t - a) (sub_nonneg.2 ht)).2 hy.1

/-- On a Liouville completion, the boundary at infinity of a closed cylindrical set is closed. -/
theorem isClosed_liouvilleBoundaryAtInfinity (hs : IsCylindricalAtInfinity Z s)
    (hcl : IsClosed s) : IsClosed (liouvilleBoundaryAtInfinity Z s) := by
  rw [← isOpen_compl_iff, ← liouvilleBoundaryAtInfinity_compl
    ((h.contMDiff_of_interior_eq hZ).of_le (by simp)) (h.isCompleteVectorField hZ) hs]
  exact h.isOpen_liouvilleBoundaryAtInfinity hZ hs.compl hcl.isOpen_compl

/-- On a Liouville completion, the boundary at infinity of a closed cylindrical set is compact. -/
theorem isCompact_liouvilleBoundaryAtInfinity (hs : IsCylindricalAtInfinity Z s)
    (hcl : IsClosed s) : IsCompact (liouvilleBoundaryAtInfinity Z s) :=
  have := h.compactSpace_idealContactBoundary hZ
  (h.isClosed_liouvilleBoundaryAtInfinity hZ hs hcl).isCompact

end IsLiouvilleCompletion

end TauCeti
