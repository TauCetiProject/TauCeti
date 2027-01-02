/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Irreducible.Covering.HalfBall
public import TauCeti.Topology.Covering.Sections
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Category.TopCat.Sphere

/-!
# Compatible covering charts along innermost disk boundaries

Connected downstairs sphere slices lie in one covering sheet upstairs.
Innermostness excludes all other sheets meeting the disk, including sheets
which might otherwise lie entirely inside it. Restricting compatible charts
therefore gives actual local homeomorphisms on the disk and its image.
-/

public section

universe u

section

open Set Topology

variable {E X I : Type*} [TopologicalSpace E]

/-- A connected boundary slice belongs to one sheet of a partition into relatively clopen sheets. -/
theorem IsPreconnected.subset_sheet_of_mem {C V : Set E} {W : I → Set E}
    (hC : IsPreconnected C) (hCV : C ⊆ V) (hW : ∀ i, IsOpen (W i))
    (hcompl : ∀ i, IsOpen (V \ W i)) {i : I} (hx : (C ∩ W i).Nonempty) :
    C ⊆ W i := by
  rcases hC.subset_or_subset (hW i) (hcompl i)
      (disjoint_sdiff_right.mono_left (subset_refl _))
      (fun x hx => by
        by_cases hxi : x ∈ W i
        · exact Or.inl hxi
        · exact Or.inr ⟨hCV hx, hxi⟩) with h | h
  · exact h
  · obtain ⟨x, hxC, hxW⟩ := hx
    exact False.elim ((h hxC).2 hxW)

/-- At an innermost boundary, only the sheet carrying its connected slice can meet the ball. -/
theorem exists_unique_sheet_meeting_ball {p : E → X} {U : Set X} {B : Set E}
    {W : I → Set E} (hWopen : ∀ i, IsOpen (W i))
    (hcompl : ∀ i, IsOpen (p ⁻¹' U \ W i))
    (hWconn : ∀ i, IsPreconnected (W i))
    (hWdis : Pairwise fun i j => Disjoint (W i) (W j))
    (hWcover : ∀ x, p x ∈ U → ∃ i, x ∈ W i)
    (hWimage : ∀ i, p '' W i = U)
    (hboundary : IsPreconnected (frontier B ∩ p ⁻¹' U))
    (hne : (frontier B ∩ p ⁻¹' U).Nonempty)
    (hinner : ∀ x ∈ B, p x ∈ p '' frontier B → x ∈ frontier B) :
    ∃ i, p ⁻¹' U ∩ B ⊆ W i := by
  classical
  obtain ⟨x₀, hxfront, hxU⟩ := hne
  obtain ⟨i, hxi⟩ := hWcover x₀ hxU
  have hslice : frontier B ∩ p ⁻¹' U ⊆ W i :=
    hboundary.subset_sheet_of_mem inter_subset_right hWopen hcompl
      ⟨x₀, ⟨hxfront, hxU⟩, hxi⟩
  have hmeet (j : I) (hj : (W j ∩ B).Nonempty) :
      (W j ∩ frontier B).Nonempty := by
    by_contra hnot
    have hdis : Disjoint (W j) (frontier B) :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)
    have hjB0 := (hWconn j).subset_of_disjoint_frontier hdis hj
    have hjB : W j ⊆ interior B := fun y hy =>
      (mem_interior_iff_notMem_frontier (hjB0 hy)).mpr
        (fun hyf => disjoint_left.mp hdis hy hyf)
    have hximage : p x₀ ∈ p '' W j := by rwa [hWimage j]
    obtain ⟨y, hyW, hpy⟩ := hximage
    have hyfront := hinner y (interior_subset (hjB hyW)) ⟨x₀, hxfront, hpy.symm⟩
    exact disjoint_left.mp hdis hyW hyfront
  refine ⟨i, ?_⟩
  rintro y ⟨hyU, hyB⟩
  obtain ⟨j, hyj⟩ := hWcover y hyU
  by_cases hji : j = i
  · simpa [hji] using hyj
  · obtain ⟨z, hzW, hzfront⟩ := hmeet j ⟨y, hyj, hyB⟩
    have hzU : p z ∈ U := by rw [← hWimage j]; exact ⟨z, hzW, rfl⟩
    exact False.elim (disjoint_left.mp (hWdis hji) hzW (hslice ⟨hzfront, hzU⟩))

end

section

open Set Topology

variable {N M : Type u} [TopologicalSpace N]

private theorem isOpen_compl_sheet {p : N → M} {U : Set M}
    {I : Type*} {W : I → Set N} (hW : ∀ i, IsOpen (W i))
    (hWU : ∀ i, W i ⊆ p ⁻¹' U)
    (hdis : Pairwise fun i j => Disjoint (W i) (W j))
    (hcover : ∀ x, p x ∈ U → ∃ i, x ∈ W i) (i : I) :
    IsOpen (p ⁻¹' U \ W i) := by
  have heq : p ⁻¹' U \ W i = ⋃ j : {j // j ≠ i}, W j.val := by
    ext x
    constructor
    · rintro ⟨hxU, hxi⟩
      obtain ⟨j, hxj⟩ := hcover x hxU
      have hji : j ≠ i := fun h => hxi (h ▸ hxj)
      exact mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩
    · intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact ⟨hWU j.val hxj, fun hxi => disjoint_left.mp (hdis j.property) hxj hxi⟩
  rw [heq]
  exact isOpen_iUnion fun j => hW j.val

variable [TopologicalSpace M]

/-- A covering over a simply connected open set has connected open sheets with exact charts. -/
theorem IsCoveringMap.exists_connected_sheet_charts
    {p : N → M} (hp : IsCoveringMap p) {U : Set M} (hU : IsOpen U)
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] (a : U) :
    ∃ (I : Type u) (e : I → OpenPartialHomeomorph N M),
      (∀ i, (e i).target = U) ∧ (∀ i, EqOn (e i) p (e i).source) ∧
      (∀ i, IsPreconnected (e i).source) ∧
      (Pairwise fun i j => Disjoint (e i).source (e j).source) ∧
      (∀ x, p x ∈ U → ∃ i, x ∈ (e i).source) ∧
      (∀ i, IsOpen (p ⁻¹' U \ (e i).source)) := by
  classical
  let q := U.restrictPreimage p
  have hq : IsCoveringMap q := hp.restrictPreimage U
  obtain ⟨s, hsa, hsp, hsi, hsc, _⟩ := hq.exists_locallyFinite_sections a
  let g : (q ⁻¹' {a}) → C(U, N) := fun i =>
    ⟨Subtype.val ∘ s i, continuous_subtypeVal.comp (s i).continuous⟩
  have hgp (i) (v : U) : p (g i v) = v :=
    congrArg Subtype.val (congrFun (hsp i) v)
  have hsopen (i) : IsOpenEmbedding (s i) :=
    hq.isLocalHomeomorph.isOpenEmbedding_of_comp
      (hsp i ▸ IsOpenEmbedding.id) (s i).continuous
  have hg (i) : IsOpenEmbedding (g i) :=
    (hU.preimage hp.continuous).isOpenEmbedding_subtypeVal.comp (hsopen i)
  choose e hes het hep using fun i =>
    OpenPartialHomeomorph.exists_source_eq_target_eq_of_homeomorph
      (hg i).isOpen_range hU (hg i).toHomeomorph.symm ((hg i).toHomeomorph a)
  have heq (i) : EqOn (e i) p (e i).source := by
    intro x hx
    have hx' : x ∈ range (g i) := hes i ▸ hx
    obtain ⟨v, hv⟩ := hx'
    have he := hep i ((hg i).toHomeomorph v)
    have he' : e i (g i v) = v := by simpa using he
    rw [← hv, he']
    exact (hgp i v).symm
  have hcover : ∀ x, p x ∈ U → ∃ i, x ∈ (e i).source := by
    intro x hx
    obtain ⟨i, v, hv⟩ := hsc ⟨x, hx⟩
    refine ⟨i, ?_⟩
    rw [hes i]
    exact ⟨v, congrArg Subtype.val hv⟩
  have hdis : Pairwise fun i j => Disjoint (e i).source (e j).source := by
    intro i j hij
    rw [hes i, hes j]
    apply disjoint_left.mpr
    rintro x ⟨v, hv⟩ ⟨w, hw⟩
    apply hij
    apply hsi
    apply lifts_eq_of_range_inter hq Function.injective_id (hsp i) (hsp j)
    exact ⟨s i v, ⟨v, rfl⟩, w, Subtype.ext (hv.trans hw.symm).symm⟩
  refine ⟨q ⁻¹' {a}, e, het, heq, ?_, hdis, hcover, ?_⟩
  · intro i
    rw [hes i]
    exact isPreconnected_range (g i).continuous
  · exact isOpen_compl_sheet (fun i => (e i).open_source)
      (fun i x hx => by
        change p x ∈ U
        rw [← heq i hx]
        simpa only [het i] using (e i).map_source hx) hdis hcover

end

section

open Set Topology

namespace Topology

variable {A N M : Type*} [TopologicalSpace A] [TopologicalSpace N] [TopologicalSpace M]

/-- Connected slices of the downstairs sphere lift to connected slices of its boundary lift. -/
theorem IsEmbedding.isPreconnected_lifted_slice
    {f : A → M} (hf : IsEmbedding f) {s : A → N} (hs : Continuous s)
    {p : N → M} (hps : p ∘ s = f) {U : Set M}
    (hU : IsPreconnected (range f ∩ U)) :
    IsPreconnected (range s ∩ p ⁻¹' U) := by
  have hpre : IsPreconnected (f ⁻¹' U) := by
    have heq : f '' (f ⁻¹' U) = range f ∩ U := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨mem_range_self a, ha⟩
      · rintro ⟨⟨a, rfl⟩, ha⟩
        exact ⟨a, ha, rfl⟩
    apply hf.isInducing.isPreconnected_image.mp
    exact heq.symm ▸ hU
  have heq : s '' (f ⁻¹' U) = range s ∩ p ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨mem_range_self a, ?_⟩
      have heq : p (s a) = f a := congrFun hps a
      change p (s a) ∈ U
      rw [heq]
      exact ha
    · rintro ⟨⟨a, rfl⟩, ha⟩
      refine ⟨a, ?_, rfl⟩
      have heq : p (s a) = f a := congrFun hps a
      change f a ∈ U
      rw [← heq]
      exact ha
  rw [← heq]
  exact hpre.image s hs.continuousOn

end Topology

end

section

open Set Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- A chart is compatible with a ball when every ball point over its target belongs to its sheet. -/
theorem OpenPartialHomeomorph.isImage_of_preimage_inter_subset
    {p : E → X} (e : OpenPartialHomeomorph E X) (B : Set E)
    (he : EqOn e p e.source) (hB : p ⁻¹' e.target ∩ B ⊆ e.source) :
    e.IsImage B (p '' B) := by
  intro x hx
  constructor
  · rintro ⟨b, hb, hbp⟩
    have hbtarget : p b ∈ e.target := by rw [hbp]; exact e.map_source hx
    have hbsource : b ∈ e.source := hB ⟨hbtarget, hb⟩
    have hbx : b = x := e.injOn hbsource hx ((he hbsource).trans hbp)
    exact hbx ▸ hb
  · intro hxB
    exact ⟨x, hxB, (he hx).symm⟩

/-- A chart lying inside a ball is automatically compatible with its image. -/
theorem OpenPartialHomeomorph.isImage_of_source_subset
    {p : E → X} (e : OpenPartialHomeomorph E X) (B : Set E)
    (he : EqOn e p e.source) (hB : e.source ⊆ B) : e.IsImage B (p '' B) := by
  intro x hx
  exact ⟨fun _ => hB hx, fun _ => ⟨x, hB hx, (he hx).symm⟩⟩

/-- Interior points have a compatible sheet without any boundary or finite-fibre hypothesis. -/
theorem IsLocalHomeomorph.exists_compatible_chart_of_mem_interior
    {p : E → X} (hp : IsLocalHomeomorph p) {B : Set E} {x : E}
    (hx : x ∈ interior B) : ∃ e : OpenPartialHomeomorph E X,
      x ∈ e.source ∧ e.IsImage B (p '' B) ∧ EqOn e p e.source := by
  obtain ⟨e, hxe, he⟩ := hp x
  let d := e.restrOpen (interior B) isOpen_interior
  have hdx : x ∈ d.source := by simpa [d] using And.intro hxe hx
  have hdB : d.source ⊆ B := by
    intro y hy
    have hy' : y ∈ e.source ∩ interior B := by simpa [d] using hy
    exact interior_subset hy'.2
  have hdp : EqOn d p d.source := by
    intro y hy
    simp [d, he]
  exact ⟨d, hdx, d.isImage_of_source_subset B hdp hdB, hdp⟩

end

section

open Set Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- Restricting compatible ambient charts gives a local homeomorphism of subspaces. -/
theorem isLocalHomeomorph_subtype_of_compatible_charts {p : E → X}
    {s : Set E} {t : Set X} [Nonempty s] [Nonempty t] (hp : MapsTo p s t)
    (h : ∀ x : s, ∃ e : OpenPartialHomeomorph E X,
      x.val ∈ e.source ∧ e.IsImage s t ∧ EqOn e p e.source) :
    IsLocalHomeomorph (fun x : s => (⟨p x, hp x.property⟩ : t)) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x => ?_
  obtain ⟨e, hx, him, he⟩ := h x
  let d := e.subtypeMap him
  have hx' : x ∈ d.source := by simpa [d] using hx
  refine ⟨d.source, d.open_source.mem_nhds hx', ?_⟩
  have hfun : d.source.domRestrict (d : s → t) =
      d.source.domRestrict (fun y : s => (⟨p y, hp y.property⟩ : t)) := by
    funext y
    apply Subtype.ext
    have hy : y.val.val ∈ e.source := by simpa [d] using y.property
    exact (e.coe_subtypeMap_apply him hy).trans (he hy)
  rw [← hfun]
  exact d.isOpenEmbedding_restrict

end

section

open Set Topology

variable {N M : Type u} [TopologicalSpace N] [TopologicalSpace M]

/-- Innermost sphere lifts give compatible covering charts at every boundary point. -/
theorem IsCoveringMap.exists_compatible_chart_of_mem_frontier
    {p : N → M} (hp : IsCoveringMap p) {B : Set N} (hB : IsClosed B)
    {f : C((TopCat.sphere 2 : TopCat.{u}), M)}
    (hflat : TauCeti.IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f)
    {s : C((TopCat.sphere 2 : TopCat.{u}), N)} (hps : p ∘ s = f)
    (hfront : frontier B = range s)
    (hinner : ∀ x ∈ B, p x ∈ p '' frontier B → x ∈ frontier B)
    {x : N} (hx : x ∈ frontier B) :
    ∃ e : OpenPartialHomeomorph N M,
      x ∈ e.source ∧ e.IsImage B (p '' B) ∧ EqOn e p e.source := by
  obtain ⟨a, ha⟩ := hfront ▸ hx
  obtain ⟨φ, hfa, _, hsc, hlpc, hslice⟩ :=
    hflat.exists_simplyConnected_source_connected_slice a
  let U := φ.source
  have : SimplyConnectedSpace U := hsc
  have : LocallyPathConnectedSpace U := hlpc
  have hpx : p x ∈ U := by
    have heq : p x = f a := (congrArg p ha.symm).trans (congrFun hps a)
    exact heq.symm ▸ hfa
  obtain ⟨I, e, het, hep, heconn, hedis, hecover, hecompl⟩ :=
    hp.exists_connected_sheet_charts φ.open_source (⟨p x, hpx⟩ : U)
  have hboundary : IsPreconnected (frontier B ∩ p ⁻¹' U) := by
    rw [hfront]
    exact hflat.isEmbedding.isPreconnected_lifted_slice s.continuous hps
      (by simpa only [inter_comm] using hslice)
  have himage (i : I) : p '' (e i).source = U := by
    calc
      p '' (e i).source = (e i) '' (e i).source :=
        image_congr (fun y hy => (hep i hy).symm)
      _ = (e i).target := (e i).image_source_eq_target
      _ = U := het i
  obtain ⟨i, hsub⟩ := exists_unique_sheet_meeting_ball
    (fun i => (e i).open_source) hecompl heconn hedis hecover himage
    hboundary ⟨x, hx, hpx⟩ hinner
  have hxB : x ∈ B := hB.closure_subset (frontier_subset_closure hx)
  have hsub' : p ⁻¹' (e i).target ∩ B ⊆ (e i).source := by simpa only [het i] using hsub
  exact ⟨e i, hsub ⟨hpx, hxB⟩,
    (e i).isImage_of_preimage_inter_subset B (hep i) hsub', hep i⟩

end
