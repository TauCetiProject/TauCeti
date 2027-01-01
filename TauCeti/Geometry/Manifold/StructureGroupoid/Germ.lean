/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.StructureGroupoid
public import Mathlib.Topology.Germ
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Compactness.Lindelof

/-!
# The space of germs of a pseudogroup

For a pseudogroup `G : StructureGroupoid X`, `G.Germ` is the space of germs of its members
at points of their sources. The germs of a single member form an open copy of its source,
and both source and target are local homeomorphisms. This is the étale topology used for
the arrows of the germ groupoid, including when these arrows are not Hausdorff.

On a second-countable base the space of germs is second countable precisely when a countable
family of members represents every germ. In particular, it suffices to find such a family
for the holonomy pseudogroup on a transversal. The family must work simultaneously at all
base points. A Lindelöf germ space already guarantees such a family. If `G` is closed
under restriction, local agreement with this family characterizes membership in `G`.

## References

* The germ sections and their open-embedding proof adapt
  `TauCeti.Topology.Sheaves.EtaleSpace` from presheaf stalks to function germs of
  pseudogroup members.
* M. Crainic and I. Moerdijk, *Foliation groupoids and their cyclic homology*, pp. 4, 10
  of arXiv:math/0003119v2.
-/

public section

open Filter Set TopologicalSpace Topology

namespace StructureGroupoid

variable {X : Type*} [TopologicalSpace X] (G : StructureGroupoid X)

/-- A germ of a member of `G` at a point of its source. The representative is not part
of the data. -/
@[ext]
structure Germ where
  /-- The point where the germ is taken. -/
  source : X
  /-- The underlying function germ at the source. -/
  germ : Filter.Germ (𝓝 source) X
  /-- Some member of the pseudogroup represents this germ at a point of its source. -/
  exists_rep : ∃ e ∈ G, source ∈ e.source ∧ germ = ⇑e

variable {e f : OpenPartialHomeomorph X X}

/-- The section of the source projection given by a member of the pseudogroup. -/
def germSection (he : e ∈ G) (x : e.source) : G.Germ :=
  ⟨x, ⇑e, e, he, x.property, rfl⟩

variable {G}

/-- The target of a germ is its value at the source. -/
def Germ.target (g : G.Germ) : X := g.germ.value

/-- Evaluation of the underlying function germ recovers the target. -/
theorem Germ.target_def (g : G.Germ) : g.target = g.germ.value := (rfl)

@[simp]
theorem source_germSection (he : e ∈ G) (x : e.source) :
    (G.germSection he x).source = x := (rfl)

@[simp]
theorem germ_germSection (he : e ∈ G) (x : e.source) :
    (G.germSection he x).germ = ⇑e := (rfl)

/-- A germ section pairs the base point with the function germ of its representative. -/
theorem germSection_apply (he : e ∈ G) (x : e.source) :
    G.germSection he x = ⟨x, ⇑e, e, he, x.property, rfl⟩ := (rfl)

@[simp]
theorem target_germSection (he : e ∈ G) (x : e.source) :
    (G.germSection he x).target = e x := by
  simp only [Germ.target_def, germSection_apply, Filter.Germ.value_ofFun]

/-- The germs of a member over its source form the range of its section. -/
@[simp high]
theorem mem_range_germSection_iff (he : e ∈ G) {g : G.Germ} :
    g ∈ range (G.germSection he) ↔ g.source ∈ e.source ∧ g.germ = ⇑e := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [germSection_apply]
    exact ⟨x.property, rfl⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨g.source, hx⟩, Germ.ext rfl (heq_of_eq h.symm)⟩

/-- Two members represent the same germ at a common source point exactly when they agree
on a neighbourhood of that point. -/
@[simp]
theorem germSection_eq_iff (he : e ∈ G) (hf : f ∈ G) {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ f.source) :
    G.germSection he ⟨x, hx⟩ = G.germSection hf ⟨x, hx'⟩ ↔ ⇑e =ᶠ[𝓝 x] f := by
  simp only [germSection_apply, Germ.mk.injEq, heq_eq_eq, true_and, Filter.Germ.coe_eq]

/-- Every pseudogroup germ lies in the image of a germ section. -/
theorem Germ.exists_germSection_eq (g : G.Germ) :
    ∃ e, ∃ he : e ∈ G, ∃ x, G.germSection he x = g := by
  obtain ⟨e, he, h⟩ := g.exists_rep
  exact ⟨e, he, (mem_range_germSection_iff he).2 h⟩

/-- The étale topology is the final topology of the germ sections. -/
instance Germ.instTopologicalSpace : TopologicalSpace G.Germ :=
  ⨆ e, ⨆ he : e ∈ G, coinduced (G.germSection he) inferInstance

/-- Openness in the space of germs can be tested on all germ sections. -/
theorem Germ.isOpen_iff {U : Set G.Germ} :
    IsOpen U ↔ ∀ e, ∀ he : e ∈ G, IsOpen (G.germSection he ⁻¹' U) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- A map out of the germ space is continuous exactly when its composite with each germ
section is continuous. -/
theorem Germ.continuous_iff {Y : Type*} [TopologicalSpace Y] {p : G.Germ → Y} :
    Continuous p ↔ ∀ e, ∀ he : e ∈ G, Continuous (p ∘ G.germSection he) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

/-- Each germ section is continuous for the étale topology. -/
@[fun_prop]
theorem continuous_germSection (he : e ∈ G) : Continuous (G.germSection he) :=
  continuous_def.2 fun _ hU ↦ Germ.isOpen_iff.1 hU e he

/-- Germs of a fixed member form an open set. -/
theorem isOpen_range_germSection (he : e ∈ G) : IsOpen (range (G.germSection he)) := by
  refine Germ.isOpen_iff.2 fun f hf ↦ ?_
  have h : G.germSection hf ⁻¹' range (G.germSection he) =
      Subtype.val ⁻¹' (e.source ∩ {x | ⇑f =ᶠ[𝓝 x] e}) := by
    ext x
    simp only [mem_preimage, mem_range_germSection_iff, germSection_apply,
      Filter.Germ.coe_eq, mem_inter_iff, mem_ofPred_eq]
  rw [h]
  exact (e.open_source.inter isOpen_setOfPred_eventually_nhds).preimage continuous_subtypeVal

/-- The source map is continuous. -/
@[fun_prop]
theorem Germ.continuous_source : Continuous (Germ.source : G.Germ → X) := by
  refine Germ.continuous_iff.2 fun e he ↦ ?_
  simpa only [Function.comp_def, source_germSection] using
    (continuous_subtypeVal : Continuous (Subtype.val : e.source → X))

/-- A member identifies its source with an open subspace of the space of germs. -/
theorem isOpenEmbedding_germSection (he : e ∈ G) : IsOpenEmbedding (G.germSection he) := by
  have h : IsEmbedding (Germ.source ∘ G.germSection he) := by
    simpa only [Function.comp_def, source_germSection] using
      (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : e.source → X))
  exact ⟨.of_comp (continuous_germSection he) Germ.continuous_source h,
    isOpen_range_germSection he⟩

/-- A map out of the germ space is a local homeomorphism exactly when it is one
on each germ section. -/
theorem Germ.isLocalHomeomorph_iff {Y : Type*} [TopologicalSpace Y] {p : G.Germ → Y} :
    IsLocalHomeomorph p ↔ ∀ e, ∀ he : e ∈ G, IsLocalHomeomorph (p ∘ G.germSection he) := by
  refine ⟨fun hp _ he ↦ hp.comp (isOpenEmbedding_germSection he).isLocalHomeomorph, ?_⟩
  intro h g
  obtain ⟨e, he, x, rfl⟩ := g.exists_germSection_eq
  exact ((h e he).isLocalHomeomorphOn.of_comp_right
    (isOpenEmbedding_germSection he).isLocalHomeomorph.isLocalHomeomorphOn)
    _ ⟨x, mem_univ _, rfl⟩

/-- The source projection of the space of germs is a local homeomorphism. -/
theorem Germ.isLocalHomeomorph_source : IsLocalHomeomorph (Germ.source : G.Germ → X) := by
  refine Germ.isLocalHomeomorph_iff.2 fun e he ↦ ?_
  simpa only [Function.comp_def, source_germSection] using
    e.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph

/-- The target projection of the space of germs is a local homeomorphism. -/
theorem Germ.isLocalHomeomorph_target : IsLocalHomeomorph (Germ.target : G.Germ → X) := by
  refine Germ.isLocalHomeomorph_iff.2 fun e he ↦ ?_
  simpa only [Function.comp_def, target_germSection, domRestrict_def] using
    e.isOpenEmbedding_restrict.isLocalHomeomorph

/-- The target map is continuous. -/
@[fun_prop]
theorem Germ.continuous_target : Continuous (Germ.target : G.Germ → X) :=
  isLocalHomeomorph_target.continuous

variable (G) in
/-- If the germ space is Lindelöf, countably many members represent all germs at once. -/
theorem exists_countable_germ_representatives [LindelofSpace G.Germ] :
    ∃ S : Set (OpenPartialHomeomorph X X), S ⊆ G ∧ S.Countable ∧
      ∀ e ∈ G, ∀ x ∈ e.source, ∃ f ∈ S, x ∈ f.source ∧ ⇑e =ᶠ[𝓝 x] f := by
  obtain ⟨T, hT, hcov⟩ := isLindelof_univ.elim_countable_subcover
    (fun e : G ↦ range (G.germSection e.property)) (fun e ↦ isOpen_range_germSection _) (by
      intro g _
      obtain ⟨e, he, x, rfl⟩ := g.exists_germSection_eq
      exact mem_iUnion.2 ⟨⟨e, he⟩, mem_range_self _⟩)
  refine ⟨Subtype.val '' T, Subtype.coe_image_subset _ _, hT.image _, fun e he x hx ↦ ?_⟩
  obtain ⟨f, hf, hg⟩ := mem_iUnion₂.1 (hcov (mem_univ (G.germSection he ⟨x, hx⟩)))
  rw [mem_range_germSection_iff, germSection_apply] at hg
  exact ⟨f, mem_image_of_mem _ hf, hg.1, Filter.Germ.coe_eq.1 hg.2⟩

/-- **Second countability of the germ space.** It is equivalent to second countability of
the base together with the existence of countably many members representing all germs. -/
theorem Germ.secondCountableTopology_iff :
    SecondCountableTopology G.Germ ↔ SecondCountableTopology X ∧
      ∃ S : Set (OpenPartialHomeomorph X X), S ⊆ G ∧ S.Countable ∧
        ∀ e ∈ G, ∀ x ∈ e.source, ∃ f ∈ S, x ∈ f.source ∧ ⇑e =ᶠ[𝓝 x] f := by
  constructor
  · intro h
    have hq : IsOpenQuotientMap (Germ.source : G.Germ → X) :=
      ⟨fun x ↦ ⟨G.germSection G.id_mem ⟨x, mem_univ _⟩, source_germSection _ _⟩,
        continuous_source, isLocalHomeomorph_source.isOpenMap⟩
    exact ⟨hq.secondCountableTopology, G.exists_countable_germ_representatives⟩
  · rintro ⟨hX, S, hS, hc, hrep⟩
    have := hc.to_subtype
    let U (e : S) := range (G.germSection (hS e.property))
    have (e : S) : SecondCountableTopology (U e) :=
      (isOpenEmbedding_germSection (hS e.property)).isEmbedding.toHomeomorph.symm.isEmbedding
        |>.secondCountableTopology
    refine secondCountableTopology_of_countable_cover (U := U)
      (fun e ↦ isOpen_range_germSection _) (iUnion_eq_univ_iff.2 fun g ↦ ?_)
    obtain ⟨e, he, hx, hg⟩ := g.exists_rep
    obtain ⟨f, hf, hxf, hef⟩ := hrep e he _ hx
    exact ⟨⟨f, hf⟩, (mem_range_germSection_iff (hS hf)).2
      ⟨hxf, hg.trans (Filter.Germ.coe_eq.2 hef)⟩⟩

/-- In a restriction-closed pseudogroup, membership can be tested germ by germ. -/
theorem mem_iff_forall_exists_eventuallyEq [ClosedUnderRestriction G] :
    e ∈ G ↔ ∀ x ∈ e.source, ∃ f ∈ G, x ∈ f.source ∧ ⇑e =ᶠ[𝓝 x] f := by
  refine ⟨fun he _ hx ↦ ⟨e, he, hx, .rfl⟩, fun h ↦ G.locality fun x hx ↦ ?_⟩
  obtain ⟨f, hf, hxf, hef⟩ := h x hx
  obtain ⟨U, hU, ho, hxU⟩ := eventually_nhds_iff.1 (hef.symm.and (f.open_source.eventually_mem hxf))
  exact ⟨U, ho, hxU, restr_mem_of_eqOn hf ho (fun y hy ↦ (hU y hy).1)
    (fun y hy ↦ (hU y hy.2).2)⟩

variable (G) in
/-- A restriction-closed pseudogroup with Lindelöf germ space is locally generated
by a countable family of its members. -/
theorem exists_countable_mem_iff [ClosedUnderRestriction G] [LindelofSpace G.Germ] :
    ∃ S : Set (OpenPartialHomeomorph X X), S ⊆ G ∧ S.Countable ∧
      ∀ e, e ∈ G ↔ ∀ x ∈ e.source, ∃ f ∈ S, x ∈ f.source ∧ ⇑e =ᶠ[𝓝 x] f := by
  obtain ⟨S, hS, hc, hrep⟩ := G.exists_countable_germ_representatives
  refine ⟨S, hS, hc, fun e ↦ ⟨hrep e, fun h ↦ mem_iff_forall_exists_eventuallyEq.2 ?_⟩⟩
  intro x hx
  obtain ⟨f, hf, hxf, hef⟩ := h x hx
  exact ⟨f, hS hf, hxf, hef⟩

end StructureGroupoid
