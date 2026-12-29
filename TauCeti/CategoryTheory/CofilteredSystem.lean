/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CofilteredSystem

/-!
# Projections from the sections of a cofiltered system

Let `F : J ⥤ Type v` be a cofiltered system and `L = F.sections` its set of sections, the inverse
limit. Mathlib's `CategoryTheory.Functor.eventualRange` at `j` is the intersection of the images
of all the maps `F.map f` into `F.obj j`. This file compares these images with the images of the
projections `L → F.obj j` when the stages, or `L`, are finite. No transition map is assumed
surjective, and the stages and `L` may be empty.

* If every stage is finite, the eventual range at `j` is the image of `L` in `F.obj j`, and it is
  the image of a single map `F.map f`. An element in the image of every map into `F.obj j` thus
  lifts to a section.
* Finitely many different elements of `L` have different images in `F.obj i` at every stage `i`
  beyond some stage. In particular, if `L` is finite, then the projection from `L` to `F.obj i` is
  eventually injective. Finiteness of the stages is not needed here.
* If every stage is finite and the projection to `F.obj k₀` is injective, a map
  `g : F.obj i → L` that lifts `F.map b : F.obj i ⟶ F.obj k₀` through that projection is
  compatible with the system: for every stage `j`, the composite of `g` with the projection to
  `F.obj j` is a transition map once restricted to a stage below `i`.

Together these say that a cofiltered system of finite sets with finite limit `L` is isomorphic, as
a pro-set, to the constant system `L`; the pro-object form is
`TauCeti.Pro.isIso_lift_mapCone_of_finite`.

## Main results

* `CategoryTheory.Functor.eventualRange_eq_range_eval_section`: for finite stages, the eventual
  range is the image of the sections.
* `CategoryTheory.Functor.exists_range_map_eq_range_eval_section`: for finite stages, the image of
  the sections at `j` is the image of a single map into `F.obj j`.
* `CategoryTheory.Functor.eventually_injective_eval_section_of_injective`: finitely many different
  sections eventually have different values.
* `CategoryTheory.Functor.eventually_injective_eval_section`: if there are finitely many
  sections, the projections from the sections are eventually injective.
* `CategoryTheory.Functor.exists_eval_section_apply_map_eq_map`: a lift through an injective
  projection is compatible with the transition maps.
* `CategoryTheory.Functor.IsMittagLeffler.of_iso`: the Mittag-Leffler condition is invariant under
  isomorphism of functors.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), no. 2,
  203–409, Lemma III.1.8.
-/

public section

universe u v w

open Set Function

namespace CategoryTheory.Functor

variable {J : Type u} [Category.{w} J] (F : J ⥤ Type v)

/-- The Mittag-Leffler condition is invariant under isomorphism of functors. -/
theorem IsMittagLeffler.of_iso {F G : J ⥤ Type v} (e : F ≅ G) (h : F.IsMittagLeffler) :
    G.IsMittagLeffler := by
  intro j
  obtain ⟨i, f, hf⟩ := h j
  refine ⟨i, f, fun k g ↦ ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := hf g ⟨e.inv.app i y, rfl⟩
  refine ⟨e.hom.app k z, ?_⟩
  rw [← NatTrans.naturality_apply, hz, NatTrans.naturality_apply]
  simp

section FiniteStages

variable [IsCofilteredOrEmpty J] [∀ j, Finite (F.obj j)]

/-- In a cofiltered system of finite sets, the eventual range at `j` is the set of values at `j` of
the sections: an element lying in the image of every map into `F.obj j` is the value of a section.
-/
theorem eventualRange_eq_range_eval_section (j : J) :
    F.eventualRange j = range fun s : F.sections ↦ s.val j := by
  refine subset_antisymm (fun x hx ↦ ?_) ?_
  · have hML : F.IsMittagLeffler :=
      F.isMittagLeffler_of_exists_finite_range fun j ↦ ⟨j, 𝟙 j, toFinite _⟩
    -- Every eventual range is nonempty: below `j` and any other index there is an index whose
    -- eventual range maps onto that of `j`, which contains `x`.
    have (j' : J) : Nonempty (F.toEventualRanges.obj j') := by
      obtain ⟨k, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs j j'
      obtain ⟨y, hy, -⟩ := hML.subset_image_eventualRange F f hx
      exact ⟨⟨F.map g y, F.eventualRange_mapsTo g hy⟩⟩
    obtain ⟨s, hs⟩ := F.toEventualRanges.eval_section_surjective_of_surjective
      (F.surjective_toEventualRanges hML) j ⟨x, hx⟩
    exact ⟨F.toEventualRangesSectionsEquiv s, congrArg Subtype.val hs⟩
  · rintro _ ⟨s, rfl⟩
    exact F.mem_eventualRange_iff.2 fun i f ↦ ⟨s.val i, s.prop f⟩

/-- In a cofiltered system of finite sets, the image at `j` of the sections is the image of a single
map `F.map f` into `F.obj j`. -/
theorem exists_range_map_eq_range_eval_section (j : J) :
    ∃ (i : J) (f : i ⟶ j), range (F.map f) = range fun s : F.sections ↦ s.val j := by
  obtain ⟨i, f, hf⟩ := F.isMittagLeffler_iff_eventualRange.1
    (F.isMittagLeffler_of_exists_finite_range fun j ↦ ⟨j, 𝟙 j, toFinite _⟩) j
  exact ⟨i, f, hf.symm.trans (F.eventualRange_eq_range_eval_section j)⟩

end FiniteStages

/-- Finitely many different sections of a cofiltered system have different values at every stage `i`
with a map to some stage `j`. Neither the stages nor the set of all sections need be finite. -/
theorem eventually_injective_eval_section_of_injective [IsCofiltered J] {ι : Type*} [Finite ι]
    {e : ι → F.sections} (he : Injective e) :
    ∃ j, ∀ i, (i ⟶ j) → Injective fun a ↦ (e a).val i := by
  classical
  have := Fintype.ofFinite ι
  -- Two distinct sections differ at some index `d a b`; take a stage below all of these.
  have (a b : ι) : ∃ j, a ≠ b → (e a).val j ≠ (e b).val j := by
    by_cases h : a = b
    · exact ⟨IsCofiltered.nonempty.some, fun h' ↦ (h' h).elim⟩
    · obtain ⟨j, hj⟩ := not_forall.1 (mt sections_ext_iff.2 (he.ne h))
      exact ⟨j, fun _ ↦ hj⟩
  choose d hd using this
  obtain ⟨j, hj⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image fun p : ι × ι ↦ d p.1 p.2)
  refine ⟨j, fun i f a b hab ↦ by_contra fun hne ↦ hd a b hne ?_⟩
  obtain ⟨g⟩ := hj (X := d a b) (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩)
  rw [← (e a).prop (f ≫ g), ← (e b).prop (f ≫ g)]
  exact congrArg _ hab

/-- **Eventual injectivity.** If a cofiltered system has finitely many sections, then for some stage
`j` the projection from the sections to `F.obj i` is injective for every `i` with a map to `j`.
The stages need not be finite. -/
theorem eventually_injective_eval_section [IsCofiltered J] [Finite F.sections] :
    ∃ j, ∀ i, (i ⟶ j) → Injective fun s : F.sections ↦ s.val i :=
  F.eventually_injective_eval_section_of_injective injective_id

section Lift

variable {F}

/-- Let `F` be a cofiltered system of finite sets whose projection from the sections to `F.obj k₀`
is injective, and let `g` lift `F.map b : F.obj i ⟶ F.obj k₀` through it. Then for every stage `j`
the value at `j` of `g` is a transition map after restriction to a stage below `i`: there are
`a : k ⟶ i` and `c : k ⟶ j` with `(g (F.map a y)).val j = F.map c y` for every `y`. -/
theorem exists_eval_section_apply_map_eq_map [IsCofilteredOrEmpty J] [∀ j, Finite (F.obj j)]
    {i k₀ : J} {b : i ⟶ k₀} (hinj : Injective fun s : F.sections ↦ s.val k₀)
    {g : F.obj i → F.sections} (hg : ∀ y, (g y).val k₀ = F.map b y) (j : J) :
    ∃ (k : J) (a : k ⟶ i) (c : k ⟶ j), ∀ y : F.obj k, (g (F.map a y)).val j = F.map c y := by
  -- Go below `j` and `k₀` to a stage `k'`, and to a stage `i'` whose image in `F.obj k'` consists
  -- of values of sections.
  obtain ⟨k', p, q, -⟩ := IsCofilteredOrEmpty.cone_objs j k₀
  obtain ⟨i', c', hc'⟩ := F.exists_range_map_eq_range_eval_section k'
  -- A stage `k` below `i` and `i'` on which the two maps to `k₀` agree.
  obtain ⟨l, u, v, -⟩ := IsCofilteredOrEmpty.cone_objs i i'
  obtain ⟨k, e, he⟩ := IsCofilteredOrEmpty.cone_maps (u ≫ b) (v ≫ c' ≫ q)
  refine ⟨k, e ≫ u, e ≫ v ≫ c' ≫ p, fun y ↦ ?_⟩
  obtain ⟨s, hs : s.val k' = _⟩ :
      F.map c' (F.map (e ≫ v) y) ∈ range fun s : F.sections ↦ s.val k' :=
    hc' ▸ mem_range_self _
  -- The section `s` through the image of `y` in `F.obj k'` is `g` of the image of `y` in
  -- `F.obj i`, as both have the same value at `k₀`.
  have hgs : g (F.map (e ≫ u) y) = s := hinj <| by
    have he' : (e ≫ u) ≫ b = ((e ≫ v) ≫ c') ≫ q := by simpa only [Category.assoc] using he
    dsimp only
    rw [hg, ← s.prop q, hs, ← map_comp_apply, he', map_comp_apply, map_comp_apply]
  rw [hgs, ← s.prop p, hs, ← map_comp_apply, ← map_comp_apply]
  simp only [Category.assoc]

end Lift

end CategoryTheory.Functor
