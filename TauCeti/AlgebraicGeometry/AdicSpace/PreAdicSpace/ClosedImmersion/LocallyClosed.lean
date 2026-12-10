/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.Local
public import Mathlib.Topology.LocallyClosed

/-!
# Locally closed immersions of pre-adic spaces

A morphism `f : X ⟶ Y` of pre-adic spaces is a *locally closed immersion* when it is a closed
immersion (`TauCeti.PreAdicSpace.IsClosedImmersion`) into an open subspace of `Y`: the image of `f`
lies in an open `O` of `Y`, and the corestriction `X ⟶ Y|_O` is a closed immersion. Equivalently,
`f` factors as a closed immersion followed by an open immersion (Huber 1996, (1.4.1)).

The diagonal of a morphism of adic spaces locally of weakly finite type is a locally closed
immersion but in general not a closed immersion; separated morphisms are those for which it is
closed. The criterion `isLocallyClosedImmersion_of_forall_exists_restrictPreimage` produces the
open `O` as the union of opens of `Y` over which `f` restricts to a closed immersion, which is how
locally closed immersions arise from chart-wise descriptions.

## Main definitions

* `TauCeti.PreAdicSpace.IsLocallyClosedImmersion`: closed immersions into an open subspace.

## Main results

* `TauCeti.PreAdicSpace.isLocallyClosedImmersion_iff_exists_comp`: locally closed immersions are
  the composites of a closed immersion followed by an open immersion.
* `TauCeti.PreAdicSpace.IsLocallyClosedImmersion.respectsIso`: being a locally closed immersion is
  invariant under isomorphisms.
* `TauCeti.PreAdicSpace.IsClosedImmersion.isLocallyClosedImmersion`: closed immersions are locally
  closed immersions.
* `TauCeti.PreAdicSpace.IsLocallyClosedImmersion.isEmbedding`,
  `TauCeti.PreAdicSpace.IsLocallyClosedImmersion.isLocallyClosed_range`: a locally closed immersion
  is a topological embedding with locally closed image.
* `TauCeti.PreAdicSpace.isLocallyClosedImmersion_of_forall_exists_restrictPreimage`: a morphism is
  a locally closed immersion if each point of its source has an open neighbourhood of its image
  over which the morphism restricts to a closed immersion.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), (1.4.1).
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti.PreAdicSpace

universe u

variable {X Y : PreAdicSpace.{u}}

/-- A morphism `f : X ⟶ Y` of pre-adic spaces is a **locally closed immersion** when it is a closed
immersion into an open subspace of `Y`: its image lies in an open `O` of `Y`, and the corestriction
`X ⟶ Y|_O` of `f` is a closed immersion. -/
def IsLocallyClosedImmersion (f : X ⟶ Y) : Prop :=
  ∃ (O : Opens Y) (h : Set.range f.base ⊆ (O : Set Y)), IsClosedImmersion (f.liftToRestrict h)

/-- Unfolding lemma for `TauCeti.PreAdicSpace.IsLocallyClosedImmersion`. -/
theorem isLocallyClosedImmersion_iff (f : X ⟶ Y) : IsLocallyClosedImmersion f ↔
    ∃ (O : Opens Y) (h : Set.range f.base ⊆ (O : Set Y)), IsClosedImmersion (f.liftToRestrict h) :=
  Iff.rfl

/-- **Locally closed immersions are the composites of a closed immersion followed by an open
immersion.** -/
theorem isLocallyClosedImmersion_iff_exists_comp (f : X ⟶ Y) : IsLocallyClosedImmersion f ↔
    ∃ (U : PreAdicSpace.{u}) (i : X ⟶ U) (j : U ⟶ Y),
      IsClosedImmersion i ∧ IsOpenImmersion j ∧ i ≫ j = f := by
  refine ⟨fun ⟨O, h, hf⟩ ↦ ⟨_, _, _, hf, inferInstance, f.liftToRestrict_ofRestrict h⟩, ?_⟩
  rintro ⟨U, i, j, hi, hj, rfl⟩
  let O : Opens Y := ⟨Set.range j.base, j.isOpenEmbedding.isOpen_range⟩
  have h : Set.range (i ≫ j).base ⊆ (O : Set Y) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨i.base x, (comp_base_apply i j x).symm⟩
  refine ⟨O, h, ?_⟩
  -- the corestriction is `i` followed by the identification of `U` with `Y|_O`
  rw [← (i ≫ j).liftToRestrict_uniq h (i ≫ (IsOpenImmersion.isoRestrictOfRangeEq j rfl).hom)
    (by rw [Category.assoc, IsOpenImmersion.isoRestrictOfRangeEq_hom_ofRestrict])]
  exact (MorphismProperty.cancel_right_of_respectsIso _ i _).mpr hi

/-- Being a locally closed immersion is invariant under isomorphisms of the source and of the
target. -/
instance IsLocallyClosedImmersion.respectsIso :
    MorphismProperty.RespectsIso (@IsLocallyClosedImmersion.{u}) := by
  refine MorphismProperty.RespectsIso.mk _ (fun e f hf ↦ ?_) (fun e f hf ↦ ?_) <;>
    obtain ⟨U, i, j, hi, hj, rfl⟩ := (isLocallyClosedImmersion_iff_exists_comp _).mp hf
  · exact (isLocallyClosedImmersion_iff_exists_comp _).mpr ⟨U, e.hom ≫ i, j,
      (MorphismProperty.cancel_left_of_respectsIso _ e.hom i).mpr hi, hj, Category.assoc _ _ _⟩
  · exact (isLocallyClosedImmersion_iff_exists_comp _).mpr
      ⟨U, i, j ≫ e.hom, hi, inferInstance, (Category.assoc _ _ _).symm⟩

/-- **Closed immersions are locally closed immersions.** -/
theorem IsClosedImmersion.isLocallyClosedImmersion {f : X ⟶ Y} (hf : IsClosedImmersion f) :
    IsLocallyClosedImmersion f :=
  (isLocallyClosedImmersion_iff_exists_comp f).mpr
    ⟨Y, f, 𝟙 Y, hf, inferInstance, Category.comp_id f⟩

/-- **A locally closed immersion is a topological embedding.** In particular it is injective on
points. -/
theorem IsLocallyClosedImmersion.isEmbedding {f : X ⟶ Y} (hf : IsLocallyClosedImmersion f) :
    IsEmbedding f.base := by
  obtain ⟨U, i, j, hi, hj, rfl⟩ := (isLocallyClosedImmersion_iff_exists_comp f).mp hf
  rw [comp_base, TopCat.coe_comp]
  exact j.isOpenEmbedding.isEmbedding.comp hi.isClosedEmbedding.isEmbedding

/-- **The image of a locally closed immersion is locally closed.** -/
theorem IsLocallyClosedImmersion.isLocallyClosed_range {f : X ⟶ Y}
    (hf : IsLocallyClosedImmersion f) : IsLocallyClosed (Set.range f.base) := by
  obtain ⟨U, i, j, hi, hj, rfl⟩ := (isLocallyClosedImmersion_iff_exists_comp f).mp hf
  rw [comp_base, TopCat.coe_comp, Set.range_comp]
  exact hi.isClosedEmbedding.isClosed_range.isLocallyClosed.image
    j.isOpenEmbedding.isInducing j.isOpenEmbedding.isOpen_range.isLocallyClosed

/-- **Locally closed immersions from local closed immersions.** If every point `x` of `X` has an
open neighbourhood `V` of `f x` in `Y` over which `f` restricts to a closed immersion
`f⁻¹(V) → V`, then `f` is a locally closed immersion: it is a closed immersion into the union of
these opens. -/
theorem isLocallyClosedImmersion_of_forall_exists_restrictPreimage {f : X ⟶ Y}
    (h : ∀ x : X, ∃ V : Opens Y, f.base x ∈ V ∧ IsClosedImmersion (f.restrictPreimage V)) :
    IsLocallyClosedImmersion f := by
  choose V hxV hV using h
  let O : Opens Y := ⨆ x, V x
  have hVO (x : X) : V x ≤ O := le_iSup V x
  have hO : Set.range f.base ⊆ (O : Set Y) := by
    rintro _ ⟨x, rfl⟩
    exact hVO x (hxV x)
  refine ⟨O, hO, ?_⟩
  -- descend along the cover of `Y|_O` by the opens `V x`
  refine IsClosedImmersion.of_iSup_eq_top
    (fun x ↦ (Opens.map (Y.ofRestrict O.isOpenEmbedding).base).obj (V x))
    (eq_top_iff.mpr fun y _ ↦ ?_) fun x ↦ ?_
  · obtain ⟨x, hx⟩ := Opens.mem_iSup.mp y.property
    exact Opens.mem_iSup.mpr ⟨x, hx⟩
  -- over `V x`, the corestriction of `f` is the restriction of `f` itself
  have hrange : Set.range (Y.ofRestrict (V x).isOpenEmbedding).base ⊆ (O : Set Y) := by
    rintro _ ⟨y, rfl⟩
    exact hVO x y.property
  refine (Hom.prop_restrictPreimage_iff_of_isOpenImmersion (f.liftToRestrict hO) _
    (@IsClosedImmersion.{u}) (f.restrictPreimage (V x))
    (X.ofRestrict ((Opens.map f.base).obj (V x)).isOpenEmbedding)
    ((Y.ofRestrict (V x).isOpenEmbedding).liftToRestrict hrange) ?_ ?_ ?_).mpr (hV x)
  -- the base of `ofRestrict` is the inclusion of the open (`ofRestrict_base`, by `rfl`)
  · rw [Hom.range_liftToRestrict]
    exact congrArg _ (Opens.set_range_inclusion' (V x))
  · rw [Opens.map_coe, ← Set.preimage_comp, ← TopCat.coe_comp, ← comp_base,
      Hom.liftToRestrict_ofRestrict]
    exact Opens.set_range_inclusion' _
  · rw [← cancel_mono (Y.ofRestrict O.isOpenEmbedding), Category.assoc, Category.assoc,
      Hom.liftToRestrict_ofRestrict, Hom.liftToRestrict_ofRestrict, Hom.restrictPreimage_ofRestrict]

end TauCeti.PreAdicSpace
