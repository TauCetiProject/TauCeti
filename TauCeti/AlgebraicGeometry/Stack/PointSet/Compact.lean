/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.OfSheaf.SchemeMap
public import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology

/-!
# Quasi-compactness of the space of points of a stack

The space of points `|X|` of a stack `X` with a smooth atlas is quasi-compact exactly when `X` has a
smooth atlas by a quasi-compact scheme.

## Main results

* `TauCeti.AlgebraicGeometry.compactSpace_pointSet_ofScheme_iff`: agreement with schemes.
* `TauCeti.AlgebraicGeometry.compactSpace_pointSet_iff_of_isEquivalence`: invariance under
  equivalence.
* `TauCeti.AlgebraicGeometry.compactSpace_pointSet_iff_exists_smoothAtlas`: quasi-compactness of a
  stack through its atlases.
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack SchPseudofunctor
open StackInGroupoids (ofScheme ofSchemeMap)

universe u

variable {X Y : SchPseudofunctor.{u}} {U V : Scheme.{u}}

/-- Equivalent stacks have quasi-compact spaces of points simultaneously. -/
theorem compactSpace_pointSet_iff_of_isEquivalence (κ : X ⟶ Y)
    [∀ S, (κ.app S).toFunctor.IsEquivalence] :
    CompactSpace X.pointSet ↔ CompactSpace Y.pointSet :=
  ⟨fun _ ↦ (pointSetHomeomorphOfIsEquivalence κ).compactSpace,
    fun _ ↦ (pointSetHomeomorphOfIsEquivalence κ).symm.compactSpace⟩

/-- The target of a morphism of stacks which is surjective on points has a quasi-compact space of
points if the source does. -/
theorem compactSpace_pointSet_of_surjective [CompactSpace X.pointSet] {f : X ⟶ Y}
    (hf : Function.Surjective (pointSetMap f)) : CompactSpace Y.pointSet :=
  Function.Surjective.compactSpace (continuous_pointSetMap f) hf

/-- The stack of a scheme has a quasi-compact space of points exactly when the scheme is
quasi-compact. -/
@[simp]
theorem compactSpace_pointSet_ofScheme_iff :
    CompactSpace (ofScheme U).toSchPseudofunctor.pointSet ↔ CompactSpace U :=
  ⟨fun _ ↦ (schemeHomeomorphPointSet U).symm.compactSpace,
    fun _ ↦ (schemeHomeomorphPointSet U).compactSpace⟩

/-- A morphism of schemes is surjective exactly when the morphism of stacks is surjective on
points. -/
theorem pointSetMap_ofSchemeMap_surjective_iff {g : U ⟶ V} :
    Function.Surjective (pointSetMap (ofSchemeMap g)) ↔ Function.Surjective g :=
  pointSetMap_ofSheafMap_surjective_iff.trans
    (Spaces.SurjectiveOnPoints.yoneda_map_iff.trans (surjective_iff g))

/-- **Quasi-compact atlases.** If `X` has a smooth atlas and `|X|` is quasi-compact, then `X` has a
smooth atlas by a quasi-compact scheme: finitely many quasi-compact opens of a given atlas cover
`|X|`, as the atlas is open on points. -/
theorem SmoothAtlas.exists_compactSpace [CompactSpace X.pointSet]
    {a : (ofScheme U).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) :
    ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ X),
      SmoothAtlas b ∧ CompactSpace V := by
  obtain ⟨V, hV, hVa⟩ :=
    ha.isOpenQuotientMap.isOpenMap.exists_opens_image_eq_of_prespectralSpace
      (continuous_pointSetOfHom a) (U := Set.univ) ha.pointSetOfHom_surjective.range_eq.ge
      isOpen_univ isCompact_univ
  let W : U.Opens := V
  -- The restriction of the atlas to `W` is smooth, and surjective on points by the choice of `W`.
  have hι : RepresentableProperty Spaces.SmoothSpace (ofSchemeMap W.ι) :=
    (StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace
      (.yoneda_obj _) (.yoneda_obj _) _).2 (Spaces.SmoothSpace.yoneda_map_iff.2 inferInstance)
  have hsm : RepresentableProperty Spaces.SmoothSpace (ofSchemeMap W.ι ≫ a) :=
    hι.comp (Spaces.smoothSpace_def ▸ ha.smooth)
  have hsurj : Function.Surjective (pointSetOfHom (ofSchemeMap W.ι ≫ a)) := fun p ↦ by
    obtain ⟨x, hx, rfl⟩ : p ∈ pointSetOfHom a '' V.carrier := hVa.symm ▸ Set.mem_univ p
    exact ⟨⟨x, hx⟩, pointSetOfHom_ofSheafMap_yoneda_map_comp W.ι a ⟨x, hx⟩⟩
  exact ⟨W, ofSchemeMap W.ι ≫ a, ⟨Spaces.smoothSpace_def ▸ hsm,
    (pointSetMap_surjective_iff hsm.isRepresentableBySpaces).1
      (pointSetOfHom_surjective_iff.1 hsurj)⟩, isCompact_iff_compactSpace.1 hV⟩

/-- For a stack with a smooth atlas, the space of points `|X|` is quasi-compact exactly when there
is a smooth atlas by a quasi-compact scheme. -/
theorem compactSpace_pointSet_iff_exists_smoothAtlas
    (hX : ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X), SmoothAtlas a) :
    CompactSpace X.pointSet ↔ ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ X),
      SmoothAtlas b ∧ CompactSpace V := by
  refine ⟨fun _ ↦ ?_, fun ⟨V, b, hb, _⟩ ↦
    Function.Surjective.compactSpace (continuous_pointSetOfHom b) hb.pointSetOfHom_surjective⟩
  obtain ⟨U, a, ha⟩ := hX
  exact ha.exists_compactSpace

end TauCeti.AlgebraicGeometry
