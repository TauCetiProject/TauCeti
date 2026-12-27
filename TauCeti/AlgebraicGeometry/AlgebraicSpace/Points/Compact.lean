/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Surjective
import TauCeti.AlgebraicGeometry.Cover.Etale

/-!
# Algebraic spaces with quasi-compact space of points

The space of points `|F|` of an algebraic space `F` is quasi-compact exactly when `F` has an étale
atlas by an affine scheme. If `h_U ⟶ F` is any étale atlas, then finitely many affine opens of `U`
already cover `|F|`, because `U → |F|` is open, and their disjoint union is such an atlas.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.compactSpace_pointSet_iff_exists_etaleAtlas`: `|F|` is
  quasi-compact if and only if `F` has an étale atlas by an affine scheme.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.exists_isAffine`: if `|F|` is quasi-compact, any
  étale atlas is refined by one with affine source.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F : SchemePresheaf.{u}}

/-- If `|F|` is quasi-compact, then every étale atlas `h_U ⟶ F` is refined by an étale atlas
`h_V ⟶ h_U ⟶ F` with `V` affine. -/
theorem EtaleAtlas.exists_isAffine [CompactSpace (pointSet F)] {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) :
    ∃ (V : Scheme.{u}) (v : V ⟶ U), IsAffine V ∧ EtaleAtlas (yoneda.map v ≫ a) := by
  obtain ⟨V, v, hV, hv, hs⟩ := U.exists_isAffine_etale_surjective_comp
    ha.isOpenQuotientMap.isOpenMap ha.ofHom_surjective
  have : IsStableUnderComposition @Etale.{u} := IsMultiplicative.toIsStableUnderComposition
  have he : MorphismProperty.presheaf @Etale (yoneda.map v ≫ a) :=
    (relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})).comp_mem _ _
      (relative_map hv) ha.etale
  refine ⟨V, v, hV, he, (pointSet.map_surjective_iff he.rep).1 ?_⟩
  refine SurjectiveOnPoints.iff_surjective_map.1 <|
    SurjectiveOnPoints.iff_surjective_ofHom.2 fun p ↦ ?_
  obtain ⟨x, rfl⟩ := hs p
  exact ⟨x, pointSet.ofHom_yoneda_map_comp v a x⟩

/-- For a presheaf `F` with an étale atlas, for instance an algebraic space, the space of points
`|F|` is quasi-compact if and only if `F` has an étale atlas by an affine scheme. -/
theorem compactSpace_pointSet_iff_exists_etaleAtlas
    (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) :
    CompactSpace (pointSet F) ↔
      ∃ (V : Scheme.{u}) (_ : IsAffine V) (b : yoneda.obj V ⟶ F), EtaleAtlas b := by
  refine ⟨fun _ ↦ ?_, fun ⟨V, _, b, hb⟩ ↦
    (SurjectiveOnPoints.iff_surjective_ofHom.2 hb.ofHom_surjective).compactSpace⟩
  obtain ⟨U, a, ha⟩ := hF
  obtain ⟨V, v, hV, hv⟩ := ha.exists_isAffine
  exact ⟨V, hV, _, hv⟩

end TauCeti.AlgebraicGeometry.Spaces
