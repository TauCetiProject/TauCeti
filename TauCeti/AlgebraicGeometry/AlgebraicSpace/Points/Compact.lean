/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Surjective
import Mathlib.AlgebraicGeometry.Morphisms.Descent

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
  -- A quasi-compact open `W` of `U` already surjects onto `|F|`.
  obtain ⟨W : U.Opens, hW, hWF⟩ :=
    ha.isOpenQuotientMap.isOpenMap.exists_opens_image_eq_of_prespectralSpace
      ha.isOpenQuotientMap.continuous (by simp [ha.ofHom_surjective.range_eq]) isOpen_univ
      isCompact_univ
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.1 hW
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have : ContainsIdentities @Etale.{u} := IsMultiplicative.toContainsIdentities
  obtain ⟨V, q, hq, hqe, hV⟩ := W.toScheme.exists_hom_isAffine_of_isZariskiLocalAtSource @Etale
  let v : V ⟶ U := q ≫ W.ι
  have hv : Etale v := inferInstance
  have : IsStableUnderComposition @Etale.{u} := IsMultiplicative.toIsStableUnderComposition
  have he : MorphismProperty.presheaf @Etale (yoneda.map v ≫ a) :=
    (relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})).comp_mem _ _
      (relative_map hv) ha.etale
  refine ⟨V, v, hV, he, (pointSet.map_surjective_iff he.rep).1 ?_⟩
  refine SurjectiveOnPoints.iff_surjective_map.1 <|
    SurjectiveOnPoints.iff_surjective_ofHom.2 fun p ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hWF.ge (Set.mem_univ p)
  obtain ⟨x, hx⟩ := hq.surj ⟨y, hy⟩
  refine ⟨x, (pointSet.ofHom_yoneda_map_comp v a x).trans (congrArg _ ?_)⟩
  rw [Scheme.Hom.comp_apply, hx, Scheme.Opens.ι_apply]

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
