/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Pullback of the origin under translation on a group scheme

The inverse image of the origin under the map `(t, g) ↦ a(t) * g` is the graph of
`a⁻¹`. The square is cartesian as schemes and gives the equality of ideal sheaves,
including on nonreduced test schemes.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

variable {S : Scheme.{u}} {G T : Over S} [GrpObj G]

/-- The fibre over the origin of `(t, g) ↦ a(t) * g` is the graph of the inverse of `a`. -/
theorem isPullback_graphSection_inv_one_left (a : T ⟶ G) :
    IsPullback (TauCeti.AlgebraicGeometry.graphSection (a⁻¹ : T ⟶ G)) T.hom
      ((fst T G ≫ a) * snd T G).left η[G].left := by
  have hbraid : (β_ G T).hom ≫ ((fst T G ≫ a) * snd T G) =
      (leftTranslationProd (a⁻¹ : T ⟶ G)).inv ≫ fst G T := by
    simp [MonObj.comp_mul, ← Category.assoc]
  refine (isPullback_lift_leftTranslationProd_inv_fst (a⁻¹ : T ⟶ G)).of_iso (Iso.refl _)
    ((Over.forget S).mapIso (β_ G T)) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Functor.mapIso_hom, Over.forget_map, Iso.refl_hom, Category.id_comp,
      Over.braiding_hom_left, TauCeti.AlgebraicGeometry.baseChangeMap_id, Category.comp_id] using
      TauCeti.AlgebraicGeometry.lift_left_comp_pullbackSymmetry_hom (a⁻¹ : T ⟶ G) (𝟙 T)
  · simp
  · simpa only [Functor.mapIso_hom, Over.forget_map, Iso.refl_hom, Category.comp_id,
      Over.comp_left] using congrArg Over.Hom.left hbraid.symm
  · simp

/-- Pulling the ideal of the origin back under translation gives the ideal of the graph of
the inverse point. -/
theorem comap_ker_one_left_eq_ker_graphSection_inv [IsSeparated G.hom] (a : T ⟶ G) :
    η[G].left.ker.comap ((fst T G ≫ a) * snd T G).left =
      (TauCeti.AlgebraicGeometry.graphSection (a⁻¹ : T ⟶ G)).ker :=
  (Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
    (isPullback_graphSection_inv_one_left a)).symm

end TauCeti.GroupScheme
