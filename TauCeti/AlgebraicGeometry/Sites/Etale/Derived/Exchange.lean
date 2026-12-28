/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Square
public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Assoc

/-!
# Derived exchange on small étale sites

On the unbounded derived categories of étale module sheaves, exact inverse image is left
adjoint to total direct image. The exchange transformation for a commutative square of
schemes is the mate of the canonical comparison of the two composites of inverse images.
For a rectangle formed by successive base changes, this exchange transformation is the
pasted transformation under the composition comparisons for inverse image.

## References

* The Stacks Project, Sections 21.18 and 21.19, Derived pullback and Cohomology of unbounded
  complexes.
-/

public noncomputable section

open CategoryTheory DerivedCategory Functor

universe u w₁ w₂ w₃ w₄ w₅ w₆

namespace AlgebraicGeometry.Scheme.Hom

variable {Λ : Type u} [Ring Λ]

section Adjunction

variable {X Y : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  (f : X ⟶ Y) (Λ)

/-- Exact inverse image on the unbounded derived categories of étale module sheaves. -/
abbrev smallEtaleDerivedPullback :
    DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) ⥤
      DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) :=
  (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory

/-- Total direct image on the unbounded derived categories of étale module sheaves. -/
abbrev smallEtaleTotalDirectImage :
    DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) ⥤
      DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) :=
  (f.smallEtalePushforward (ModuleCat.{u} Λ)).rightDerivedFunctor

/-- Exact inverse image is left adjoint to total direct image on small étale sites. -/
def smallEtaleDerivedAdjunction :
    f.smallEtaleDerivedPullback Λ ⊣ f.smallEtaleTotalDirectImage Λ :=
  (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).mapDerivedCategoryAdjunction

end Adjunction

section Composition

variable {X Y Z : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]
  (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The derived inverse image of a composite identifies with the composite of derived
inverse images. -/
def smallEtaleDerivedPullbackComp :
    (f ≫ g).smallEtaleDerivedPullback Λ ≅
      g.smallEtaleDerivedPullback Λ ⋙ f.smallEtaleDerivedPullback Λ :=
  NatIso.mapDerivedCategory (f.smallEtalePullbackComp g (ModuleCat.{u} Λ)) ≪≫
    (mapDerivedCategoryCompIso _ _).symm

end Composition

section Square

variable {X Y X' Y' : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]
  (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
  (h : f' ≫ g = g' ≫ f)

/-- The canonical square comparison for the derived inverse images of étale module sheaves. -/
def smallEtaleDerivedPullbackSquareIso :
    g.smallEtaleDerivedPullback Λ ⋙ f'.smallEtaleDerivedPullback Λ ≅
      f.smallEtaleDerivedPullback Λ ⋙ g'.smallEtaleDerivedPullback Λ :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (f.smallEtalePullbackSquareIso g f' g' (ModuleCat.{u} Λ) h) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

/-- The derived square comparison is induced by the ordinary square of inverse images. -/
@[simp]
theorem smallEtaleDerivedPullbackSquareIso_hom :
    (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).hom =
      TwoSquare.mapDerivedCategory
        (f.smallEtalePullbackSquareIso g f' g' (ModuleCat.{u} Λ) h).hom := by
  simp [smallEtaleDerivedPullbackSquareIso, TwoSquare.mapDerivedCategory_def]

/-- Derived base change on small étale sites, in the direction from inverse image after total
direct image to total direct image after inverse image. -/
def smallEtaleDerivedBaseChangeMap :
    f.smallEtaleTotalDirectImage Λ ⋙ g.smallEtaleDerivedPullback Λ ⟶
      g'.smallEtaleDerivedPullback Λ ⋙ f'.smallEtaleTotalDirectImage Λ :=
  mateEquiv (f.smallEtaleDerivedAdjunction Λ) (f'.smallEtaleDerivedAdjunction Λ)
    (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).hom

/-- Under the derived adjunction for `f'`, the exchange map is the pullback square comparison
followed by the pullback along `g'` of the derived counit for `f`. -/
@[reassoc]
theorem smallEtaleDerivedBaseChangeMap_counit_app
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    (f'.smallEtaleDerivedPullback Λ).map
        ((f.smallEtaleDerivedBaseChangeMap (Λ := Λ) g f' g' h).app K) ≫
      (f'.smallEtaleDerivedAdjunction Λ).counit.app ((g'.smallEtaleDerivedPullback Λ).obj K) =
        (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).hom.app
          ((f.smallEtaleTotalDirectImage Λ).obj K) ≫
            (g'.smallEtaleDerivedPullback Λ).map ((f.smallEtaleDerivedAdjunction Λ).counit.app K) :=
  mateEquiv_counit (f.smallEtaleDerivedAdjunction Λ) (f'.smallEtaleDerivedAdjunction Λ) _ K

end Square

section Pasting

variable {X Y X' Y' X'' Y'' : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₅} (Sheaf (smallEtaleTopology X'') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₆} (Sheaf (smallEtaleTopology Y'') (ModuleCat.{u} Λ))]
  (f : X ⟶ Y) (f' : X' ⟶ Y') (f'' : X'' ⟶ Y'')
  (g : Y' ⟶ Y) (g' : X' ⟶ X) (j : Y'' ⟶ Y') (j' : X'' ⟶ X')
  (h : f' ≫ g = g' ≫ f) (k : f'' ≫ j = j' ≫ f')
  (l : f'' ≫ (j ≫ g) = (j' ≫ g') ≫ f)

/-- The derived inverse-image comparisons for two commutative squares paste to the
comparison for their outer rectangle. -/
theorem smallEtaleDerivedPullbackSquareIso_hom_paste :
    (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) (j ≫ g) f'' (j' ≫ g') l).hom =
      ((TwoSquare.hComp
        (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).hom
        (f'.smallEtaleDerivedPullbackSquareIso (Λ := Λ) j f'' j' k).hom).whiskerTop
          (j.smallEtaleDerivedPullbackComp (Λ := Λ) g).hom).whiskerBottom
          (j'.smallEtaleDerivedPullbackComp (Λ := Λ) g').inv := by
  simp only [smallEtaleDerivedPullbackSquareIso_hom]
  rw [smallEtalePullbackSquareIso_hom_paste (ModuleCat.{u} Λ)
    f f' f'' g g' h.symm j j' k.symm l.symm,
    TwoSquare.mapDerivedCategory_whiskerBottom, TwoSquare.mapDerivedCategory_whiskerTop,
    TwoSquare.mapDerivedCategory_hComp]
  simp [smallEtaleDerivedPullbackComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    Category.assoc, whiskerLeft_comp, whiskerRight_comp]

/-- The derived exchange transformation for an outer rectangle is the paste of the two
exchange transformations, using the composition comparisons of derived inverse images. -/
theorem smallEtaleDerivedBaseChangeMap_paste :
    f.smallEtaleDerivedBaseChangeMap (Λ := Λ) (j ≫ g) f'' (j' ≫ g') l =
      ((TwoSquare.vComp
        (f.smallEtaleDerivedBaseChangeMap (Λ := Λ) g f' g' h)
        (f'.smallEtaleDerivedBaseChangeMap (Λ := Λ) j f'' j' k)).whiskerRight
          (j.smallEtaleDerivedPullbackComp (Λ := Λ) g).hom).whiskerLeft
          (j'.smallEtaleDerivedPullbackComp (Λ := Λ) g').inv := by
  simp only [smallEtaleDerivedBaseChangeMap, smallEtaleDerivedPullbackSquareIso_hom_paste
    (Λ := Λ) f f' f'' g g' j j' h k l, ← mateEquiv_vcomp]
  ext K : 2
  simp only [comp_obj, smallEtaleDerivedPullbackSquareIso_hom, mateEquiv_apply, NatTrans.comp_app,
    id_obj, rightUnitor_inv_app, whiskerLeft_app, associator_hom_app, associator_inv_app,
    whiskerRight_app, TwoSquare.whiskerBottom_app, TwoSquare.whiskerTop_app, TwoSquare.hComp_app,
    Category.assoc, map_comp, Functor.comp_map, leftUnitor_hom_app, Category.comp_id,
    Category.id_comp, Adjunction.unit_naturality_assoc, TwoSquare.whiskerLeft_app,
    TwoSquare.whiskerRight_app, NatIso.cancel_natIso_hom_left]
  rw [← (f''.smallEtaleTotalDirectImage Λ).map_comp,
    ← (f''.smallEtaleTotalDirectImage Λ).map_comp,
    ← (j'.smallEtaleDerivedPullbackComp (Λ := Λ) g').inv.naturality]
  simp only [Functor.comp_map, Functor.map_comp]

end Pasting

end AlgebraicGeometry.Scheme.Hom
