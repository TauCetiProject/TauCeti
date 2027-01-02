/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
public import TauCeti.Algebra.Homology.DerivedCategory.Square
public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Assoc
public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Sheaves

import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Derived exchange on small étale sites

On the unbounded derived categories of étale module sheaves, exact inverse image is left
adjoint to total direct image. The exchange transformation for a commutative square of
schemes is the mate of the canonical comparison of the two composites of inverse images.
For a rectangle formed by successive base changes, this exchange transformation is the
pasted transformation under the composition comparisons for inverse image.

Exchange is invertible when the derived pullback along `g` is full and essentially surjective
and that along `g'` is fully faithful, or when the derived unit for `f'` and counit for `f`
are invertible. In particular, either pair of parallel scheme isomorphisms suffices by
`Scheme.Hom.isEquivalence_smallEtalePullback` and `Functor.isEquivalence_mapDerivedCategory`.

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
abbrev smallEtaleDerivedAdjunction :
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

/-- The forward composition comparison is the derived ordinary comparison followed
by the inverse of the exact-functor composition comparison. -/
theorem smallEtaleDerivedPullbackComp_hom :
    (f.smallEtaleDerivedPullbackComp (Λ := Λ) g).hom =
      (f.smallEtalePullbackComp g (ModuleCat.{u} Λ)).hom.mapDerivedCategory ≫
        (mapDerivedCategoryCompIso _ _).inv := by
  simp [smallEtaleDerivedPullbackComp]

/-- The inverse composition comparison is the exact-functor composition comparison followed
by the inverse of the derived ordinary comparison. -/
theorem smallEtaleDerivedPullbackComp_inv :
    (f.smallEtaleDerivedPullbackComp (Λ := Λ) g).inv =
      (mapDerivedCategoryCompIso _ _).hom ≫
        (f.smallEtalePullbackComp g (ModuleCat.{u} Λ)).inv.mapDerivedCategory := by
  simp [smallEtaleDerivedPullbackComp]

end Composition

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

variable {Λ : Type u} [Ring Λ]

/-- Derived inverse image along the identity is isomorphic to the identity functor. -/
def smallEtaleDerivedPullbackId (X : Scheme.{u})
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))] :
    (𝟙 X : X ⟶ X).smallEtaleDerivedPullback Λ ≅ 𝟭 _ :=
  NatIso.mapDerivedCategoryToId (Hom.smallEtalePullbackId X (ModuleCat.{u} Λ))

/-- The derived identity comparison is obtained by deriving the ordinary one. -/
theorem smallEtaleDerivedPullbackId_hom (X : Scheme.{u})
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))] :
    (smallEtaleDerivedPullbackId (Λ := Λ) X).hom =
      (Hom.smallEtalePullbackId X (ModuleCat.{u} Λ)).hom.mapDerivedCategory ≫
        (mapDerivedCategoryIdIso _).hom :=
  NatIso.mapDerivedCategoryToId_hom _

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

variable {Λ : Type u} [Ring Λ]

section Unitality

variable {X Y : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

/-- For `𝟙 X ≫ f = f`, the derived composition comparison agrees with the derived identity
comparison and the right unitor. -/
@[reassoc]
theorem smallEtaleDerivedPullbackComp_id_left (f : X ⟶ Y) :
    (smallEtaleDerivedPullbackComp (Λ := Λ) (𝟙 X) f).inv ≫
        (smallEtalePullbackCongr (Category.id_comp f) (ModuleCat.{u} Λ)).hom.mapDerivedCategory =
      whiskerLeft (f.smallEtaleDerivedPullback Λ)
        (X.smallEtaleDerivedPullbackId (Λ := Λ)).hom ≫ (rightUnitor _).hom := by
  simpa only [smallEtaleDerivedPullbackComp_inv, smallEtaleDerivedPullbackId_hom,
    NatTrans.mapDerivedCategory_comp, Category.assoc] using
    mapDerivedCategoryCompIso_right_unitality (smallEtalePullbackId X (ModuleCat.{u} Λ)).hom
      ((smallEtalePullbackComp (𝟙 X) f (ModuleCat.{u} Λ)).inv ≫
        (smallEtalePullbackCongr (Category.id_comp f) (ModuleCat.{u} Λ)).hom) (by
        apply NatTrans.ext
        funext K
        simp only [NatTrans.comp_app, whiskerLeft_app, rightUnitor_hom_app, Functor.comp_obj,
          Functor.id_obj, Category.comp_id]
        exact smallEtalePullbackComp_id_left_inv_app (ModuleCat.{u} Λ) f K)

/-- For `f ≫ 𝟙 Y = f`, the derived composition comparison agrees with the derived identity
comparison and the left unitor. -/
@[reassoc]
theorem smallEtaleDerivedPullbackComp_id_right (f : X ⟶ Y) :
    (f.smallEtaleDerivedPullbackComp (Λ := Λ) (𝟙 Y)).inv ≫
        (smallEtalePullbackCongr (Category.comp_id f) (ModuleCat.{u} Λ)).hom.mapDerivedCategory =
      whiskerRight (Y.smallEtaleDerivedPullbackId (Λ := Λ)).hom
        (f.smallEtaleDerivedPullback Λ) ≫ (leftUnitor _).hom := by
  simpa only [smallEtaleDerivedPullbackComp_inv, smallEtaleDerivedPullbackId_hom,
    NatTrans.mapDerivedCategory_comp, Category.assoc] using
    mapDerivedCategoryCompIso_left_unitality (smallEtalePullbackId Y (ModuleCat.{u} Λ)).hom
      ((f.smallEtalePullbackComp (𝟙 Y) (ModuleCat.{u} Λ)).inv ≫
        (smallEtalePullbackCongr (Category.comp_id f) (ModuleCat.{u} Λ)).hom) (by
        apply NatTrans.ext
        funext K
        simp only [NatTrans.comp_app, whiskerRight_app, leftUnitor_hom_app, Functor.comp_obj,
          Functor.id_obj, Category.comp_id]
        exact smallEtalePullbackComp_id_right_inv_app (ModuleCat.{u} Λ) f K)

end Unitality

section Associativity

variable {W X Y Z : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology W) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Z) (ModuleCat.{u} Λ))]

/-- The two derived comparisons for a triple composite agree after applying the associator
and identifying the two composites of scheme morphisms. -/
@[reassoc]
theorem smallEtaleDerivedPullbackComp_assoc (f : W ⟶ X) (g : X ⟶ Y) (k : Y ⟶ Z) :
    whiskerRight (g.smallEtaleDerivedPullbackComp (Λ := Λ) k).inv
        (f.smallEtaleDerivedPullback Λ) ≫
      (f.smallEtaleDerivedPullbackComp (Λ := Λ) (g ≫ k)).inv ≫
      NatTrans.mapDerivedCategory
        (smallEtalePullbackCongr (Category.assoc f g k).symm (ModuleCat.{u} Λ)).hom =
    (associator (k.smallEtaleDerivedPullback Λ) (g.smallEtaleDerivedPullback Λ)
      (f.smallEtaleDerivedPullback Λ)).hom ≫
      whiskerLeft (k.smallEtaleDerivedPullback Λ)
        (f.smallEtaleDerivedPullbackComp (Λ := Λ) g).inv ≫
      ((f ≫ g).smallEtaleDerivedPullbackComp (Λ := Λ) k).inv := by
  simpa only [smallEtaleDerivedPullbackComp_inv, NatTrans.mapDerivedCategory_comp,
    Category.assoc] using
    mapDerivedCategoryCompIso_associativity (k.smallEtalePullback (ModuleCat.{u} Λ))
      (g.smallEtalePullback (ModuleCat.{u} Λ)) (f.smallEtalePullback (ModuleCat.{u} Λ))
      (g.smallEtalePullbackComp k (ModuleCat.{u} Λ)).inv
      ((f.smallEtalePullbackComp (g ≫ k) (ModuleCat.{u} Λ)).inv ≫
        (smallEtalePullbackCongr (Category.assoc f g k).symm (ModuleCat.{u} Λ)).hom)
      (f.smallEtalePullbackComp g (ModuleCat.{u} Λ)).inv
      ((f ≫ g).smallEtalePullbackComp k (ModuleCat.{u} Λ)).inv (by
        apply NatTrans.ext
        funext K
        symm
        simpa only [sheafPullbackComp'_smallEtaleBaseChangeComp, smallEtalePullbackCongr_refl,
          Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app,
          Functor.map_comp, Category.assoc, Category.comp_id, Category.id_comp,
          whiskerRight_app, whiskerLeft_app, associator_hom_app] using
          sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app (ModuleCat.{u} Λ) f g k
            (f ≫ g) (g ≫ k) ((f ≫ g) ≫ k) rfl rfl rfl (Category.assoc f g k) K)

end Associativity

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
theorem smallEtaleDerivedPullbackSquareIso_hom :
    (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).hom =
      TwoSquare.mapDerivedCategory
        (f.smallEtalePullbackSquareIso g f' g' (ModuleCat.{u} Λ) h).hom := by
  simp [smallEtaleDerivedPullbackSquareIso, TwoSquare.mapDerivedCategory_def]

/-- The derived square comparison factors through the pullbacks of the two composites. -/
theorem smallEtaleDerivedPullbackSquareIso_hom_eq_comp :
    (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).hom =
      (f'.smallEtaleDerivedPullbackComp (Λ := Λ) g).inv ≫
        (smallEtalePullbackCongr h (ModuleCat.{u} Λ)).hom.mapDerivedCategory ≫
          (g'.smallEtaleDerivedPullbackComp (Λ := Λ) f).hom := by
  simp only [smallEtaleDerivedPullbackSquareIso_hom, TwoSquare.mapDerivedCategory_def,
    smallEtalePullbackSquareIso_def, Iso.trans_hom, Iso.symm_hom,
    smallEtaleDerivedPullbackComp_inv, smallEtaleDerivedPullbackComp_hom,
    NatTrans.mapDerivedCategory_comp, Category.assoc]

/-- The inverse derived square comparison is induced by the inverse ordinary comparison. -/
theorem smallEtaleDerivedPullbackSquareIso_inv :
    (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).inv =
      TwoSquare.mapDerivedCategory
        (f.smallEtalePullbackSquareIso g f' g' (ModuleCat.{u} Λ) h).inv := by
  simp [smallEtaleDerivedPullbackSquareIso, TwoSquare.mapDerivedCategory_def]

/-- Interchanging the two paths around a commutative square inverts its derived comparison. -/
theorem smallEtaleDerivedPullbackSquareIso_symm :
    (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).symm =
      g.smallEtaleDerivedPullbackSquareIso (Λ := Λ) f g' f' h.symm := by
  refine Iso.ext ?_
  rw [Iso.symm_hom, smallEtaleDerivedPullbackSquareIso_inv,
    smallEtaleDerivedPullbackSquareIso_hom, ← Iso.symm_hom,
    smallEtalePullbackSquareIso_symm]

/-- Derived base change on small étale sites, in the direction from inverse image after total
direct image to total direct image after inverse image. -/
def smallEtaleTotalDirectImageBaseChangeMap :
    f.smallEtaleTotalDirectImage Λ ⋙ g.smallEtaleDerivedPullback Λ ⟶
      g'.smallEtaleDerivedPullback Λ ⋙ f'.smallEtaleTotalDirectImage Λ :=
  mateEquiv (f.smallEtaleDerivedAdjunction Λ) (f'.smallEtaleDerivedAdjunction Λ)
    (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).hom

/-- The derived exchange map is the mate of the derived inverse-image comparison. -/
theorem smallEtaleTotalDirectImageBaseChangeMap_def :
    f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) g f' g' h =
      mateEquiv (f.smallEtaleDerivedAdjunction Λ) (f'.smallEtaleDerivedAdjunction Λ)
        (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).hom := (rfl)

/-- Under the derived adjunction for `f'`, the exchange map is the pullback square comparison
followed by the pullback along `g'` of the derived counit for `f`. -/
@[reassoc]
theorem smallEtaleTotalDirectImageBaseChangeMap_counit_app
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :
    (f'.smallEtaleDerivedPullback Λ).map
        ((f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) g f' g' h).app K) ≫
      (f'.smallEtaleDerivedAdjunction Λ).counit.app ((g'.smallEtaleDerivedPullback Λ).obj K) =
        (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).hom.app
          ((f.smallEtaleTotalDirectImage Λ).obj K) ≫
            (g'.smallEtaleDerivedPullback Λ).map ((f.smallEtaleDerivedAdjunction Λ).counit.app K) :=
  mateEquiv_counit (f.smallEtaleDerivedAdjunction Λ) (f'.smallEtaleDerivedAdjunction Λ) _ K

/-- Exchange is invertible if pullback along `g` is full and essentially surjective and
pullback along `g'` is fully faithful. -/
instance isIso_smallEtaleTotalDirectImageBaseChangeMap_of_full_essSurj_base
    [(g.smallEtaleDerivedPullback Λ).Full] [(g.smallEtaleDerivedPullback Λ).EssSurj]
    [(g'.smallEtaleDerivedPullback Λ).Full] [(g'.smallEtaleDerivedPullback Λ).Faithful] :
    IsIso (f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) g f' g' h) := by
  rw [smallEtaleTotalDirectImageBaseChangeMap_def, NatTrans.isIso_iff_isIso_app]
  intro K
  rw [Adjunction.isIso_mateEquiv_app_iff_mem_essImage]
  exact EssSurj.mem_essImage _ _

/-- Exchange is invertible if the derived unit for `f'` and counit for `f` are invertible. -/
instance isIso_smallEtaleTotalDirectImageBaseChangeMap_of_isIso_unit_counit
    [IsIso (f'.smallEtaleDerivedAdjunction Λ).unit]
    [IsIso (f.smallEtaleDerivedAdjunction Λ).counit] :
    IsIso (f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) g f' g' h) := by
  rw [smallEtaleTotalDirectImageBaseChangeMap_def]
  infer_instance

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

/-- The derived inverse-image comparisons for two commutative squares paste to the
comparison for their outer rectangle. -/
theorem smallEtaleDerivedPullbackSquareIso_hom_paste :
    (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) (j ≫ g) f'' (j' ≫ g')
      (CommSq.vert_comp ⟨k⟩ ⟨h⟩).w).hom =
      ((TwoSquare.hComp
        (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).hom
        (f'.smallEtaleDerivedPullbackSquareIso (Λ := Λ) j f'' j' k).hom).whiskerTop
          (j.smallEtaleDerivedPullbackComp (Λ := Λ) g).hom).whiskerBottom
          (j'.smallEtaleDerivedPullbackComp (Λ := Λ) g').inv := by
  simp only [smallEtaleDerivedPullbackSquareIso_hom]
  rw [smallEtalePullbackSquareIso_hom_paste (ModuleCat.{u} Λ)
    f f' f'' g g' h.symm j j' k.symm,
    TwoSquare.mapDerivedCategory_whiskerBottom, TwoSquare.mapDerivedCategory_whiskerTop,
    TwoSquare.mapDerivedCategory_hComp]
  simp [TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    smallEtaleDerivedPullbackComp_hom, smallEtaleDerivedPullbackComp_inv,
    Category.assoc, whiskerLeft_comp, whiskerRight_comp]

/-- The derived exchange transformation for an outer rectangle is the paste of the two
exchange transformations, using the composition comparisons of derived inverse images. -/
theorem smallEtaleTotalDirectImageBaseChangeMap_paste :
    f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) (j ≫ g) f'' (j' ≫ g')
      (CommSq.vert_comp ⟨k⟩ ⟨h⟩).w =
      ((TwoSquare.vComp
        (f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) g f' g' h)
        (f'.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) j f'' j' k)).whiskerRight
          (j.smallEtaleDerivedPullbackComp (Λ := Λ) g).hom).whiskerLeft
          (j'.smallEtaleDerivedPullbackComp (Λ := Λ) g').inv := by
  simp only [smallEtaleTotalDirectImageBaseChangeMap_def,
    smallEtaleDerivedPullbackSquareIso_hom_paste (Λ := Λ) f f' f'' g g' j j' h k,
    Adjunction.mateEquiv_whiskerBottom, Adjunction.mateEquiv_whiskerTop]
  rw [mateEquiv_vcomp (f.smallEtaleDerivedAdjunction Λ) (f'.smallEtaleDerivedAdjunction Λ)
    (f''.smallEtaleDerivedAdjunction Λ)]

end Pasting

end AlgebraicGeometry.Scheme.Hom
