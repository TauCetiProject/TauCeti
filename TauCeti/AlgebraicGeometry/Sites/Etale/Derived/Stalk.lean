/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
public import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
public import TauCeti.CategoryTheory.Sites.GlobalSections
public import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf

/-!
# Stalks on the derived category of étale sheaves

Let `X` be a scheme and `Λ` a ring. The stalk functor at a geometric point `s` of `X` is exact, so
it induces a functor from the derived category `D(X, Λ)` of étale sheaves of `Λ`-modules to `D(Λ)`.
This file computes it on inverse images and on constant sheaves.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.derivedPullbackCompEtaleStalkIso`: the stalk of `f^* K` at `s` is
  the stalk of `K` at `s ≫ f`, naturally in `K`.
* `AlgebraicGeometry.Scheme.derivedEtaleStalkConstantSheafIso`: the stalks of the constant sheaf `M`
  placed in degree `n` are `M` placed in degree `n`.

## References

* The Stacks Project, Tag 03PO (stalks of étale sheaves).
-/

public section

noncomputable section

universe w₁ w₂ w₃ u

open CategoryTheory DerivedCategory TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

section Pullback

variable (f : Y ⟶ X) (Λ : Type u) [Ring Λ]
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} Λ)] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Y)

/-- On derived categories, the stalk of `f^* K` at a geometric point `s` is the stalk of `K` at
`s ≫ f`. -/
def Hom.derivedPullbackCompEtaleStalkIso :
    (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory ⋙
        (etaleStalk Λ s).mapDerivedCategory ≅
      (etaleStalk Λ (s ≫ f)).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (f.smallEtalePullbackCompEtaleStalkIso Λ s)

/-- The isomorphism `derivedPullbackCompEtaleStalkIso` is the comparison of derived functors of
composites, followed by the derived isomorphism of stalks of sheaves. -/
lemma Hom.derivedPullbackCompEtaleStalkIso_hom :
    (f.derivedPullbackCompEtaleStalkIso Λ s).hom =
      (Functor.mapDerivedCategoryCompIso _ _).hom ≫
        NatTrans.mapDerivedCategory (f.smallEtalePullbackCompEtaleStalkIso Λ s).hom := by
  rw [derivedPullbackCompEtaleStalkIso, Iso.trans_hom, NatIso.mapDerivedCategory_hom]

/-- On a complex `K` of étale sheaves, `derivedPullbackCompEtaleStalkIso` is the termwise
isomorphism `(f^* Kⁿ)_s ≅ (Kⁿ)_{s ≫ f}`, up to the identifications of derived functors of exact
functors with termwise ones. -/
@[simp]
lemma Hom.derivedPullbackCompEtaleStalkIso_hom_app_Q_obj
    (K : CochainComplex (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) ℤ) :
    (f.derivedPullbackCompEtaleStalkIso Λ s).hom.app (Q.obj K) =
      (etaleStalk Λ s).mapDerivedCategory.map
          ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategoryFactors.hom.app K) ≫
        (etaleStalk Λ s).mapDerivedCategoryFactors.hom.app _ ≫
          Q.map ((NatTrans.mapHomologicalComplex
            (f.smallEtalePullbackCompEtaleStalkIso Λ s).hom (.up ℤ)).app K) ≫
            (etaleStalk Λ (s ≫ f)).mapDerivedCategoryFactors.inv.app K := by
  rw [derivedPullbackCompEtaleStalkIso_hom]
  exact Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj _ _
    (f.smallEtalePullbackCompEtaleStalkIso Λ s).hom K

end Pullback

section Point

open CategoryTheory.Functor

variable {Λ : Type u} [Ring Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology (Spec (.of Ω))) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} Λ)]

/-- The derived stalk at a geometric point is computed by pulling back to the
point and taking global sections there. -/
def Hom.derivedEtaleStalkIso (s : Spec (.of Ω) ⟶ Y) :
    (etaleStalk Λ s).mapDerivedCategory ≅
      (s.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory ⋙
        (Sheaf.Γ (smallEtaleTopology (Spec (.of Ω))) (ModuleCat.{u} Λ)).mapDerivedCategory :=
  eqToIso (by rw [Category.id_comp] :
    (etaleStalk Λ s).mapDerivedCategory =
      (etaleStalk Λ (𝟙 _ ≫ s)).mapDerivedCategory) ≪≫
    (s.derivedPullbackCompEtaleStalkIso Λ (𝟙 _)).symm ≪≫
    isoWhiskerLeft _ (NatIso.mapDerivedCategory
      (pointSmallEtaleIdSheafFiberIso (A := ModuleCat.{u} Λ) Ω))

/-- The stalk identification uses pullback compatibility at the identity point,
followed by the identification of its stalk with global sections. -/
lemma Hom.derivedEtaleStalkIso_hom (s : Spec (.of Ω) ⟶ Y) :
    (s.derivedEtaleStalkIso (Λ := Λ)).hom =
      eqToHom (by rw [Category.id_comp] :
        (etaleStalk Λ s).mapDerivedCategory =
          (etaleStalk Λ (𝟙 _ ≫ s)).mapDerivedCategory) ≫
      (s.derivedPullbackCompEtaleStalkIso Λ (𝟙 _)).inv ≫
      whiskerLeft _ (NatIso.mapDerivedCategory
        (pointSmallEtaleIdSheafFiberIso (A := ModuleCat.{u} Λ) Ω)).hom := (rfl)

end Point

section Constant

variable {Λ : Type u} [Ring Λ]
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} Λ)] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X) (M : ModuleCat.{u} Λ) (n : ℤ)

/-- The stalk at a geometric point of the constant sheaf `M` placed in degree `n` is the module `M`
placed in degree `n`. -/
def derivedEtaleStalkConstantSheafIso :
    (etaleStalk Λ s).mapDerivedCategory.obj ((singleFunctor _ n).obj
        ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj M)) ≅
      (singleFunctor _ n).obj M :=
  ((etaleStalk Λ s).mapDerivedCategorySingleFunctor n).app _ ≪≫
    (singleFunctor _ n).mapIso ((pointSmallEtale s).sheafFiberConstantSheafIso M)

/-- The isomorphism `derivedEtaleStalkConstantSheafIso` is induced by the identification of the
stalk of the constant sheaf `M` with `M`. -/
@[simp]
lemma derivedEtaleStalkConstantSheafIso_hom :
    (derivedEtaleStalkConstantSheafIso s M n).hom =
      ((etaleStalk Λ s).mapDerivedCategorySingleFunctor n).hom.app _ ≫
        (singleFunctor _ n).map ((pointSmallEtale s).sheafFiberConstantSheafIso M).hom :=
  (rfl)

end Constant

end AlgebraicGeometry.Scheme
