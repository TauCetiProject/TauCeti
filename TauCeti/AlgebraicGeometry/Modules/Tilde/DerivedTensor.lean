/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.Derived.Tensor
public import TauCeti.AlgebraicGeometry.Modules.Tilde.KFlat

/-!
# The associated sheaf and the derived tensor product

For a commutative ring `R`, the functor `D(R) ⥤ D(𝒪_{Spec R})` induced by the exact functor
`M ↦ M~` commutes with the derived tensor products: there is an isomorphism
`K~ ⊗ᴸ L~ ≅ (K ⊗ᴸ L)~`, natural in the unbounded objects `K` and `L` of `D(R)`.

The isomorphism is the canonical comparison `Functor.mapDerivedTensorComparison` of the cochain
tensor isomorphism `Functor.mapCochainTensorCurriedIso`, so it does not depend on resolutions. It is
invertible because the free cellular resolution of a complex of `R`-modules is K-flat and its
associated complex of sheaves is K-flat too.

## Main results

* `TauCeti.AlgebraicGeometry.tildeDerivedTensorIso`: the natural isomorphism.
* `TauCeti.AlgebraicGeometry.tildeDerivedTensorIso_hom_app_app_kFlatResolutionFunctor`: its value
  when the first object is represented by its free cellular resolution, and
  `TauCeti.AlgebraicGeometry.tildeDerivedTensorIso_hom_app_app_Q`: its value on every pair of
  complexes, by transport along the augmentation.
* `TauCeti.AlgebraicGeometry.tildeDerivedTensorIso_left_unitality` and
  `TauCeti.AlgebraicGeometry.tildeDerivedTensorIso_right_unitality`: its compatibility with the
  identification of `R~` with `𝒪_{Spec R}` and the unitors of the derived tensor products.

## References

* [Stacks Project, Lemma 36.3.9, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry CochainComplex HomologicalComplex

universe w₁ w₂ u

namespace TauCeti.AlgebraicGeometry

variable (R : CommRingCat.{u}) [HasDerivedCategory.{w₁} (ModuleCat.{u} R)]
  [HasDerivedCategory.{w₂} (Spec R).Modules]

/-- The canonical derived tensor comparison of the functor `M ↦ M~` is invertible. -/
instance isIso_mapDerivedTensorComparison_tildeFunctor :
    IsIso ((tilde.functor R).mapDerivedTensorComparison
      (tilde.functor R).mapCochainTensorCurriedIso.hom) :=
  (tilde.functor R).isIso_mapDerivedTensorComparison_of_exists_quasiIso_isKFlat_map _ fun K ↦
    ⟨_, (kFlatResolutionNatTrans (forget (ModuleCat.{u} R) ⋙ ModuleCat.free R)
      (ModuleCat.adj R).counit).app K, inferInstance, inferInstance, fun _ _ ↦ inferInstance⟩

/-- The functor `D(R) ⥤ D(𝒪_{Spec R})` induced by `M ↦ M~` commutes with derived tensor products,
naturally in both objects: `K~ ⊗ᴸ L~ ≅ (K ⊗ᴸ L)~`. -/
def tildeDerivedTensorIso :
    (tilde.functor R).derivedTensorOfMap ≅ (tilde.functor R).mapDerivedTensor :=
  asIso ((tilde.functor R).mapDerivedTensorComparison
    (tilde.functor R).mapCochainTensorCurriedIso.hom)

/-- The isomorphism `K~ ⊗ᴸ L~ ≅ (K ⊗ᴸ L)~` is the canonical derived tensor comparison. -/
@[simp]
lemma tildeDerivedTensorIso_hom :
    (tildeDerivedTensorIso R).hom = (tilde.functor R).mapDerivedTensorComparison
      (tilde.functor R).mapCochainTensorCurriedIso.hom :=
  (rfl)

/-- Let `P` be the free cellular resolution of `K`. On the pair of complexes `(P, L)`, the
isomorphism `P~ ⊗ᴸ L~ ≅ (P ⊗ᴸ L)~` is the cochain tensor comparison, with both derived tensor
products computed by the K-flat complexes `P` and `P~`. In particular this applies to the free
cellular resolutions of two complexes. -/
theorem tildeDerivedTensorIso_hom_app_app_kFlatResolutionFunctor
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    letI F := tilde.functor R
    letI P := (kFlatResolutionFunctor (forget (ModuleCat.{u} R) ⋙ ModuleCat.free R)
      (ModuleCat.adj R).counit).obj K
    ((tildeDerivedTensorIso R).hom.app (DerivedCategory.Q.obj P)).app (DerivedCategory.Q.obj L) =
      ((derivedTensor _).map (F.mapDerivedCategoryFactors.hom.app P)).app _ ≫
        ((derivedTensor _).obj _).map (F.mapDerivedCategoryFactors.hom.app L) ≫
        (derivedTensorKFlatLeftIso ((F.mapHomologicalComplex (.up ℤ)).obj P)
          ((F.mapHomologicalComplex (.up ℤ)).obj L)).hom ≫
        DerivedCategory.Q.map (F.mapCochainTensorIso P L).hom ≫
        F.mapDerivedCategoryFactors.inv.app (P ⊗ L) ≫
        F.mapDerivedCategory.map (derivedTensorKFlatLeftIso P L).inv := by
  rw [tildeDerivedTensorIso_hom,
    Functor.mapDerivedTensorComparison_app_app_of_isKFlat_left_of_isKFlat_map,
    Functor.mapCochainTensorCurriedIso_hom_app_app]
  simp only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom]

/-- On a pair of complexes `(K, L)`, the isomorphism `K~ ⊗ᴸ L~ ≅ (K ⊗ᴸ L)~` is its value on
`(P, L)`, for the free cellular resolution `P` of `K`, transported along the augmentation
`P ⟶ K`. -/
theorem tildeDerivedTensorIso_hom_app_app_Q (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    letI F := tilde.functor R
    letI E := forget (ModuleCat.{u} R) ⋙ ModuleCat.free R
    letI ε := asIso (DerivedCategory.Q.map
      ((kFlatResolutionNatTrans E (ModuleCat.adj R).counit).app K))
    ((tildeDerivedTensorIso R).hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) =
      ((derivedTensor _).map (F.mapDerivedCategory.map ε.inv)).app _ ≫
        ((tildeDerivedTensorIso R).hom.app (DerivedCategory.Q.obj
          ((kFlatResolutionFunctor E (ModuleCat.adj R).counit).obj K))).app
            (DerivedCategory.Q.obj L) ≫
        F.mapDerivedCategory.map (((derivedTensor _).map ε.hom).app _) := by
  let ε := asIso (DerivedCategory.Q.map ((kFlatResolutionNatTrans
    (forget (ModuleCat.{u} R) ⋙ ModuleCat.free R) (ModuleCat.adj R).counit).app K))
  let a := ((derivedTensor _).mapIso ((tilde.functor R).mapDerivedCategory.mapIso ε)).app
    ((tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj L))
  exact (Iso.eq_inv_comp a).2
    congr(($((tildeDerivedTensorIso R).hom.naturality ε.hom)).app (DerivedCategory.Q.obj L))

/-- For the functor `M ↦ M~`, the comparison of the derived tensor units `𝒪_{Spec R}[0] ≅ R[0]~` is
the identification of `𝒪_{Spec R}` with `R~`, followed by the comparison of single complexes. -/
lemma mapDerivedUnitIso_tildeFunctor_hom :
    (tilde.functor R).mapDerivedUnitIso.hom =
      (DerivedCategory.singleFunctor (Spec R).Modules 0).map (tildeSelf (R := R)).inv ≫
        ((tilde.functor R).mapDerivedCategorySingleFunctor 0).inv.app (𝟙_ (ModuleCat.{u} R)) := by
  rw [Functor.mapDerivedUnitIso_hom, tilde_ε]
  -- The two sides differ in the spelling of the units: `𝟙_ (Spec R).Modules` is the structure
  -- sheaf as a module, and `𝟙_ (ModuleCat R)` is `R`.
  rfl

/-- The isomorphism `R[0]~ ⊗ᴸ X~ ≅ (R[0] ⊗ᴸ X)~` is compatible with the left unitors, through the
identification of `R[0]~` with `𝒪_{Spec R}[0]`. -/
@[reassoc]
theorem tildeDerivedTensorIso_left_unitality (X : DerivedCategory (ModuleCat.{u} R)) :
    ((derivedTensor _).map (tilde.functor R).mapDerivedUnitIso.hom).app _ ≫
        ((tildeDerivedTensorIso R).hom.app _).app X ≫
        (tilde.functor R).mapDerivedCategory.map ((derivedTensorLeftUnitor _).hom.app X) =
      (derivedTensorLeftUnitor _).hom.app ((tilde.functor R).mapDerivedCategory.obj X) :=
  (tilde.functor R).mapDerivedTensorComparison_left_unitality X

/-- The isomorphism `X~ ⊗ᴸ R[0]~ ≅ (X ⊗ᴸ R[0])~` is compatible with the right unitors, through the
identification of `R[0]~` with `𝒪_{Spec R}[0]`. -/
@[reassoc]
theorem tildeDerivedTensorIso_right_unitality (X : DerivedCategory (ModuleCat.{u} R)) :
    ((derivedTensor _).obj _).map (tilde.functor R).mapDerivedUnitIso.hom ≫
        ((tildeDerivedTensorIso R).hom.app X).app _ ≫
        (tilde.functor R).mapDerivedCategory.map ((derivedTensorRightUnitor _).hom.app X) =
      (derivedTensorRightUnitor _).hom.app ((tilde.functor R).mapDerivedCategory.obj X) :=
  (tilde.functor R).mapDerivedTensorComparison_right_unitality X

end TauCeti.AlgebraicGeometry
