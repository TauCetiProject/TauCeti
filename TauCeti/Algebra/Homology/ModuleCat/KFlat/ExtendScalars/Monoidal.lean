/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.ExtendScalars.Comp
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Braided
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars

/-!
# Derived extension of scalars is a symmetric monoidal functor

Let `f : R →+* S` be a homomorphism of commutative rings. Derived extension of scalars
`- ⊗ᴸ_R S : D(R) ⥤ D(S)` commutes with derived tensor products and sends `R` to `S`. This file shows
that these comparisons make it a braided monoidal functor between the symmetric monoidal categories
`D(R)` and `D(S)`, although extension of scalars is not exact. This is
`CategoryTheory.Functor.leftDerivedBraided` for the braided functor `ModuleCat.extendScalars f`,
which preserves K-flat complexes.

## Main results

* `TauCeti.derivedExtendScalarsBraided`: derived extension of scalars is braided monoidal.
* `TauCeti.derivedExtendScalars_ε`, `TauCeti.derivedExtendScalars_μ`: its unit comparison is the
  isomorphism `R ⊗ᴸ_R S ≅ S`, and its tensorator is the comparison of derived tensor products
  `CategoryTheory.Functor.leftDerivedTensorComparison`.
* `TauCeti.isMonoidal_derivedExtendScalarsId_hom`,
  `TauCeti.isMonoidal_derivedExtendScalarsComp_hom`: the isomorphisms `M ⊗ᴸ_R R ≅ M` and
  `M ⊗ᴸ_R T ≅ (M ⊗ᴸ_R S) ⊗ᴸ_S T` are monoidal.

## References

* [Stacks Project, Section 15.60](https://stacks.math.columbia.edu/tag/06XY).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor MonoidalCategory HomologicalComplex CochainComplex

universe w₁ w₂ w₃ u

namespace TauCeti

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
  [HasDerivedCategory.{w₁} (ModuleCat.{u} R)] [HasDerivedCategory.{w₂} (ModuleCat.{u} S)]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} T)]

/-- **Derived extension of scalars is a braided monoidal functor** between the symmetric monoidal
derived categories of modules. -/
instance derivedExtendScalarsBraided : (derivedExtendScalars.{u, w₁, w₂} f).Braided :=
  leftDerivedBraided _ (derivedExtendScalarsCounit f) (fun _ _ ↦ inferInstance)
    fun _ _ ↦ inferInstance

/-- The unit comparison of derived extension of scalars is the inverse of the isomorphism
`R ⊗ᴸ_R S ≅ S` in degree `0`. -/
@[simp]
theorem derivedExtendScalars_ε :
    LaxMonoidal.ε (derivedExtendScalars.{u, w₁, w₂} f) = (f.derivedExtendScalarsUnitIso 0).inv := by
  refine (leftDerivedBraided_ε ..).trans ?_
  -- The unit complex is the single complex of the unit, by definition.
  have h : ((derivedExtendScalars f).leftDerivedUnitIso
      (derivedExtendScalarsCounit.{u, w₁, w₂} f) inferInstance).hom ≫
        (derivedExtendScalarsCounit f).app ((single _ (.up ℤ) 0).obj (.of R R)) =
      DerivedCategory.Q.map (ModuleCat.extendScalars f).mapCochainUnitIso.hom :=
    leftDerivedUnitIso_hom_comp_app ..
  have e : (ModuleCat.extendScalars f).mapCochainUnitIso.hom ≫
      (singleMapHomologicalComplex (ModuleCat.extendScalars f) (.up ℤ) 0).hom.app (.of R R) =
        (single _ (.up ℤ) 0).map (LaxMonoidal.ε (ModuleCat.extendScalars f)) := by
    -- The unit of `ModuleCat R` is `.of R R`, by definition.
    change _ ≫ (singleMapHomologicalComplex _ (.up ℤ) 0).hom.app (𝟙_ (ModuleCat R)) = _
    simp [mapCochainUnitIso_hom]
  have h' : DerivedCategory.Q.map (ModuleCat.extendScalars f).mapCochainUnitIso.hom ≫
      DerivedCategory.Q.map ((singleMapHomologicalComplex (ModuleCat.extendScalars f)
        (.up ℤ) 0).hom.app (.of R R)) =
      (DerivedCategory.singleFunctor _ 0).map (LaxMonoidal.ε (ModuleCat.extendScalars f)) := by
    rw [← Functor.map_comp, e, DerivedCategory.Q_map_single_map]
  rw [← Iso.comp_hom_eq_id, f.derivedExtendScalarsUnitIso_hom,
    f.derivedExtendScalarsSingleHom_app, DerivedCategory.singleFunctorIsoCompQ_hom_app,
    DerivedCategory.singleFunctorIsoCompQ_inv_app]
  dsimp
  simp only [CategoryTheory.Functor.map_id, Category.assoc, Category.id_comp, Category.comp_id]
  rw [reassoc_of% h, reassoc_of% h', ← Functor.map_comp]
  simp

/-- Under the identification `TauCeti.derivedTensorIsoCurriedTensor` of the derived tensor product
with the tensor product of the derived category, the tensorator of derived extension of scalars is
the comparison `CategoryTheory.Functor.leftDerivedTensorComparison`. -/
@[reassoc]
theorem derivedExtendScalars_μ (X Y : DerivedCategory (ModuleCat.{u} R)) :
    ((derivedTensorIsoCurriedTensor (ModuleCat.{u} S)).hom.app
          ((derivedExtendScalars.{u, w₁, w₂} f).obj X)).app ((derivedExtendScalars f).obj Y) ≫
        LaxMonoidal.μ (derivedExtendScalars f) X Y =
      (((derivedExtendScalars f).leftDerivedTensorComparison (derivedExtendScalarsCounit f)
          (ModuleCat.extendScalars f).mapCochainTensorCurriedIso.hom
          fun _ _ ↦ inferInstance).app X).app Y ≫
        (derivedExtendScalars f).map
          (((derivedTensorIsoCurriedTensor (ModuleCat.{u} R)).hom.app X).app Y) :=
  leftDerivedBraided_μ ..

/-- The transitivity isomorphism `M ⊗ᴸ_R T ≅ (M ⊗ᴸ_R S) ⊗ᴸ_S T` of derived extension of scalars is
monoidal. -/
instance isMonoidal_derivedExtendScalarsComp_hom :
    NatTrans.IsMonoidal (derivedExtendScalarsComp.{w₁, w₂, w₃} f g).hom :=
  isMonoidal_leftDerivedBraided_comp _ _ _ _ _ _ _ _ _ _ _ _
    (ModuleCat.extendScalarsComp f g).symm _ fun P _ ↦ derivedExtendScalarsComp_hom_app_Q_comp f g P

/-- The isomorphism `M ⊗ᴸ_R R ≅ M` is monoidal. -/
instance isMonoidal_derivedExtendScalarsId_hom :
    NatTrans.IsMonoidal (derivedExtendScalarsId.{w₁} R).hom :=
  have : NatTrans.IsMonoidal (ModuleCat.extendScalarsId R).hom := by
    rw [← ModuleCat.extendScalarsId'_rfl]
    infer_instance
  isMonoidal_leftDerivedBraided_toId _ _ _ _ (ModuleCat.extendScalarsId R).hom _
    fun P _ ↦ derivedExtendScalarsId_hom_app_Q R P

end TauCeti
