/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup

/-!
# Integral classes with values in `ULift ℤ`

Integral Euler and Chern classes, such as `TauCeti.VectorBundleOrientation.eulerClass`, are formed
with singular chain coefficients and cochain values both `ULift ℤ`, and they are multiplied by the
cup product along the multiplication `ModuleCat.uliftTensorSelfIso ℤ` of `ULift ℤ`, as in the
Whitney product formula `TauCeti.VectorBundleOrientation.eulerClass_prod`. The integral cohomology
`TopCat.integralCohomology`, which pairs with fundamental classes, takes its cochain values in `ℤ`
instead, and is multiplied by the integral cup product `TopCat.integralCup`.

The two are identified by changing the cochain values along the isomorphism `ULift ℤ ≅ ℤ`
(`TopCat.singularCohomologyValueIso` for `TauCeti.integralCoeffIso`). This file shows that the
identification is multiplicative: it carries the cup product along the multiplication of
`ULift ℤ` to the integral cup product
(`TopCat.singularCohomologyValueMap_integralCoeffIso_hom_singularCup`) and the class of the
constant cocycle `1` to the unit class `TopCat.integralCohomologyOne`
(`TopCat.singularCohomologyValueMap_integralCoeffIso_hom_homologyπ_constSingularCocycle`).

Composed with `TopCat.integralCohomologyEquiv`, which carries the integral cup product to the cup
product with unit coefficients, products of classes with values in `ULift ℤ` can therefore be
computed in the cohomology ring with unit coefficients `TopCat.evenSingularCohomologyGCommRing`.

## Main results

* `TopCat.singularCohomologyValueMap_integralCoeffIso_hom_singularCup`: changing the cochain
  values along `ULift ℤ ≅ ℤ` carries the cup product along the multiplication of `ULift ℤ` to the
  integral cup product.
* `TopCat.singularCohomologyValueMap_integralCoeffIso_hom_homologyπ_constSingularCocycle`: it
  sends the class of the constant cocycle `1` to the unit class.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

-- Integral cup products need `ModuleCat ℤ` to be monoidal linear over `ℤ` for the `ℤ`-linear
-- structure found by instance search.
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopCat

variable (X : TopCat.{0})

/-- **Changing the values to `ℤ` is multiplicative.** Changing the cochain values along
`ULift ℤ ≅ ℤ` carries the cup product along the multiplication of `ULift ℤ`
(`ModuleCat.uliftTensorSelfIso`) to the integral cup product `TopCat.integralCup`. -/
theorem singularCohomologyValueMap_integralCoeffIso_hom_singularCup (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (b : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) q) :
    X.singularCohomologyValueMap ℤ integralCoeffIso.hom n
        (X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
          p q n h a b) =
      X.integralCup p q n h (X.singularCohomologyValueMap ℤ integralCoeffIso.hom p a)
        (X.singularCohomologyValueMap ℤ integralCoeffIso.hom q b) := by
  -- The diagonal `a ↦ 1 ⊗ a` of `ULift ℤ` is the diagonal `n ↦ n (1 ⊗ 1)` of the integral cup
  -- product, and the multiplication of `ULift ℤ` followed by `ULift ℤ ≅ ℤ` is the multiplication
  -- of `ℤ` after `ULift ℤ ≅ ℤ` on both factors.
  have hu : (ModuleCat.uliftTensorSelfIso ℤ).inv = integralCoeffComul := by
    ext n
    rw [ModuleCat.uliftTensorSelfIso_inv_apply, integralCoeffComul_apply, ← TensorProduct.tmul_smul]
    congr 1
    ext
    simp
  have hμ : (ModuleCat.uliftTensorSelfIso ℤ).hom ≫ integralCoeffIso.hom =
      ModuleCat.of ℤ (ULift.{0} ℤ) ◁ integralCoeffIso.hom ≫ integralCoeffIso.hom ▷
        ModuleCat.of ℤ ℤ ≫ integralCoeffMul :=
    ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ by
      simp only [ConcreteCategory.comp_apply]
      rw [ModuleCat.uliftTensorSelfIso_hom_tmul, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, integralCoeffMul_apply,
        integralCoeffIso_hom_apply, integralCoeffIso_hom_apply, integralCoeffIso_hom_apply]
  rw [homologyMap_linearYonedaObjMap_singularCup,
    integralCup_def, singularCup_homologyMap_linearYonedaObjMap_left,
    singularCup_homologyMap_linearYonedaObjMap_right, hu, hμ]

/-- **Changing the values to `ℤ` preserves the unit.** Changing the cochain values along
`ULift ℤ ≅ ℤ` sends the class of the constant cocycle `1` with values in `ULift ℤ` to the unit
class `1 ∈ H⁰(X; ℤ)` (`TopCat.integralCohomologyOne`). -/
theorem singularCohomologyValueMap_integralCoeffIso_hom_homologyπ_constSingularCocycle :
    X.singularCohomologyValueMap ℤ integralCoeffIso.hom 0
        ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ 0
          (X.constSingularCocycle ℤ (𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ))))) =
      X.integralCohomologyOne := by
  set one := (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ 0
      (X.constSingularCocycle ℤ (𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ))))
  -- The class `one` is a left unit for the cup product along the multiplication of `ULift ℤ`.
  have hone (b : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 0) :
      X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
        0 0 0 rfl one b = b := by
    refine X.singularCup_constSingularCocycle_left ℤ (η := integralCoeffIso.inv) ?_ ?_ rfl b
    · rw [id_whiskerRight, Category.comp_id]
      ext n
      rw [ModuleCat.uliftTensorSelfIso_inv_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, integralCoeffIso_inv_apply]
    · refine ModuleCat.MonoidalCategory.tensor_ext fun r b ↦ ?_
      simp only [ConcreteCategory.comp_apply]
      rw [ModuleCat.MonoidalCategory.whiskerRight_apply, integralCoeffIso_inv_apply,
        ModuleCat.uliftTensorSelfIso_hom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
      ext
      simp
  -- So its image is a left unit for the integral cup product, hence the unit class.
  obtain ⟨b, hb⟩ := ((X.singularCohomologyValueIso ℤ integralCoeffIso 0).toLinearEquiv).surjective
    X.integralCohomologyOne
  rw [Iso.toLinearEquiv_apply, singularCohomologyValueIso_hom] at hb
  rw [← X.integralCup_integralCohomologyOne_right 0
      (X.singularCohomologyValueMap ℤ integralCoeffIso.hom 0 one), ← hb,
    ← singularCohomologyValueMap_integralCoeffIso_hom_singularCup, hone]

end TopCat
