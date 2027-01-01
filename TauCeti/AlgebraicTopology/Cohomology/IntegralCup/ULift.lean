/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.Cup.DegreeTwo
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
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
(`TopCat.singularCohomologyValueMap_integralCoeffIso_hom_homologyπ_constSingularCocycle`). So
the class of the constant cocycle `1` is a right unit for the cup product along the
multiplication of `ULift ℤ` (`TopCat.singularCup_homologyπ_constSingularCocycle_right`).

Composed with `TopCat.integralCohomologyEquiv`, which carries the integral cup product to the cup
product with unit coefficients, this gives the equivalence `TopCat.uliftIntegralCohomologyEquiv`
reading classes with values in `ULift ℤ` in unit coefficients. It carries the cup product along
the multiplication of `ULift ℤ` to the cup product along the left unitor
(`TopCat.uliftIntegralCohomologyEquiv_singularCup`) and the class of the constant cocycle `1` to
the unit class (`TopCat.uliftIntegralCohomologyEquiv_homologyπ_constSingularCocycle`), so products
of classes with values in `ULift ℤ` can be computed in the cohomology ring with unit coefficients
`TopCat.evenSingularCohomologyGCommRing`.

## Main definitions

* `TopCat.uliftIntegralCohomologyEquiv`: classes with values in `ULift ℤ` read in unit
  coefficients.
* `TopCat.uliftIntCohomologyIso`: cohomology with coefficients `ULift ℤ` is cohomology with
  coefficients `ℤ`. Its inverse changes the chain coefficients and then the cochain values
  (`TopCat.uliftIntCohomologyIso_inv`); it is natural in the space
  (`TopCat.uliftIntCohomologyIso_naturality`) and preserves the pairing with homology
  (`TopCat.singularKronecker_uliftIntCohomologyIso_hom`).

## Main results

* `TopCat.singularCohomologyValueMap_integralCoeffIso_hom_singularCup`: changing the cochain
  values along `ULift ℤ ≅ ℤ` carries the cup product along the multiplication of `ULift ℤ` to the
  integral cup product.
* `TopCat.singularCohomologyValueMap_integralCoeffIso_hom_homologyπ_constSingularCocycle`: it
  sends the class of the constant cocycle `1` to the unit class.
* `TopCat.singularCup_homologyπ_constSingularCocycle_right`: the class of the constant cocycle
  `1` is a right unit for the cup product along the multiplication of `ULift ℤ`.
* `TopCat.uliftIntegralCohomologyEquiv_singularCup`,
  `TopCat.uliftIntegralCohomologyEquiv_homologyπ_constSingularCocycle`: reading in unit
  coefficients is multiplicative and preserves the unit.
* `TopCat.uliftIntegralCohomologyEquiv_degreeTwoCupMultilinear_const`: the iterated cup product of
  `r + 1` equal classes of degree two, read in unit coefficients, is the cup power.
* `TopCat.uliftIntegralCohomologyEquiv_naturality`: reading in unit coefficients commutes with the
  maps induced by continuous maps.
* `TopCat.singularKronecker_uliftIntegralCohomologyEquiv`: reading in unit coefficients does not
  change the Kronecker pairings.
* `TopCat.uliftIntegralCohomologyEquiv_mem_range_singularCohomologyMap_iff`: a class is pulled
  back along a continuous map exactly when its reading in unit coefficients is.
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
  -- product (`uliftTensorSelfIso_inv_eq_integralCoeffComul`), and the multiplication of `ULift ℤ`
  -- followed by `ULift ℤ ≅ ℤ` is the multiplication of `ℤ` after `ULift ℤ ≅ ℤ` on both factors.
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
    singularCup_homologyMap_linearYonedaObjMap_right,
    uliftTensorSelfIso_inv_eq_integralCoeffComul, hμ]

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

/-- **The class of the constant cocycle `1` is a right unit.** For the cup product along the
multiplication of `ULift ℤ` (`ModuleCat.uliftTensorSelfIso`), `a ⌣ 1 = a` for every class `a` with
values in `ULift ℤ`. -/
@[simp]
theorem singularCup_homologyπ_constSingularCocycle_right (p : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p) :
    X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
        p 0 p (add_zero p) a
        ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ 0
          (X.constSingularCocycle ℤ (𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ))))) = a := by
  -- Changing the values to `ℤ` is injective, and carries the product to `a ⌣ 1` in integral
  -- cohomology.
  refine (X.singularCohomologyValueIso ℤ integralCoeffIso p).toLinearEquiv.injective ?_
  rw [Iso.toLinearEquiv_apply, singularCohomologyValueIso_hom,
    singularCohomologyValueMap_integralCoeffIso_hom_singularCup,
    singularCohomologyValueMap_integralCoeffIso_hom_homologyπ_constSingularCocycle,
    integralCup_integralCohomologyOne_right, Iso.toLinearEquiv_apply,
    singularCohomologyValueIso_hom]

/-- **Classes with values in `ULift ℤ` in unit coefficients.** The cohomology with chain
coefficients and cochain values `ULift ℤ`, in which Euler and Chern classes are formed, is the
cohomology with chain coefficients and cochain values the unit object `ℤ` of `ModuleCat ℤ`: change
the cochain values along `ULift ℤ ≅ ℤ` (`TopCat.singularCohomologyValueIso`), then apply
`TopCat.integralCohomologyEquiv`. -/
-- The codomain is the codomain of `TopCat.integralCohomologyEquiv`, taken with the `ℤ`-linear
-- structure `ModuleCat.instLinear` of a category of modules, which the cohomology ring
-- `TopCat.evenSingularCohomologyGCommRing` uses; instance search would find the structure
-- `Linear.preadditiveIntLinear` of a preadditive category, which the domain carries.
def uliftIntegralCohomologyEquiv (n : ℕ) :
    X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≃ₗ[ℤ]
      @TopCat.singularCohomology _ _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) ℤ _ ModuleCat.instLinear
        (𝟙_ (ModuleCat.{0} ℤ)) X n :=
  (X.singularCohomologyValueIso ℤ integralCoeffIso n).toLinearEquiv ≪≫ₗ
    X.integralCohomologyEquiv n

/-- `TopCat.uliftIntegralCohomologyEquiv` changes the cochain values along `ULift ℤ ≅ ℤ` and then
applies `TopCat.integralCohomologyEquiv`. -/
theorem uliftIntegralCohomologyEquiv_apply (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    X.uliftIntegralCohomologyEquiv n a =
      X.integralCohomologyEquiv n (X.singularCohomologyValueMap ℤ integralCoeffIso.hom n a) := by
  rw [uliftIntegralCohomologyEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    singularCohomologyValueIso_hom]

/-- **Reading in unit coefficients preserves the unit.** `TopCat.uliftIntegralCohomologyEquiv`
sends the class of the constant cocycle `1` with values in `ULift ℤ` to the unit class
`TopCat.singularCohomologyZeroOne`. -/
@[simp]
theorem uliftIntegralCohomologyEquiv_homologyπ_constSingularCocycle :
    X.uliftIntegralCohomologyEquiv 0
        ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ 0
          (X.constSingularCocycle ℤ (𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ))))) =
      X.singularCohomologyZeroOne := by
  rw [uliftIntegralCohomologyEquiv_apply,
    singularCohomologyValueMap_integralCoeffIso_hom_homologyπ_constSingularCocycle,
    integralCohomologyEquiv_integralCohomologyOne]

/-- **Reading in unit coefficients is multiplicative.** `TopCat.uliftIntegralCohomologyEquiv`
carries the cup product along the multiplication of `ULift ℤ` (`ModuleCat.uliftTensorSelfIso`) to
the cup product along the inverse left unitor and the left unitor of `ℤ`, the product of the
cohomology ring `TopCat.evenSingularCohomologyGCommRing`. -/
theorem uliftIntegralCohomologyEquiv_singularCup (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (b : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) q) :
    X.uliftIntegralCohomologyEquiv n
        (X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
          p q n h a b) =
      -- the cup product with unit coefficients, taken with the `ℤ`-linear structure
      -- `ModuleCat.instLinear` of the codomain
      @TopCat.singularCup _ _ _ _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))
        (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))
        (𝟙_ (ModuleCat.{0} ℤ)) X ℤ _ ModuleCat.instLinear _
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom p q n h
        (X.uliftIntegralCohomologyEquiv p a) (X.uliftIntegralCohomologyEquiv q b) := by
  rw [uliftIntegralCohomologyEquiv_apply, uliftIntegralCohomologyEquiv_apply,
    uliftIntegralCohomologyEquiv_apply, singularCohomologyValueMap_integralCoeffIso_hom_singularCup,
    integralCohomologyEquiv_integralCup]

/-- **Iterated cup products of one class, read in unit coefficients.** The iterated cup product
`TopCat.degreeTwoCupMultilinear` of `r + 1` equal classes `c` of degree two is, read in unit
coefficients, the cup power `cʳ⁺¹`. -/
theorem uliftIntegralCohomologyEquiv_degreeTwoCupMultilinear_const
    (c : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (r : ℕ) :
    X.uliftIntegralCohomologyEquiv (2 * r + 2) (X.degreeTwoCupMultilinear r fun _ ↦ c) =
      singularCohomologyPow (k := ℤ) (X.uliftIntegralCohomologyEquiv 2 c) (r + 1)
        (by omega : (r + 1) * 2 = 2 * r + 2) := by
  induction r with
  | zero =>
    rw [degreeTwoCupMultilinear_zero_apply]
    exact (singularCohomologyPow_one (k := ℤ) _).symm
  | succ r ih =>
    have htail : Fin.tail (fun _ : Fin (r + 2) ↦ c) = fun _ ↦ c := rfl
    rw [degreeTwoCupMultilinear_succ_apply, uliftIntegralCohomologyEquiv_singularCup, htail, ih]
    exact singularCup_singularCohomologyPow (k := ℤ) _ (r + 1) (by omega) _

/-- **Naturality of reading in unit coefficients.** `TopCat.uliftIntegralCohomologyEquiv` commutes
with the maps induced by continuous maps. -/
theorem uliftIntegralCohomologyEquiv_naturality {Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (a : Y.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    X.uliftIntegralCohomologyEquiv n (TopCat.singularCohomologyMap f n a) =
      -- the pullback with unit coefficients, taken with the `ℤ`-linear structure
      -- `ModuleCat.instLinear` of the codomain
      @TopCat.singularCohomologyMap _ _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) ℤ _ ModuleCat.instLinear
        (𝟙_ (ModuleCat.{0} ℤ)) X Y f n (Y.uliftIntegralCohomologyEquiv n a) := by
  rw [uliftIntegralCohomologyEquiv_apply, uliftIntegralCohomologyEquiv_apply,
    singularCohomologyValueMap_singularCohomologyMap_apply, integralCohomologyEquiv_naturality]

/-- **Kronecker pairings of a class read in unit coefficients.** The pairing of a class
`a ∈ Hⁿ(X; ℤ)` with values in `ULift ℤ`, read in unit coefficients
(`TopCat.uliftIntegralCohomologyEquiv`), with a homology class `y`, read with chain coefficients
`ℤ` (`TauCeti.uliftIntHomologyIso`), is the pairing of `a` with `y`, read in `ℤ`. -/
theorem singularKronecker_uliftIntegralCohomologyEquiv (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (y : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    -- the pairing with unit coefficients, taken with the `ℤ`-linear structure
    -- `ModuleCat.instLinear` of the codomain of `TopCat.uliftIntegralCohomologyEquiv`
    (letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear;
      X.singularKronecker ℤ n (X.uliftIntegralCohomologyEquiv n a)).hom
        ((uliftIntHomologyIso X n).hom.hom y) =
      ((X.singularKronecker ℤ n a).hom y).down := by
  -- The two changes of chain coefficients `ULift ℤ ≅ ℤ` are mutually inverse.
  have h := congrArg (fun φ ↦ (φ.app X).hom y)
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).map_comp uliftIntIso.hom
      integralCoeffIso.inv)
  simp only [uliftIntIso_hom_eq_integralCoeffIso_hom, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply,
    NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [uliftIntegralCohomologyEquiv_apply, singularKronecker_integralCohomologyEquiv,
    singularKronecker_coefficient_naturality, uliftIntHomologyIso_hom,
    uliftIntIso_hom_eq_integralCoeffIso_hom]
  -- Both sides apply the Kronecker map of `a`, and then `ULift ℤ ≅ ℤ`; on the left the composites
  -- are applied by definition, as `rw` cannot see the source of `uliftIntHomologyIso` as the value
  -- of the singular homology functor.
  exact (congrArg (fun z ↦ integralCoeffIso.hom.hom ((X.singularKronecker ℤ n a).hom z))
    h.symm).trans (integralCoeffIso_hom_apply _)

/-- **Pulled-back classes read in unit coefficients.** A class `a` with values in `ULift ℤ` is in
the image of the map induced by a continuous map `f : X ⟶ Y` exactly when its reading in unit
coefficients is in the image of the map that `f` induces there. -/
theorem uliftIntegralCohomologyEquiv_mem_range_singularCohomologyMap_iff {Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    X.uliftIntegralCohomologyEquiv n a ∈ LinearMap.range
        -- the pullback with unit coefficients, taken with the `ℤ`-linear structure
        -- `ModuleCat.instLinear` of the codomain of `TopCat.uliftIntegralCohomologyEquiv`
        (@TopCat.singularCohomologyMap _ _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) ℤ _ ModuleCat.instLinear
          (𝟙_ (ModuleCat.{0} ℤ)) X Y f n).hom ↔
      a ∈ LinearMap.range (TopCat.singularCohomologyMap f n).hom := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(Y.uliftIntegralCohomologyEquiv n).symm c,
      (X.uliftIntegralCohomologyEquiv n).injective ?_⟩
    rw [← hc, ← LinearEquiv.apply_symm_apply (Y.uliftIntegralCohomologyEquiv n) c,
      ← uliftIntegralCohomologyEquiv_naturality, LinearEquiv.symm_apply_apply]
  · rintro ⟨c, rfl⟩
    exact ⟨Y.uliftIntegralCohomologyEquiv n c,
      (uliftIntegralCohomologyEquiv_naturality X f n c).symm⟩

/-- **Cohomology with coefficients `ULift ℤ` is cohomology with coefficients `ℤ`.** Change both the
chain coefficients and the cochain values along `TauCeti.integralCoeffIso`, as
`TauCeti.uliftIntHomologyIso` changes the coefficients of homology. The cohomology with
coefficients `ℤ`, unlike its reading `TopCat.uliftIntegralCohomologyEquiv` in unit coefficients,
is taken with the `ℤ`-linear structure found by instance search, as the transition classes of
circle bundles are. -/
def uliftIntCohomologyIso (n : ℕ) :
    X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≅
      X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n :=
  (X.singularCohomologyChainCoefficientIso ℤ (ModuleCat.of ℤ ℤ) integralCoeffIso n ≪≫
    X.singularCohomologyValueIso ℤ integralCoeffIso.symm n).symm

/-- The inverse of `TopCat.uliftIntCohomologyIso` changes the chain coefficients along
`TauCeti.integralCoeffIso` and then the cochain values along its inverse. -/
theorem uliftIntCohomologyIso_inv (n : ℕ) :
    (X.uliftIntCohomologyIso n).inv =
      X.singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) integralCoeffIso.hom n ≫
        X.singularCohomologyValueMap ℤ integralCoeffIso.inv n := by
  simp only [uliftIntCohomologyIso, Iso.symm_inv, Iso.trans_hom,
    TopCat.singularCohomologyChainCoefficientIso_hom, TopCat.singularCohomologyValueIso_hom,
    Iso.symm_hom]

/-- **Naturality of the inverse of `TopCat.uliftIntCohomologyIso`**: changing the coefficients from
`ℤ` to `ULift ℤ` commutes with the maps induced by continuous maps. -/
@[reassoc]
theorem uliftIntCohomologyIso_inv_naturality {Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    TopCat.singularCohomologyMap f n ≫ (X.uliftIntCohomologyIso n).inv =
      (Y.uliftIntCohomologyIso n).inv ≫ TopCat.singularCohomologyMap f n := by
  rw [uliftIntCohomologyIso_inv, uliftIntCohomologyIso_inv,
    TopCat.singularCohomologyChainCoefficientMap_naturality_assoc,
    TopCat.singularCohomologyValueMap_naturality, Category.assoc]

/-- **Naturality of `TopCat.uliftIntCohomologyIso`**: changing the coefficients from `ULift ℤ` to
`ℤ` commutes with the maps induced by continuous maps. -/
@[reassoc]
theorem uliftIntCohomologyIso_naturality {Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    TopCat.singularCohomologyMap f n ≫ (X.uliftIntCohomologyIso n).hom =
      (Y.uliftIntCohomologyIso n).hom ≫ TopCat.singularCohomologyMap f n := by
  rw [← cancel_epi (Y.uliftIntCohomologyIso n).inv, Iso.inv_hom_id_assoc,
    ← uliftIntCohomologyIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Kronecker pairings through `TopCat.uliftIntCohomologyIso`**: evaluating the image of a class
`a` with values in `ULift ℤ` on the reading of `z ∈ Hₙ(X; ULift ℤ)` in `Hₙ(X; ℤ)`
(`TauCeti.uliftIntHomologyIso`) is evaluating `a` on `z`. -/
theorem singularKronecker_uliftIntCohomologyIso_hom (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    (X.singularKronecker ℤ n ((X.uliftIntCohomologyIso n).hom a)).hom
        ((uliftIntHomologyIso X n).hom.hom z) =
      ((X.singularKronecker ℤ n a).hom z).down := by
  obtain ⟨b, rfl⟩ : ∃ b, (X.uliftIntCohomologyIso n).inv b = a :=
    ⟨(X.uliftIntCohomologyIso n).hom a, Iso.hom_inv_id_apply _ a⟩
  rw [Iso.inv_hom_id_apply, uliftIntCohomologyIso_inv, ConcreteCategory.comp_apply,
    uliftIntHomologyIso_hom, uliftIntIso_hom_eq_integralCoeffIso_hom]
  -- Change the cochain values back (`TopCat.singularCohomologyValueMap` unfolds to the map of
  -- cohomology in `hv`), then the chain coefficients (`hc`).
  have hv := singularKronecker_coefficient_naturality (k := ℤ) X integralCoeffIso.inv n
    (X.singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) integralCoeffIso.hom n b)
  have hc := singularKronecker_singularCohomologyChainCoefficientMap X ℤ integralCoeffIso.hom n b
  have h := congrArg (fun g ↦ (g.hom z).down) (hv.trans (congrArg (· ≫ integralCoeffIso.inv) hc))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact (congrArg ULift.down (integralCoeffIso_inv_apply _)).symm.trans h.symm

end TopCat
