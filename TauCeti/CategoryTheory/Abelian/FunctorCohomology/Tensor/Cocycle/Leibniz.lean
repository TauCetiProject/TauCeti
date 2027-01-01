/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Cocycle.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff.Tensor

/-!
# The Leibniz rule for a cocycle class

If a product `μ` on `Λ` carries the tensor square of a 1-cocycle `D` on `Λ` to `D`, up to an
endomorphism `σ` of `Λ` on the second summand (in applications, the grade involution), the class
of `D` is a graded derivation of `μ` on external products, with the Koszul sign of
`TauCeti.FunctorCocycle.externalProduct_comp_tensor_snd`.

## Main results

* `TauCeti.FunctorCocycle.externalProduct_comp_extClass`: the Leibniz rule for the class of a
  cocycle.
* `TauCeti.FunctorCocycle.uliftCoeffTensorIso_inv_app_comp_whiskerRight_component`: raising the
  coefficients preserves the compatibility of a cocycle with a product.

## Provenance

Adapted from `New.Variety.HodgeTatePair.contractionPow_succ_cup`,
`New.Variety.HodgeTatePair.contractionPow_cup` and `New.Variety.hodgeTateMap_cup` in
`src/Lib/PadicComparison/HodgeTate/Map.lean`, and `New.Variety.Comparison.pull_cup`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory Abelian Limits TauCeti.Abelian

universe t w w' v u

namespace TauCeti.FunctorCocycle

variable {C : Type u} [Category.{v} C]

local notation "T" => objectwiseTensor C

/-- **Raising coefficients preserves the Leibniz rule of a cocycle.** If
`μ ≫ D = (D ⊗ Λ + σ ⊗ D) ≫ μ` at a morphism `f`, as in the hypothesis of
`externalProduct_comp_extClass`, then the same holds for the raised cocycle, product and
endomorphism. -/
theorem uliftCoeffTensorIso_inv_app_comp_whiskerRight_component
    {Λ : C ⥤ AddCommGrpCat.{w}} (D : FunctorCocycle Λ Λ) (μ : ((T).obj Λ).obj Λ ⟶ Λ) (σ : Λ ⟶ Λ)
    {c d : C} (f : c ⟶ d)
    (hD : μ.app c ≫ D.component f = (D.tensor D).component f ≫
      (biprod.fst ≫ μ + biprod.snd ≫ ((T).map σ).app Λ ≫ μ).app d) :
    ((Functor.uliftCoeffTensorIso.{w'} Λ Λ).inv ≫ (Functor.uliftCoeff.{w'} C).map μ).app c ≫
        (D.whiskerRight AddCommGrpCat.uliftFunctor.{w'}).component f =
      ((D.whiskerRight AddCommGrpCat.uliftFunctor.{w'}).tensor
          (D.whiskerRight AddCommGrpCat.uliftFunctor.{w'})).component f ≫
        (biprod.fst ≫ (Functor.uliftCoeffTensorIso.{w'} Λ Λ).inv ≫
            (Functor.uliftCoeff.{w'} C).map μ +
          biprod.snd ≫ ((T).map ((Functor.uliftCoeff.{w'} C).map σ)).app
              ((Functor.uliftCoeff.{w'} C).obj Λ) ≫
            (Functor.uliftCoeffTensorIso.{w'} Λ Λ).inv ≫
              (Functor.uliftCoeff.{w'} C).map μ).app d := by
  -- read the raised cocycle on `(Functor.uliftCoeff C).obj Λ`, which is `Λ ⋙ uliftFunctor` by
  -- definition, so that the lemmas on `tensor` apply to the projections in the statement
  let D' : FunctorCocycle ((Functor.uliftCoeff.{w'} C).obj Λ) ((Functor.uliftCoeff.{w'} C).obj Λ) :=
    D.whiskerRight AddCommGrpCat.uliftFunctor.{w'}
  have hD' : D'.component f = AddCommGrpCat.uliftFunctor.{w'}.map (D.component f) :=
    D.whiskerRight_component _ f
  change _ ≫ D'.component f = (D'.tensor D').component f ≫ _
  simp only [NatTrans.app_add, NatTrans.comp_app, Preadditive.comp_add,
    FunctorCocycle.tensor_component_comp_fst_assoc,
    FunctorCocycle.tensor_component_comp_snd_assoc] at hD ⊢
  have hσ := congrArg (fun g ↦ NatTrans.app g d)
    (Functor.uliftCoeffTensorIso_inv_naturality.{w'} σ (𝟙 Λ))
  simp only [CategoryTheory.Functor.map_id, NatTrans.comp_app, Category.id_comp] at hσ
  rw [Category.assoc, reassoc_of% hσ]
  simp only [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, hD', ← Functor.map_comp,
    hD, Functor.map_add, Preadditive.comp_add]
  simp only [Functor.map_comp, Functor.uliftCoeffTensorIso_inv_app_comp_map_mapHom_assoc]
  -- `((Functor.uliftCoeff C).obj Λ).map f` is `uliftFunctor.map (Λ.map f)`
  rfl

/-- **Leibniz rule for the class of a cocycle.** Let `D` be a 1-cocycle on `Λ`, `μ` a product
on `Λ` and `σ` an endomorphism of `Λ` with `μ ≫ D = (D ⊗ Λ + σ ⊗ D) ≫ μ` objectwise. Then the
class `κ` of `D` is a graded derivation of `μ` on external products:
`(x ∧ y) κ = (-1)^a (x σ) ∧ (y κ) + (x κ) ∧ y` for `x` of degree `a`. -/
theorem externalProduct_comp_extClass [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {Λ : C ⥤ AddCommGrpCat.{w}} [Λ.HasFlatValues] (D : FunctorCocycle Λ Λ)
    (μ : ((T).obj Λ).obj Λ ⟶ Λ) (σ : Λ ⟶ Λ)
    (hD : ∀ {c d : C} (f : c ⟶ d), μ.app c ≫ D.component f =
      (D.tensor D).component f ≫
        (biprod.fst ≫ μ + biprod.snd ≫ ((T).map σ).app Λ ≫ μ).app d)
    {M L : C ⥤ AddCommGrpCat.{w}} [M.HasFlatValues]
    {a : ℕ} (x : Ext.{t} M Λ a) (y : TotalExt.{t} L Λ) :
    TotalExt.comp (TotalExt.comp (TotalExt.externalProduct (DirectSum.of _ a x) y)
        (TotalExt.mk₀ μ)) (DirectSum.of _ 1 D.extClass) =
      (-1 : ℤ) ^ a •
        TotalExt.comp (TotalExt.externalProduct
          (TotalExt.comp (DirectSum.of _ a x) (TotalExt.mk₀ σ))
          (TotalExt.comp y (DirectSum.of _ 1 D.extClass)))
          (TotalExt.mk₀ μ) +
      TotalExt.comp (TotalExt.externalProduct
        (TotalExt.comp (DirectSum.of _ a x) (DirectSum.of _ 1 D.extClass)) y)
        (TotalExt.mk₀ μ) := by
  -- `μ` carries the tensor square of the cocycle to the cocycle
  have hsq := FunctorCocycle.totalExtClass_naturality (D.tensor D) D μ
    (biprod.fst ≫ μ + biprod.snd ≫ ((T).map σ).app Λ ≫ μ) hD
  -- stage 1: replace `μ · κ` by `κ ⊗ κ` followed by the sum of the two projections composed with
  -- `μ`, and distribute the external product over that sum
  rw [← FunctorCocycle.totalExtClass_def, TotalExt.comp_assoc, ← hsq, TotalExt.mk₀_add,
    map_add, map_add]
  -- stage 2: split each degree-zero class into its projection and the rest, then read the
  -- projections on external products (`externalProduct_comp_tensor_fst`, and
  -- `externalProduct_comp_tensor_snd` with its Koszul sign)
  simp only [← TotalExt.mk₀_comp_mk₀, ← TotalExt.comp_assoc]
  rw [FunctorCocycle.externalProduct_comp_tensor_fst,
    FunctorCocycle.externalProduct_comp_tensor_snd]
  -- stage 3: pull the sign out of the compositions and move `σ` into the left factor of the
  -- external product
  rw [map_zsmul, AddMonoidHom.smul_apply, map_zsmul, AddMonoidHom.smul_apply,
    ← TotalExt.externalProduct_comp_mk₀_left, add_comm]

end TauCeti.FunctorCocycle
