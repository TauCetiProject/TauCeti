/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison

/-!
# Base change and coefficient-isomorphism transport for `Ext` comparison maps

This file proves transport principles for `IsExtComparisonBijective` used in passing from
mod-`p`/almost coefficients to completed period coefficients:

* `CategoryTheory.Functor.isExtComparisonBijective_iff_of_coeff_iso`: bijectivity of `Ext`
  comparison maps is invariant under compatible natural isomorphisms of coefficient functors.
* `CategoryTheory.Functor.extComparisonLinearMap_comp_extBaseChange` and
  `CategoryTheory.Functor.IsExtComparisonBijective.tensorLeft`: `extComparisonLinearMap` commutes
  with `extBaseChange`, so comparison bijectivity passes to `M ⊗[S] -` whenever `extBaseChange M`
  is bijective on source and target.
* `CategoryTheory.Functor.tensorLeftIsoOfCompEqSmul` and
  `CategoryTheory.Functor.IsExtComparisonBijective.tensorLeft_of_comp_eq_smul_id`: if `u : P ⟶ B`
  admits componentwise maps `v b` composing with `u.app b` to `τ • 𝟙` in both orders, then after
  any `S`-linear endofunctor `Q` and base change to an `S`-algebra `K` in which `τ` is a unit,
  `u` becomes a natural isomorphism, transporting `Ext` comparison bijectivity from `P ⋙ Q` to
  `B ⋙ Q ⋙ tensorLeft (ModuleCat.of S K)`.

## References

* `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean`
  (`New.Variety.nonempty_completion_wittOfMaxIdeal_iso`,
  `New.Variety.CoeffCompBijective.periodAlg_of_almostCoeff`).
-/

public section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory TensorProduct
open TauCeti.Abelian

namespace CategoryTheory.Functor

universe t t' u u' v v' w uD vD

section

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}} {φ : C' ⥤ C}

/-- Bijectivity of `Ext` comparison maps is invariant under compatible natural isomorphisms of
the coefficient functors. -/
theorem isExtComparisonBijective_iff_of_coeff_iso
    {F G : C ⥤ AddCommGrpCat.{w}} {F' G' : C' ⥤ AddCommGrpCat.{w}}
    {β : φ ⋙ F ⟶ F'} {β' : φ ⋙ G ⟶ G'} {α : N' ⟶ φ ⋙ N}
    (γ : F ≅ G) (γ' : F' ≅ G') (hcomm : β ≫ γ'.hom = φ.whiskerLeft γ.hom ≫ β') :
    IsExtComparisonBijective.{t, t'} φ β α ↔ IsExtComparisonBijective.{t, t'} φ β' α := by
  have hpost (n : ℕ) :
      Function.Bijective (fun x : Ext.{t} N F n ↦ x.comp (Ext.mk₀ γ.hom) (add_zero n)) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y ↦ y.comp (Ext.mk₀ γ.inv) (add_zero n), fun x ↦ ?_, fun y ↦ ?_⟩ <;>
    · dsimp only; rw [Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero n), Ext.mk₀_comp_mk₀]; simp
  have hpost' (n : ℕ) :
      Function.Bijective (fun x : Ext.{t'} N' F' n ↦ x.comp (Ext.mk₀ γ'.hom) (add_zero n)) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y ↦ y.comp (Ext.mk₀ γ'.inv) (add_zero n), fun x ↦ ?_, fun y ↦ ?_⟩ <;>
    · dsimp only; rw [Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero n), Ext.mk₀_comp_mk₀]; simp
  rw [isExtComparisonBijective_iff, isExtComparisonBijective_iff]
  refine forall_congr' fun n ↦ ?_
  have hsq : (fun x : Ext.{t'} N' F' n ↦ x.comp (Ext.mk₀ γ'.hom) (add_zero n)) ∘
      extComparison.{t, t'} φ β α n =
      extComparison.{t, t'} φ β' α n ∘
        (fun x : Ext.{t} N F n ↦ x.comp (Ext.mk₀ γ.hom) (add_zero n)) :=
    funext fun x ↦ (extComparison_comp_mk₀ φ hcomm.symm α x).symm
  rw [← (hpost' n).of_comp_iff', hsq, (hpost n).of_comp_iff]

/-- `extComparisonLinearMap` commutes with the base-change map `extBaseChange`. -/
theorem extComparisonLinearMap_comp_extBaseChange
    {S : Type w} [CommRing S] (M : Type w) [AddCommGroup M] [Module S M]
    {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N) (n : ℕ) :
    (extComparisonLinearMap.{t, t'}
        ((Functor.associator φ Φ (MonoidalCategory.tensorLeft (ModuleCat.of S M))).inv ≫
          whiskerRight β (MonoidalCategory.tensorLeft (ModuleCat.of S M))) α n).comp
        (extBaseChange.{t} M N Φ n) =
      (extBaseChange.{t'} M N' Φ' n).comp
        (LinearMap.lTensor M (extComparisonLinearMap.{t, t'} β α n)) := by
  refine TensorProduct.ext' fun m x ↦ (ExtWithAction.toExt _).injective ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, extComparisonLinearMap_apply,
    extBaseChange_tmul]
  exact extComparison_comp_mk₀ φ
    (by
      ext c y
      simpa [-LinearMap.lTensor_tmul, ModuleCat.hom_whiskerLeft] using
        LinearMap.lTensor_tmul M (β.app c).hom m y)
    α (ExtWithAction.toExt _ x)

/-- If the `Ext` comparison map for `β` is bijective and `extBaseChange M` is bijective on source
and target, then the `Ext` comparison map for `M ⊗[S] β` is bijective. -/
theorem IsExtComparisonBijective.tensorLeft
    {S : Type w} [CommRing S] (M : Type w) [AddCommGroup M] [Module S M]
    {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    {β : φ ⋙ Φ ⟶ Φ'} {α : N' ⟶ φ ⋙ N}
    (hβ : IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap β) α)
    (hN : ∀ n, Function.Bijective (extBaseChange.{t} M N Φ n))
    (hN' : ∀ n, Function.Bijective (extBaseChange.{t'} M N' Φ' n)) :
    IsExtComparisonBijective.{t, t'} φ
      (moduleCoeffMap
        ((Functor.associator φ Φ (MonoidalCategory.tensorLeft (ModuleCat.of S M))).inv ≫
          whiskerRight β (MonoidalCategory.tensorLeft (ModuleCat.of S M)))) α := by
  rw [isExtComparisonBijective_iff]
  intro n
  have hlin : Function.Bijective (extComparisonLinearMap.{t, t'} β α n) := by
    have hcomp : (ExtWithAction.toExt (moduleScalarAction Φ')) ∘
        extComparisonLinearMap.{t, t'} β α n =
        extComparison.{t, t'} φ (moduleCoeffMap β) α n ∘
          (ExtWithAction.toExt (moduleScalarAction Φ)) :=
      funext fun x ↦ extComparisonLinearMap_apply β α n x
    exact ((ExtWithAction.toExt _).bijective.of_comp_iff' _).mp
      (hcomp.symm ▸ (hβ.bijective n).comp (ExtWithAction.toExt _).bijective)
  have hten : Function.Bijective (LinearMap.lTensor M (extComparisonLinearMap.{t, t'} β α n)) :=
    ((LinearEquiv.ofBijective _ hlin).lTensor M).bijective
  have hsq : Function.Bijective
      (extComparisonLinearMap.{t, t'}
        ((Functor.associator φ Φ (MonoidalCategory.tensorLeft (ModuleCat.of S M))).inv ≫
          whiskerRight β (MonoidalCategory.tensorLeft (ModuleCat.of S M))) α n) := by
    have heq := congrArg DFunLike.coe (extComparisonLinearMap_comp_extBaseChange.{t, t'} M β α n)
    simp only [LinearMap.coe_comp] at heq
    exact ((hN n).of_comp_iff _).mp (heq.symm ▸ (hN' n).comp hten)
  have hcomp' : (ExtWithAction.toExt _) ∘
      extComparisonLinearMap.{t, t'}
        ((Functor.associator φ Φ (MonoidalCategory.tensorLeft (ModuleCat.of S M))).inv ≫
          whiskerRight β (MonoidalCategory.tensorLeft (ModuleCat.of S M))) α n =
      extComparison.{t, t'} φ
        (moduleCoeffMap
          ((Functor.associator φ Φ (MonoidalCategory.tensorLeft (ModuleCat.of S M))).inv ≫
            whiskerRight β (MonoidalCategory.tensorLeft (ModuleCat.of S M)))) α n ∘
        (ExtWithAction.toExt _) :=
    funext fun x ↦ extComparisonLinearMap_apply _ α n x
  exact ((ExtWithAction.toExt _).bijective.of_comp_iff _).mp
    (hcomp' ▸ (ExtWithAction.toExt _).bijective.comp hsq)

end

/-- If `u : P ⟶ B` admits componentwise maps `v b` composing with `u.app b` to `τ • 𝟙` in both
orders, then after any `S`-linear endofunctor `Q` and base change `K ⊗[S] -` to an `S`-algebra
`K` in which `τ` is a unit, `u` becomes a natural isomorphism. -/
noncomputable def tensorLeftIsoOfCompEqSmul
    {D : Type uD} [Category.{vD} D] {S K : Type w} [CommRing S] [CommRing K] [Algebra S K]
    {τ : S} (hτ : IsUnit (algebraMap S K τ))
    (Q : ModuleCat.{w} S ⥤ ModuleCat.{w} S) [Q.Linear S]
    {P B : D ⥤ ModuleCat.{w} S} (u : P ⟶ B) (v : ∀ b : D, B.obj b ⟶ P.obj b)
    (huv : ∀ b : D, u.app b ≫ v b = τ • 𝟙 (P.obj b))
    (hvu : ∀ b : D, v b ≫ u.app b = τ • 𝟙 (B.obj b)) :
    P ⋙ Q ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K) ≅
      B ⋙ Q ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K) := by
  let G := Q ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K)
  let sInv : ModuleCat.of S K ⟶ ModuleCat.of S K :=
    ModuleCat.ofHom (LinearMap.mulLeft S (hτ.unit⁻¹ : Kˣ).val)
  have hcancel (M : ModuleCat.{w} S) :
      (τ • 𝟙 ((MonoidalCategory.tensorLeft (ModuleCat.of S K)).obj M)) ≫ (sInv ▷ M) =
        𝟙 ((MonoidalCategory.tensorLeft (ModuleCat.of S K)).obj M) := by
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun k m ↦ ?_
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul, ModuleCat.hom_id,
      LinearMap.smul_apply, LinearMap.id_apply, ModuleCat.hom_whiskerRight,
      TensorProduct.smul_tmul', LinearMap.rTensor_tmul, ModuleCat.hom_ofHom,
      LinearMap.mulLeft_apply, Algebra.smul_def, ← mul_assoc, hτ.val_inv_mul, one_mul]
  refine NatIso.ofComponents (fun b ↦
    { hom := (whiskerRight u G).app b
      inv := G.map (v b) ≫ (sInv ▷ Q.obj (P.obj b))
      hom_inv_id := by
        rw [whiskerRight_app, ← Category.assoc, ← G.map_comp, huv b, Functor.comp_map,
          Q.map_smul, Q.map_id, (MonoidalCategory.tensorLeft (ModuleCat.of S K)).map_smul,
          Functor.map_id]
        exact hcancel (Q.obj (P.obj b))
      inv_hom_id := by
        have hex : (sInv ▷ Q.obj (P.obj b)) ≫ G.map (u.app b) =
            G.map (u.app b) ≫ (sInv ▷ Q.obj (B.obj b)) :=
          (MonoidalCategory.whisker_exchange sInv (Q.map (u.app b))).symm
        rw [whiskerRight_app, Category.assoc, hex, ← Category.assoc, ← G.map_comp, hvu b,
          Functor.comp_map, Q.map_smul, Q.map_id,
          (MonoidalCategory.tensorLeft (ModuleCat.of S K)).map_smul, Functor.map_id]
        exact hcancel (Q.obj (B.obj b)) })
    fun f ↦ (whiskerRight u G).naturality f

/-- The forward morphism of `tensorLeftIsoOfCompEqSmul` is `whiskerRight u`. -/
@[simp]
theorem tensorLeftIsoOfCompEqSmul_hom
    {D : Type uD} [Category.{vD} D] {S K : Type w} [CommRing S] [CommRing K] [Algebra S K]
    {τ : S} (hτ : IsUnit (algebraMap S K τ))
    (Q : ModuleCat.{w} S ⥤ ModuleCat.{w} S) [Q.Linear S]
    {P B : D ⥤ ModuleCat.{w} S} (u : P ⟶ B) (v : ∀ b : D, B.obj b ⟶ P.obj b)
    (huv : ∀ b : D, u.app b ≫ v b = τ • 𝟙 (P.obj b))
    (hvu : ∀ b : D, v b ≫ u.app b = τ • 𝟙 (B.obj b)) :
    (tensorLeftIsoOfCompEqSmul hτ Q u v huv hvu).hom =
      whiskerRight u (Q ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K)) :=
  (rfl)

/-- Combining base change and scalar-unit inversion: if `Ext` comparison is bijective for `P ⋙ Q`,
`extBaseChange K` is bijective on source and target for `P ⋙ Q`, and `u : P ⟶ B` has componentwise
inverses up to `τ` with `algebraMap S K τ` a unit, then `Ext` comparison is bijective for
`B ⋙ Q ⋙ tensorLeft (ModuleCat.of S K)`. -/
theorem IsExtComparisonBijective.tensorLeft_of_comp_eq_smul_id
    {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {D : Type uD} [Category.{vD} D]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    {S K : Type w} [CommRing S] [CommRing K] [Algebra S K]
    {τ : S} (hτ : IsUnit (algebraMap S K τ))
    (Q : ModuleCat.{w} S ⥤ ModuleCat.{w} S) [Q.Linear S]
    {P B : D ⥤ ModuleCat.{w} S} (u : P ⟶ B) (v : ∀ b : D, B.obj b ⟶ P.obj b)
    (huv : ∀ b : D, u.app b ≫ v b = τ • 𝟙 (P.obj b))
    (hvu : ∀ b : D, v b ≫ u.app b = τ • 𝟙 (B.obj b))
    {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}}
    {ψ : C ⥤ D} {ψ' : C' ⥤ D} {φ : C' ⥤ C} {β : φ ⋙ ψ ⟶ ψ'} {α : N' ⟶ φ ⋙ N}
    (hβ : IsExtComparisonBijective.{t, t'} φ
      (moduleCoeffMap ((Functor.associator φ ψ (P ⋙ Q)).inv ≫ whiskerRight β (P ⋙ Q))) α)
    (hN : ∀ n, Function.Bijective (extBaseChange.{t} K N (ψ ⋙ P ⋙ Q) n))
    (hN' : ∀ n, Function.Bijective (extBaseChange.{t'} K N' (ψ' ⋙ P ⋙ Q) n)) :
    IsExtComparisonBijective.{t, t'} φ
      (moduleCoeffMap
        ((Functor.associator φ ψ
            (B ⋙ Q ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K))).inv ≫
          whiskerRight β (B ⋙ Q ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K))))
      α := by
  let U := tensorLeftIsoOfCompEqSmul hτ Q u v huv hvu
  refine (isExtComparisonBijective_iff_of_coeff_iso
    (isoWhiskerRight (ψ.isoWhiskerLeft U) (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}))
    (isoWhiskerRight (ψ'.isoWhiskerLeft U) (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}))
    ?_).mp (hβ.tensorLeft K hN hN')
  ext A x
  simp only [NatTrans.comp_app, whiskerLeft_app, isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    whiskerRight_app, Functor.associator_inv_app, Category.id_comp, ← Functor.map_comp]
  exact congrArg (fun f ↦ (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}).map f x)
    (U.hom.naturality (β.app A))

end CategoryTheory.Functor
