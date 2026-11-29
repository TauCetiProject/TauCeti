/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Different.Divisor
public import TauCeti.FieldTheory.FunctionField.Different.Localization
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
public import TauCeti.RingTheory.DedekindDomain.Different.Tower
import TauCeti.FieldTheory.FunctionField.Different.Derivative

/-!
# The different in a tower of function fields

For a tower of finite separable extensions `F₀ ⊆ F₁ ⊆ F₂`, the different exponent at a place
`P₂` satisfies

`d(P₂ / P₀) = e(P₂ / P₁) d(P₁ / P₀) + d(P₂ / P₁)`.

Consequently the different divisors satisfy

`Diff(F₂ / F₀) = Con(Diff(F₁ / F₀)) + Diff(F₂ / F₁)`.

The proof reads Mathlib's transitivity theorem for different ideals coefficientwise on the local
model over `P₀`.  Its middle layer is an affine model of `F₁` rather than the local model at `P₁`
used to define `d(P₂ / P₁)`; `TauCeti.Place.differentExponent_eq_multiplicity_center` shows that
the different exponent can be read on any affine model, by localizing it at the centre of `P₁`.

This is Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Corollary 3.4.12.

## Main results

* `TauCeti.Place.differentExponent_restrict_add`: transitivity of different exponents.
* `TauCeti.Place.differentExponent_eq_of_finrank_left_eq_one` and
  `TauCeti.Place.differentExponent_eq_restrict_of_finrank_right_eq_one`: a degree-one step on
  either side of a tower leaves the different exponent unchanged.
* `TauCeti.Place.differentExponent_map_restrictScalars`: an `F₀`-algebra isomorphism preserves
  the different exponent.
* `TauCeti.Place.differentExponent_map_of_comm` and `TauCeti.Divisor.domCongr_mapEquiv_different`:
  transport of the different exponent and different divisor across a commuting square of
  `k`-algebra isomorphisms.
* `TauCeti.Divisor.different_eq_conorm_add`: transitivity of different divisors.
-/

public section

open IsDedekindDomain Module

open scoped nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace TauCeti

namespace Place

universe u₀ u₁ u₂ v₀ v₁ v₂

variable {k₀ : Type u₀} {k₁ : Type u₁} {k₂ : Type u₂}
variable {F₀ : Type v₀} {F₁ : Type v₁} {F₂ : Type v₂}
variable [Field k₀] [Field k₁] [Field k₂] [Field F₀] [Field F₁] [Field F₂]
variable [Algebra k₀ k₁] [Algebra k₁ k₂] [Algebra k₀ k₂]
variable [Algebra F₀ F₁] [Algebra F₁ F₂] [Algebra F₀ F₂] [IsScalarTower F₀ F₁ F₂]
variable [Algebra k₀ F₀] [Algebra k₁ F₁] [Algebra k₂ F₂]
variable [Algebra k₀ F₁] [Algebra k₁ F₂] [Algebra k₀ F₂]
variable [IsScalarTower k₀ k₁ F₁] [IsScalarTower k₁ k₂ F₂]
variable [IsScalarTower k₀ F₀ F₁] [IsScalarTower k₁ F₁ F₂]
variable [IsScalarTower k₀ k₂ F₂] [IsScalarTower k₀ F₀ F₂]
variable [FiniteDimensional F₀ F₁] [FiniteDimensional F₁ F₂]
variable [Algebra.IsSeparable F₀ F₁] [Algebra.IsSeparable F₁ F₂]

attribute [local instance 10] algebraIntegersExtension isScalarTowerIntegersExtension

section AffineTower

variable (A : Type*) (B : Type*) {C : Type*} [CommRing A] [IsDedekindDomain A] [Algebra A F₀]
  [IsFractionRing A F₀] [CommRing B] [IsDedekindDomain B] [Algebra B F₁] [IsFractionRing B F₁]
  [CommRing C] [IsDedekindDomain C] [Algebra C F₂] [IsFractionRing C F₂]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  [Algebra A F₁] [Algebra A F₂] [Algebra B F₂]
  [IsScalarTower A B F₁] [IsScalarTower A F₀ F₁] [IsScalarTower A B F₂] [IsScalarTower A C F₂]
  [IsScalarTower A F₀ F₂]
  [IsScalarTower B C F₂] [IsScalarTower B F₁ F₂]
  [IsIntegralClosure B A F₁] [IsIntegralClosure C A F₂]

include A B in
/-- The tower law for different exponents, read on any tower of affine models `A ⊆ B ⊆ C` of
`F₀ ⊆ F₁ ⊆ F₂` on which `P₂` is finite: each exponent is the coefficient of a different ideal at
a centre, so the formula is `TauCeti.multiplicity_differentIdeal_tower`. -/
private theorem differentExponent_restrict_add_of_affineModel (P₂ : Place k₂ F₂)
    (hC : ∀ c : C, algebraMap C F₂ c ∈ P₂.integers) :
    haveI : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
    haveI : Algebra.IsSeparable F₀ F₂ := Algebra.IsSeparable.trans F₀ F₁ F₂
    differentExponent k₀ F₀ P₂ =
      ramificationIdx F₁ P₂ * differentExponent k₀ F₀ (P₂.restrict k₁ F₁) +
        differentExponent k₁ F₁ P₂ := by
  let _ : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
  let _ : Algebra.IsSeparable F₀ F₂ := Algebra.IsSeparable.trans F₀ F₁ F₂
  let _ : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A F₁
  let _ : IsIntegralClosure C B F₂ := IsIntegralClosure.tower_top (R := A)
  let _ : Module.Finite B C := IsIntegralClosure.finite B F₁ F₂ C
  let _ : Module.Finite A B := IsIntegralClosure.finite A F₀ F₁ B
  let _ : Module.IsTorsionFree A F₁ := .trans_faithfulSMul A F₀ F₁
  let _ : Module.IsTorsionFree A F₂ := .trans_faithfulSMul A F₀ F₂
  let _ : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A F₁
  let _ : Module.IsTorsionFree A C := IsIntegralClosure.isTorsionFree A F₂
  -- Transport separability of `F₂ / F₀` to the canonical fraction fields of `A` and `C`.
  let _ : Algebra.IsSeparable (FractionRing A) (FractionRing C) := by
    refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv A F₀).symm.toRingEquiv
      (FractionRing.algEquiv C F₂).symm.toRingEquiv ?_
    apply IsLocalization.ringHom_ext A⁰
    ext a
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply A C F₂, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  let _ : Module.IsTorsionFree B F₂ := .trans_faithfulSMul B F₁ F₂
  let _ : Module.IsTorsionFree B C := IsIntegralClosure.isTorsionFree B F₂
  let P₁ : Place k₁ F₁ := P₂.restrict k₁ F₁
  have hB : ∀ b : B, algebraMap B F₁ b ∈ P₁.integers :=
    algebraMap_mem_integers_restrict k₁ F₁ P₂ hC
  let p : HeightOneSpectrum B := P₁.center hB
  let q : HeightOneSpectrum C := P₂.center hC
  let _ : q.asIdeal.LiesOver p.asIdeal := center_liesOver (R := B) k₁ F₁ P₂ hC
  rw [differentExponent_eq_multiplicity_center (B := A) P₂ hC,
    differentExponent_eq_multiplicity_center (B := A) P₁ hB,
    differentExponent_eq_multiplicity_center (B := B) P₂ hC,
    multiplicity_differentIdeal_tower A p q,
    ramificationIdx_eq_ramificationIdx_center (R := B) k₁ F₁ P₂ hC, add_comm]

end AffineTower

/-- **Different exponents are transitive in towers** (Stichtenoth, Corollary 3.4.12): the
different exponent of `P₂` over `P₀` is the different exponent over `P₁`, plus the exponent of
`P₁` over `P₀` multiplied by `e(P₂ / P₁)`. -/
theorem differentExponent_restrict_add (P₂ : Place k₂ F₂) :
    haveI : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
    haveI : Algebra.IsSeparable F₀ F₂ := Algebra.IsSeparable.trans F₀ F₁ F₂
    differentExponent k₀ F₀ P₂ =
      ramificationIdx F₁ P₂ * differentExponent k₀ F₀ (P₂.restrict k₁ F₁) +
        differentExponent k₁ F₁ P₂ := by
  let _ : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
  let _ : Algebra.IsSeparable F₀ F₂ := Algebra.IsSeparable.trans F₀ F₁ F₂
  -- Apply the affine-tower law to the local models `B` and `C` over `𝒪_{P₀}`.
  let P₀ : Place k₀ F₀ := (P₂.restrict k₁ F₁).restrict k₀ F₀
  let B := integralClosure P₀.integers F₁
  let C := integralClosure P₀.integers F₂
  have hC : ∀ c : C, algebraMap C F₂ c ∈ P₂.integers := by
    intro c
    exact P₂.mem_integers_of_isIntegral
      (fun (a : (P₂.restrict k₀ F₀).integers) ↦
        (mem_integers_restrict_iff k₀ F₀ P₂ (a : F₀)).mp a.property) <| by
          rw [← restrict_restrict (k₀ := k₀) (F₀ := F₀) (k₁ := k₁) (F₁ := F₁) P₂]
          exact c.property
  let _ : IsScalarTower P₀.integers B F₂ := .of_algebraMap_eq fun x ↦
    IsScalarTower.algebraMap_apply F₀ F₁ F₂ (x : F₀)
  let _ : Algebra B C := (IsIntegralClosure.lift P₀.integers C F₂).toAlgebra
  let _ : IsScalarTower B C F₂ := .of_algebraMap_eq fun x ↦
    (IsIntegralClosure.algebraMap_lift P₀.integers C F₂ x).symm
  let _ : IsScalarTower P₀.integers B C := .of_algebraMap_eq fun x ↦
    IsIntegralClosure.algebraMap_injective C P₀.integers F₂ <| by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply B C F₂,
        ← IsScalarTower.algebraMap_apply]
  exact differentExponent_restrict_add_of_affineModel P₀.integers B P₂ hC

/-- **A degree-one bottom step in a tower does not change the different exponent**: when
`[F₁ : F₀] = 1`, the different exponent of `P₂` over `F₀` is its different exponent over `F₁`. -/
theorem differentExponent_eq_of_finrank_left_eq_one (P₂ : Place k₂ F₂)
    (h : Module.finrank F₀ F₁ = 1) :
    haveI : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
    haveI : Algebra.IsSeparable F₀ F₂ := Algebra.IsSeparable.trans F₀ F₁ F₂
    differentExponent k₀ F₀ P₂ = differentExponent k₁ F₁ P₂ := by
  let _ : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
  let _ : Algebra.IsSeparable F₀ F₂ := Algebra.IsSeparable.trans F₀ F₁ F₂
  rw [differentExponent_restrict_add (k₁ := k₁) (F₁ := F₁),
    differentExponent_eq_zero_of_finrank_eq_one k₀ F₀ _ h, mul_zero, zero_add]

/-- **A degree-one top step in a tower does not change the different exponent**: when
`[F₂ : F₁] = 1`, the different exponent of `P₂` over `F₀` is the different exponent of its
restriction to `F₁`. -/
theorem differentExponent_eq_restrict_of_finrank_right_eq_one (P₂ : Place k₂ F₂)
    (h : Module.finrank F₁ F₂ = 1) :
    haveI : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
    haveI : Algebra.IsSeparable F₀ F₂ := Algebra.IsSeparable.trans F₀ F₁ F₂
    differentExponent k₀ F₀ P₂ = differentExponent k₀ F₀ (P₂.restrict k₁ F₁) := by
  let _ : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
  let _ : Algebra.IsSeparable F₀ F₂ := Algebra.IsSeparable.trans F₀ F₁ F₂
  have he : ramificationIdx F₁ P₂ = 1 :=
    le_antisymm ((ramificationIdx_le_finrank F₁ P₂).trans_eq h) (ramificationIdx_pos F₁ P₂)
  rw [differentExponent_restrict_add (k₁ := k₁) (F₁ := F₁),
    differentExponent_eq_zero_of_finrank_eq_one k₁ F₁ _ h, he, one_mul, add_zero]

omit [Field k₁] [Field k₂] [Algebra k₀ k₁] [Algebra k₁ k₂] [Algebra k₀ k₂] [Algebra F₁ F₂]
  [IsScalarTower F₀ F₁ F₂] [Algebra k₁ F₁] [Algebra k₂ F₂] [Algebra k₁ F₂]
  [IsScalarTower k₀ k₁ F₁] [IsScalarTower k₁ k₂ F₂] [IsScalarTower k₁ F₁ F₂]
  [IsScalarTower k₀ k₂ F₂] [FiniteDimensional F₁ F₂] [Algebra.IsSeparable F₁ F₂] in
/-- **Transport along an `F₀`-algebra isomorphism preserves the different exponent**: for
`e : F₁ ≃ₐ[F₀] F₂`, the place `P₁.map (e.restrictScalars k₀)` of `F₂` has the same different
exponent over `F₀` as `P₁` does. -/
@[simp]
theorem differentExponent_map_restrictScalars [FiniteDimensional F₀ F₂] [Algebra.IsSeparable F₀ F₂]
    (P₁ : Place k₀ F₁) (e : F₁ ≃ₐ[F₀] F₂) :
    differentExponent k₀ F₀ (P₁.map (e.restrictScalars k₀)) = differentExponent k₀ F₀ P₁ := by
  let _ : Algebra F₁ F₂ := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower F₀ F₁ F₂ := .of_algebraMap_eq fun x ↦ (e.commutes x).symm
  have : IsScalarTower k₀ F₁ F₂ := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k₀ F₀ F₁, IsScalarTower.algebraMap_apply k₀ F₀ F₂]
    exact (e.commutes (algebraMap k₀ F₀ c)).symm
  have hfin1 : Module.finrank F₁ F₂ = 1 :=
    Module.finrank_of_bijective_algebraMap e.bijective
  let _ : FiniteDimensional F₁ F₂ := FiniteDimensional.right F₀ F₁ F₂
  let _ : Algebra.IsSeparable F₁ F₂ := Algebra.isSeparable_tower_top_of_isSeparable F₀ F₁ F₂
  have hres : (P₁.map (e.restrictScalars k₀)).restrict k₀ F₁ = P₁ := by
    rw [restrict_eq_iff_integers_le]
    intro f hf
    simpa only [mem_integers_map_iff, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_restrictScalars, AlgEquiv.restrictScalars_apply,
      AlgEquiv.symm_apply_apply] using hf
  rw [differentExponent_eq_restrict_of_finrank_right_eq_one (k₁ := k₀) (F₁ := F₁) _ hfin1, hres]

section CommSquare

variable {k : Type u₀} {F : Type v₀} {F' : Type v₁} {L : Type v₂} {L' : Type*}
variable [Field k] [Field F] [Field F'] [Field L] [Field L']
variable [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
variable [Algebra k L] [Algebra k L'] [Algebra L L'] [IsScalarTower k L L']
variable [FiniteDimensional F F'] [Algebra.IsSeparable F F']
variable [FiniteDimensional L L'] [Algebra.IsSeparable L L']

/-- **Transport of the different exponent across a commuting square of `k`-algebra
isomorphisms**: if `e : F ≃ₐ[k] L` and `e' : F' ≃ₐ[k] L'` satisfy
`∀ z, e' (algebraMap F F' z) = algebraMap L L' (e z)`, then `differentExponent k L (P'.map e') =
differentExponent k F P'`. -/
theorem differentExponent_map_of_comm (e : F ≃ₐ[k] L) (e' : F' ≃ₐ[k] L')
    (hcomm : ∀ z : F, e' (algebraMap F F' z) = algebraMap L L' (e z)) (P' : Place k F') :
    differentExponent k L (P'.map e') = differentExponent k F P' := by
  let _ : Algebra L F := e.symm.toAlgHom.toRingHom.toAlgebra
  let _ : Algebra L F' := ((algebraMap F F').comp e.symm.toAlgHom.toRingHom).toAlgebra
  have : IsScalarTower L F F' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k L F := .of_algebraMap_eq fun c ↦ (e.symm.commutes c).symm
  have : IsScalarTower k L F' := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply L F F', ← IsScalarTower.algebraMap_apply k L F,
      IsScalarTower.algebraMap_apply k F F']
  have hfinL : Module.finrank L F = 1 := Module.finrank_of_bijective_algebraMap e.symm.bijective
  have : FiniteDimensional L F := FiniteDimensional.of_finrank_eq_succ hfinL
  have : Algebra.IsSeparable L F :=
    Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl L) e.symm.toRingEquiv
      (RingHom.ext fun _ ↦ rfl)
  let _ : FiniteDimensional L F' := FiniteDimensional.trans L F F'
  let _ : Algebra.IsSeparable L F' := Algebra.IsSeparable.trans L F F'
  let e'' : F' ≃ₐ[L] L' :=
    { __ := e'
      commutes' := fun z ↦ by
        change e' (algebraMap F F' (e.symm z)) = algebraMap L L' z
        rw [hcomm, e.apply_symm_apply] }
  have he'' : e''.restrictScalars k = e' :=
    AlgEquiv.ext fun a ↦ (AlgEquiv.restrictScalars_apply k e'' a)
  rw [← differentExponent_eq_of_finrank_left_eq_one (k₀ := k) (F₀ := L) P' hfinL,
    ← differentExponent_map_restrictScalars (k₀ := k) (F₀ := L) P' e'', he'']

end CommSquare

end Place

namespace Divisor

open AlgebraicGeometry

variable {k₀ : Type u₀} {k₁ : Type u₁} {k₂ : Type u₂}
variable {F₀ : Type v₀} {F₁ : Type v₁} {F₂ : Type v₂}
variable [Field k₀] [Field k₁] [Field k₂] [Field F₀] [Field F₁] [Field F₂]
variable [Algebra k₀ k₁] [Algebra k₁ k₂] [Algebra k₀ k₂]
variable [Algebra F₀ F₁] [Algebra F₁ F₂] [Algebra F₀ F₂] [IsScalarTower F₀ F₁ F₂]
variable [Algebra k₀ F₀] [Algebra k₁ F₁] [Algebra k₂ F₂]
variable [Algebra k₀ F₁] [Algebra k₁ F₂] [Algebra k₀ F₂]
variable [IsScalarTower k₀ k₁ F₁] [IsScalarTower k₁ k₂ F₂]
variable [IsScalarTower k₀ F₀ F₁] [IsScalarTower k₁ F₁ F₂]
variable [IsScalarTower k₀ k₂ F₂] [IsScalarTower k₀ F₀ F₂]
variable [FiniteDimensional F₀ F₁] [FiniteDimensional F₁ F₂]
variable [Algebra.IsSeparable F₀ F₁] [Algebra.IsSeparable F₁ F₂]

/-- **Different divisors are transitive in towers** (Stichtenoth, Corollary 3.4.12): the
different of `F₂ / F₀` is the conorm of the different of `F₁ / F₀`, plus the different of
`F₂ / F₁`. -/
theorem different_eq_conorm_add (hF₀ : IsFunctionField k₀ F₀)
    (hF₁ : IsFunctionField k₁ F₁) :
    haveI : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
    haveI : Algebra.IsSeparable F₀ F₂ := Algebra.IsSeparable.trans F₀ F₁ F₂
    different k₂ F₂ hF₀ =
      conorm k₂ F₂ (different k₁ F₁ hF₀) + different k₂ F₂ hF₁ := by
  let _ : FiniteDimensional F₀ F₂ := FiniteDimensional.trans F₀ F₁ F₂
  let _ : Algebra.IsSeparable F₀ F₂ := Algebra.IsSeparable.trans F₀ F₁ F₂
  ext P₂
  simp only [coeff_different, WeilDivisor.coeff_add, coeff_conorm]
  exact_mod_cast Place.differentExponent_restrict_add P₂

section CommSquare

variable {k : Type u₀} {F : Type v₀} {F' : Type v₁} {L : Type v₂} {L' : Type*}
variable [Field k] [Field F] [Field F'] [Field L] [Field L']
variable [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
variable [Algebra k L] [Algebra k L'] [Algebra L L'] [IsScalarTower k L L']
variable [FiniteDimensional F F'] [Algebra.IsSeparable F F']
variable [FiniteDimensional L L'] [Algebra.IsSeparable L L']

/-- **Transport of the different divisor across a commuting square of `k`-algebra
isomorphisms**: if `e : F ≃ₐ[k] L` and `e' : F' ≃ₐ[k] L'` satisfy
`∀ z, e' (algebraMap F F' z) = algebraMap L L' (e z)`, then mapping `Divisor.different k F' hF`
along `Place.mapEquiv e'` gives `Divisor.different k L' hL`. -/
theorem domCongr_mapEquiv_different (hF : IsFunctionField k F) (hL : IsFunctionField k L)
    (e : F ≃ₐ[k] L) (e' : F' ≃ₐ[k] L')
    (hcomm : ∀ z : F, e' (algebraMap F F' z) = algebraMap L L' (e z)) :
    Finsupp.domCongr (Place.mapEquiv e') (different k F' hF) = different k L' hL := by
  ext Q'
  obtain ⟨P', rfl⟩ := (Place.mapEquiv e').surjective Q'
  change (Finsupp.domCongr (Place.mapEquiv e') (different k F' hF)) (Place.mapEquiv e' P') =
    (different k L' hL) (Place.mapEquiv e' P')
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply,
    Place.mapEquiv_apply]
  change (different k F' hF).coeff P' = (different k L' hL).coeff (P'.map e')
  rw [coeff_different, coeff_different]
  exact_mod_cast (Place.differentExponent_map_of_comm e e' hcomm P').symm

end CommSquare

end Divisor

end TauCeti

end
