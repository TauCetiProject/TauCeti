/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.Algebra.FreeAlgebra.BraidedCoproduct
public import TauCeti.QuantumGroups.HalfAlgebra.Basic

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Star.Free
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# The free braided coproduct for Lusztig's half

The free algebra on homogeneous generators has a coproduct into its bicharacter-twisted tensor
square. The coproduct sends each generator to the sum of its two inclusions, and the constant
term is its counit. We use any internal grading in which the free generators are homogeneous,
including the grading by multidegrees. The pairing uses the values of the bicharacter on pairs
of generator degrees.

Contraction against a simple generator in the first factor recovers the left skew derivative
for the transposed generator braiding. Contraction in the second factor recovers the right skew
derivative for the original braiding. For symmetric generator braiding the coproduct is adjoint
to multiplication for Lusztig's form, so the radical is a coideal when the half algebra is
projective over the base ring.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

open BraidedTensorProduct FreeAlgebra

variable {R I G : Type*} [CommSemiring R] [AddCommMonoid G] [DecidableEq G]
variable (𝒯 : G → Submodule R (FreeAlgebra R I)) [GradedAlgebra 𝒯]
variable {deg : I → G} (hι : ∀ i, ι R i ∈ 𝒯 (deg i))
variable (χ : AddChar G (AddChar G R))

local notation "A" => FreeAlgebra R I
local notation "C" => freeBraidedComul 𝒯 hι χ
local notation "δ" => freeBraidedComulLinear 𝒯 hι χ

section Pairing

variable [DecidableEq I]

local notation "T" => BraidedTensorProduct R 𝒯 𝒯 χ
local notation "ε" => (algebraMapInv : A →ₐ[R] R)
local notation "β" => fun i j => χ (deg i) (deg j)
local notation "βᵀ" => fun i j => χ (deg j) (deg i)
local notation "B" => freePairing (fun i j => χ (deg i) (deg j))

/-- Applying the generator's pairing functional to the first factor of the coproduct gives the
left skew derivative for the transposed generator braiding. -/
theorem freeBraidedComul_contract_left (i : I) (x : A) :
    TensorProduct.lid R A ((B (ι R i)).rTensor A (C x).toTensorProduct) = freeRemove βᵀ i x := by
  let p : T →ₗ[R] A := (TensorProduct.lid R A).toLinearMap ∘ₗ
    (B (ι R i)).rTensor A ∘ₗ (ofLinearEquiv 𝒯 𝒯 χ).symm.toLinearMap
  let e := augmentLeft 𝒯 𝒯 χ ε (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)
  have hp (a b : A) : p (tmul 𝒯 𝒯 χ a b) = B (ι R i) a • b := by simp [p]
  have hmul (j : I) (t : T) : p (C (ι R j) * t) =
      (if i = j then 1 else 0 : R) • e t + χ (deg j) (deg i) • (ι R j * p t) := by
    induction t using BraidedTensorProduct.inductionOn with
    | tmul a b =>
      rw [freeBraidedComul_ι, add_mul, tmul_one_mul_tmul,
        tmul_mul_tmul_of_mem_left 𝒯 𝒯 χ _ (hι j)]
      simp only [one_mul, map_add, hp,
        ← GradedAlgHom.coe_toAlgHom, rescale_toAlgHom_eq_freeHalfScale 𝒯 hι,
        freePairing_ι_right_mul, freePairing_ι_freeHalfScale, e, augmentLeft_tmul,
        mul_smul, mul_smul_comm]
    | add a b ha hb =>
      simp only [mul_add, map_add, smul_add, ha, hb]
      abel
  suffices hpC : p (C x) = freeRemove βᵀ i x by simpa [p] using hpC
  induction x using FreeAlgebra.induction_ι_mul with
  | one =>
    rw [map_one, BraidedTensorProduct.one_def, hp]
    simp
  | smul a x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul j x hx =>
    -- The leftmost generator crosses the first tensor factor only in the second summand.
    rw [map_mul, hmul, hx, freeRemove_ι_mul]
    by_cases hij : i = j <;> simp [e, hij]

/-- Applying the generator's pairing functional to the second factor of the coproduct gives the
right skew derivative for the original generator braiding. -/
theorem freeBraidedComul_contract_right (i : I) (x : A) :
    TensorProduct.rid R A ((B (ι R i)).lTensor A (C x).toTensorProduct) =
      freeRemoveRight β i x := by
  let p : T →ₗ[R] A := (TensorProduct.rid R A).toLinearMap ∘ₗ
    (B (ι R i)).lTensor A ∘ₗ (ofLinearEquiv 𝒯 𝒯 χ).symm.toLinearMap
  let e := augmentRight 𝒯 𝒯 χ ε (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)
  have hp (a b : A) : p (tmul 𝒯 𝒯 χ a b) = B (ι R i) b • a := by simp [p]
  have hpair (j : I) (b : A) :
      B (ι R i) (b * ι R j) = (if i = j then 1 else 0 : R) * ε b := by
    rw [freePairing_ι_left, ← algebraMapInv_freeRemoveRight, freeRemoveRight_mul_ι]
    by_cases hij : i = j <;> simp [hij]
  have hmul (j : I) (t : T) : p (t * C (ι R j)) =
      (if i = j then 1 else 0 : R) • e t + χ (deg i) (deg j) • (p t * ι R j) := by
    induction t using BraidedTensorProduct.inductionOn with
    | tmul a b =>
      rw [freeBraidedComul_ι, mul_add, tmul_mul_tmul_of_mem_right 𝒯 𝒯 χ a b (hι j),
        tmul_mul_one_tmul]
      simp only [mul_one, map_add, hp, ← GradedAlgHom.coe_toAlgHom,
        rescale_toAlgHom_eq_freeHalfScale 𝒯 hι, freePairing_ι_freeHalfScale, hpair, e,
        augmentRight_tmul, mul_smul, smul_mul_assoc, add_comm]
      rfl
    | add a b ha hb =>
      simp only [add_mul, map_add, smul_add, ha, hb]
      abel
  suffices h : ∀ y : A, p (C (star y)) = freeRemoveRight β i (star y) by
    simpa [p] using h (star x)
  intro y
  induction y using FreeAlgebra.induction_ι_mul with
  | one =>
    rw [star_one, map_one, BraidedTensorProduct.one_def, hp]
    simp
  | smul a y hy => simp [FreeAlgebra.star_smul, hy]
  | add y z hy hz => simp [hy, hz]
  | ι_mul j y hy =>
    rw [star_mul, star_ι, map_mul, hmul, hy, freeRemoveRight_mul_ι]
    by_cases hij : i = j <;> simp [e, hij]

local notation "BB" => LinearMap.BilinForm.tmul B B

/-- The left skew derivative for the transposed generator braiding commutes with the coproduct
when applied in the first tensor factor. -/
theorem freeBraidedComul_freeRemove (i : I) (x : A) :
    (C (freeRemove βᵀ i x)).toTensorProduct =
      (freeRemove βᵀ i).toLinearMap.rTensor A (C x).toTensorProduct := by
  simp only [← freeBraidedComulLinear_apply 𝒯 hι χ]
  let f := B (ι R i)
  let contract := (TensorProduct.lid R A).toLinearMap ∘ₗ f.rTensor A
  have hc : contract ∘ₗ δ = (freeRemove βᵀ i).toLinearMap := LinearMap.ext fun z => by
    simpa [contract, freeBraidedComulLinear_apply, SigmaDerivation.coe_toLinearMap] using
      freeBraidedComul_contract_left 𝒯 hι χ i z
  have hassoc := freeBraidedComul_coassoc_toTensorProduct 𝒯 hι χ x
  rw [← freeBraidedComulLinear_apply 𝒯 hι χ] at hassoc
  let g := (TensorProduct.lid R (A ⊗[R] A)).toLinearMap ∘ₗ f.rTensor (A ⊗[R] A)
  have hl : g ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ (δ).rTensor A =
      (freeRemove βᵀ i).toLinearMap.rTensor A := by
    rw [← hc, LinearMap.rTensor_comp, ← LinearMap.comp_assoc]
    congr 1
    apply LinearMap.ext
    intro t
    simp only [g, contract, LinearMap.comp_apply, LinearMap.rTensor_tensor A f,
      LinearEquiv.coe_toLinearMap, TensorProduct.lid_tensor, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, LinearMap.rTensor_comp, ← LinearEquiv.coe_rTensor]
  have hr : g ∘ₗ (δ).lTensor A = δ ∘ₗ contract := by
    apply LinearMap.ext
    intro t
    have h := DFunLike.congr_fun
      ((LinearMap.rTensor_comp_lTensor A f δ).trans (LinearMap.lTensor_comp_rTensor A f δ).symm) t
    simp only [LinearMap.comp_apply] at h
    simp only [g, contract, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
      LinearMap.lid_lTensor_apply]
  have hlx := DFunLike.congr_fun hl (δ x)
  have hrx := DFunLike.congr_fun hr (δ x)
  have hcx := DFunLike.congr_fun hc x
  rw [← SigmaDerivation.coe_toLinearMap, ← hcx]
  exact hrx.symm.trans ((congrArg g hassoc).symm.trans hlx)

/-- The right skew derivative commutes with the coproduct when applied in the second tensor
factor. -/
theorem freeBraidedComul_freeRemoveRight (i : I) (x : A) :
    (C (freeRemoveRight β i x)).toTensorProduct =
      (freeRemoveRight β i).lTensor A (C x).toTensorProduct := by
  simp only [← freeBraidedComulLinear_apply 𝒯 hι χ]
  let f := B (ι R i)
  let contract := (TensorProduct.rid R A).toLinearMap ∘ₗ f.lTensor A
  let g := (TensorProduct.rid R (A ⊗[R] A)).toLinearMap ∘ₗ f.lTensor (A ⊗[R] A)
  have hc : contract ∘ₗ δ = freeRemoveRight β i := LinearMap.ext fun z => by
    simpa [contract, freeBraidedComulLinear_apply] using freeBraidedComul_contract_right 𝒯 hι χ i z
  have hl (t : A ⊗[R] A) : g ((δ).rTensor A t) = δ (contract t) := by
    have h := DFunLike.congr_fun
      ((LinearMap.lTensor_comp_rTensor A δ f).trans (LinearMap.rTensor_comp_lTensor A δ f).symm) t
    simp only [LinearMap.comp_apply] at h
    simp only [g, contract, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
      LinearMap.rid_rTensor_apply]
  have hr : g = contract.lTensor A ∘ₗ (TensorProduct.assoc R A A A).toLinearMap := by
    apply TensorProduct.ext_threefold
    intro a b c
    simp [g, contract, TensorProduct.tmul_smul]
  have hassoc := freeBraidedComul_coassoc_toTensorProduct 𝒯 hι χ x
  rw [← freeBraidedComulLinear_apply 𝒯 hι χ] at hassoc
  calc
    δ (freeRemoveRight β i x) = δ (contract (δ x)) := by
      exact congrArg δ (DFunLike.congr_fun hc x).symm
    _ = g ((δ).rTensor A (δ x)) := (hl _).symm
    _ = contract.lTensor A ((δ).lTensor A (δ x)) := by
      rw [hr, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hassoc]
    _ = (freeRemoveRight β i).lTensor A (δ x) := by rw [← LinearMap.lTensor_comp_apply, hc]

/-- In Lusztig's form, multiplication is adjoint to the free braided coproduct against the
tensor product form. -/
theorem freePairing_mul_left_eq_tmul_freeBraidedComul
    (hχ : ∀ i j, χ (deg i) (deg j) = χ (deg j) (deg i)) (x y z : A) :
    B (x * y) z = BB (x ⊗ₜ[R] y) ((C z).toTensorProduct) := by
  simp only [← freeBraidedComulLinear_apply 𝒯 hι χ]
  induction x using FreeAlgebra.induction_ι_mul generalizing z with
  | one =>
    let e := augmentLeft 𝒯 𝒯 χ ε (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)
    have h : BB (1 ⊗ₜ[R] y) ∘ₗ (ofLinearEquiv 𝒯 𝒯 χ).symm.toLinearMap =
        B y ∘ₗ e.toLinearMap := by
      apply linearMap_ext
      intro a b
      simp [e, smul_eq_mul, mul_comm]
    rw [one_mul]
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
      LinearEquiv.coe_toLinearMap, ofLinearEquiv_symm_apply, freeBraidedComulLinear_apply,
      e, augmentLeft_freeBraidedComul_apply] using
      (DFunLike.congr_fun h (C z)).symm
  | smul a x hx => simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply,
      ← TensorProduct.smul_tmul', hx]
  | add x x' hx hx' => simp only [add_mul, map_add, LinearMap.add_apply, TensorProduct.add_tmul,
      hx, hx']
  | ι_mul i x hx =>
    have hβ : (freeRemove βᵀ i).toLinearMap = (freeRemove β i).toLinearMap :=
      congrArg (fun c => (freeRemove c i).toLinearMap) (funext fun j => funext (hχ · j))
    have hRemove : (C (freeRemove β i z)).toTensorProduct =
        (freeRemove β i).toLinearMap.rTensor A (C z).toTensorProduct := by
      have h := freeBraidedComul_freeRemove 𝒯 hι χ i z
      rw [← SigmaDerivation.coe_toLinearMap, hβ, SigmaDerivation.coe_toLinearMap] at h
      exact h
    have h : BB ((ι R i * x) ⊗ₜ[R] y) =
        BB (x ⊗ₜ[R] y) ∘ₗ (freeRemove β i).toLinearMap.rTensor A := by
      apply TensorProduct.ext'
      intro a b
      simp
    rw [mul_assoc, freePairing_ι_mul_left, hx, freeBraidedComulLinear_apply 𝒯 hι χ, hRemove]
    simpa only [LinearMap.comp_apply, freeBraidedComulLinear_apply 𝒯 hι χ] using
      (DFunLike.congr_fun h (δ z)).symm

end Pairing

section Radical

variable {K : Type*} [CommRing K] [DecidableEq I]
variable (𝒯 : G → Submodule K (FreeAlgebra K I)) [GradedAlgebra 𝒯]
variable (hι : ∀ i, ι K i ∈ 𝒯 (deg i))
variable (χ : AddChar G (AddChar G K))
variable (hχ : ∀ i j, χ (deg i) (deg j) = χ (deg j) (deg i))

local notation "β" => fun i j => χ (deg i) (deg j)
variable [Module.Projective K (Half (fun i j => χ (deg i) (deg j)) hχ)]

local notation "p" => AlgHom.toLinearMap (halfMk β hχ)
local notation "B" => halfPairing β hχ

/-- The coproduct of a radical vector vanishes after passing to the half algebra in
both factors. -/
theorem map_halfMk_freeBraidedComul_eq_zero {x : FreeAlgebra K I} (hx : x ∈ halfRadical β) :
    TensorProduct.map p p (freeBraidedComul 𝒯 hι χ x).toTensorProduct = 0 := by
  apply tensor_eq_zero_of_forall_lid_map_eq_zero B B (halfPairing_nondegenerate β hχ).2
    (halfPairing_nondegenerate β hχ).2
  intro u v
  obtain ⟨a, rfl⟩ := halfMk_surjective β hχ u
  obtain ⟨b, rfl⟩ := halfMk_surjective β hχ v
  have he : (TensorProduct.lid K K).toLinearMap ∘ₗ
      TensorProduct.map (B (halfMk β hχ a)) (B (halfMk β hχ b)) ∘ₗ TensorProduct.map p p =
      (freePairing β).tmul (freePairing β) (a ⊗ₜ[K] b) := by
    apply TensorProduct.ext'
    intro u v
    simp [smul_eq_mul, mul_comm]
  have hax := (mem_halfRadical_iff_right (χ := β) hχ).mp hx (a * b)
  rw [freePairing_mul_left_eq_tmul_freeBraidedComul 𝒯 hι χ hχ] at hax
  exact (DFunLike.congr_fun he _).trans hax

include hχ in
/-- The pairing radical is a coideal. Its coproduct lies in the sum of the images of
the radical tensored with the free algebra on either side. Its counit is zero by
`halfAugmentation_halfMk` and `halfMk_eq_zero_iff`. -/
theorem freeBraidedComul_mem_halfRadical_tensor_sup {x : FreeAlgebra K I} (hx : x ∈ halfRadical β) :
    (freeBraidedComul 𝒯 hι χ x).toTensorProduct ∈
      LinearMap.range ((halfRadical β).subtype.rTensor (FreeAlgebra K I)) ⊔
      LinearMap.range ((halfRadical β).subtype.lTensor (FreeAlgebra K I)) := by
  have hsurj : Function.Surjective p := halfMk_surjective β hχ
  have hex : Function.Exact (halfRadical β).subtype p := by
    rw [LinearMap.exact_iff, ker_halfMk, Submodule.range_subtype]
  rw [sup_comm, ← TensorProduct.map_ker hex hsurj hex hsurj]
  exact map_halfMk_freeBraidedComul_eq_zero 𝒯 hι χ hχ hx

end Radical

end TauCeti
