/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Augmentation
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.FreeAlgebra
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# The free braided coproduct for Lusztig's half

The free algebra on homogeneous generators has a coproduct into its bicharacter-twisted tensor
square. The coproduct sends each generator to the sum of its two inclusions, and the constant
term is its counit. We use any internal grading in which the free generators are homogeneous,
including the grading by multidegrees. The pairing uses the values of the bicharacter on pairs
of generator degrees.

For symmetric generator braiding, contraction against a simple generator in the first factor
recovers the left skew derivative. The coproduct is adjoint to multiplication for Lusztig's
form, so over a field its radical is a coideal.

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

/-- The graded algebra map sending a free generator to the sum of its two inclusions in
the braided tensor square. -/
def freeHalfComul : 𝒯 →ₐᵍ[R] grading 𝒯 𝒯 χ where
  toAlgHom := FreeAlgebra.lift R fun i => tmul 𝒯 𝒯 χ (ι R i) 1 + tmul 𝒯 𝒯 χ 1 (ι R i)
  map_mem hz := by
    refine GradedAlgebra.map_mem_of_mem_wordSpan (ℬ := grading 𝒯 𝒯 χ)
      (e := ι R) (deg := deg)
      (_ : FreeAlgebra R I →ₐ[R] _) (AddMonoidHom.id G) (fun i => ?_) ?_
    · rw [FreeAlgebra.lift_ι_apply, AddMonoidHom.id_apply]
      exact add_mem
        (by simpa only [add_zero] using tmul_mem_grading 𝒯 𝒯 χ (hι i) (SetLike.one_mem_graded 𝒯))
        (by simpa only [zero_add] using tmul_mem_grading 𝒯 𝒯 χ (SetLike.one_mem_graded 𝒯) (hι i))
    · rwa [← GradedAlgebra.grade_eq_wordSpan 𝒯 (ι R) deg (adjoin_range_ι R I) hι]

/-- Each free generator is primitive for the braided coproduct. -/
@[simp]
theorem freeHalfComul_ι (i : I) :
    freeHalfComul 𝒯 hι χ (ι R i) = tmul 𝒯 𝒯 χ (ι R i) 1 + tmul 𝒯 𝒯 χ 1 (ι R i) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The two iterates of the free coproduct agree after reassociating the braided tensor factors. -/
theorem freeHalfComul_coassoc :
    ((assocGraded 𝒯 𝒯 𝒯 χ).comp (mapGraded χ (freeHalfComul 𝒯 hι χ) (.id R 𝒯))).comp
        (freeHalfComul 𝒯 hι χ) =
      (mapGraded χ (.id R 𝒯) (freeHalfComul 𝒯 hι χ)).comp (freeHalfComul 𝒯 hι χ) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  ext i
  simp [assocGraded_tmul_one, add_assoc]

include hι in
/-- The constant term vanishes on each nonzero graded piece of the free algebra. -/
theorem _root_.FreeAlgebra.algebraMapInv_eq_zero_of_mem {n : G} {x : FreeAlgebra R I}
    (hn : n ≠ 0) (hx : x ∈ 𝒯 n) : algebraMapInv x = 0 := by
  rw [GradedAlgebra.grade_eq_wordSpan 𝒯 (ι R) deg (adjoin_range_ι R I) hι] at hx
  refine (GradedAlgebra.wordSpan_le_iff n (LinearMap.ker
    (algebraMapInv : FreeAlgebra R I →ₐ[R] R).toLinearMap)).mpr ?_ hx
  intro w hw
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply]
  cases w with
  | nil => exact (hn (by simpa using hw.symm)).elim
  | cons i w => simp

/-- Applying the constant term to the left tensor factor is a left counit identity. -/
@[simp]
theorem augmentLeft_comp_freeHalfComul :
    (augmentLeft 𝒯 𝒯 χ algebraMapInv (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)).comp
      (freeHalfComul 𝒯 hι χ).toAlgHom = AlgHom.id R (FreeAlgebra R I) := by
  ext i
  simp

/-- Applying the constant term to the right tensor factor is a right counit identity. -/
@[simp]
theorem augmentRight_comp_freeHalfComul :
    (augmentRight 𝒯 𝒯 χ algebraMapInv (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)).comp
      (freeHalfComul 𝒯 hι χ).toAlgHom = AlgHom.id R (FreeAlgebra R I) := by
  ext i
  simp

section Pairing

variable [DecidableEq I]

local notation "A" => FreeAlgebra R I
local notation "T" => BraidedTensorProduct R 𝒯 𝒯 χ
local notation "C" => freeHalfComul 𝒯 hι χ
local notation "ε" => (algebraMapInv : A →ₐ[R] R)
local notation "β" => fun i j => χ (deg i) (deg j)
local notation "B" => freePairing (fun i j => χ (deg i) (deg j))
local notation "L" => fun i => SigmaDerivation.toLinearMap (freeRemove β i)

omit [DecidableEq I] in
include hι in
private theorem rescale_toAlgHom_eq_freeHalfScale (φ : AddChar G R) :
    (GradedAlgebra.rescale 𝒯 φ).toAlgHom = freeHalfScale (fun j => φ (deg j)) := by
  ext j
  simp only [Function.comp_apply, freeHalfScale_ι, GradedAlgHom.coe_toAlgHom,
    GradedAlgebra.rescale_of_mem _ _ (hι j)]

omit [DecidableEq G] in
private theorem freePairing_ι_right_mul (i j : I) (a : A) :
    B (ι R i) (ι R j * a) = (if i = j then 1 else 0 : R) * ε a := by
  rw [freePairing_ι_left, freeRemove_ι_mul]
  by_cases hij : i = j <;> simp [hij]

/-- Recover the left skew derivative by applying the simple generator's pairing functional
to the first tensor factor of the braided coproduct. -/
theorem freeHalfComul_contract_left
    (hχ : ∀ i j, χ (deg i) (deg j) = χ (deg j) (deg i)) (i : I) (x : A) :
    TensorProduct.lid R A ((B (ι R i)).rTensor A (C x).toTensorProduct) = freeRemove β i x := by
  let p : T →ₗ[R] A := (TensorProduct.lid R A).toLinearMap ∘ₗ
    (B (ι R i)).rTensor A ∘ₗ (ofLinearEquiv 𝒯 𝒯 χ).symm.toLinearMap
  let e := augmentLeft 𝒯 𝒯 χ ε (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)
  have hp (a b : A) : p (tmul 𝒯 𝒯 χ a b) = B (ι R i) a • b := by simp [p]
  have hmul (j : I) (t : T) : p (C (ι R j) * t) =
      (if i = j then 1 else 0 : R) • e t + χ (deg j) (deg i) • (ι R j * p t) := by
    induction t using BraidedTensorProduct.inductionOn with
    | tmul a b =>
      rw [freeHalfComul_ι, add_mul, tmul_one_mul_tmul,
        tmul_mul_tmul_of_mem_left 𝒯 𝒯 χ _ (hι j)]
      simp only [one_mul, map_add, hp,
        ← GradedAlgHom.coe_toAlgHom, rescale_toAlgHom_eq_freeHalfScale 𝒯 hι,
        freePairing_ι_right_mul,
        ← freePairing_freeHalfScale_left, freeHalfScale_ι, map_smul, LinearMap.smul_apply,
        smul_eq_mul, e, augmentLeft_tmul, mul_smul, mul_smul_comm]
    | add a b ha hb =>
      simp only [mul_add, map_add, smul_add, ha, hb]
      abel
  have he (x : A) : e (C x) = x :=
    DFunLike.congr_fun (augmentLeft_comp_freeHalfComul 𝒯 hι χ) x
  suffices hpC : p (C x) = freeRemove β i x by simpa [p] using hpC
  induction x using FreeAlgebra.induction_ι_mul with
  | one =>
    rw [map_one, BraidedTensorProduct.one_def, hp]
    simp
  | smul a x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul j x hx =>
    -- The leftmost generator crosses the first tensor factor only in the second summand.
    rw [map_mul, hmul, he, hx, SigmaDerivation.leibniz, freeRemove_ι, freeHalfScale_ι]
    rw [hχ j i]
    by_cases hij : i = j <;> simp [hij, add_comm]

local notation "δ" =>
  (LinearEquiv.toLinearMap (LinearEquiv.symm (ofLinearEquiv 𝒯 𝒯 χ)) ∘ₗ
    AlgHom.toLinearMap (GradedAlgHom.toAlgHom C))
local notation "BB" => LinearMap.BilinForm.tmul B B

omit [DecidableEq I] in
private theorem toTensorProduct_freeHalfComul (x : A) :
    δ x = (C x).toTensorProduct := by simp

/-- Applying the left skew derivative to the first factor of the coproduct is the same as
taking the coproduct of the derivative. -/
theorem freeHalfComul_freeRemove
    (hχ : ∀ i j, χ (deg i) (deg j) = χ (deg j) (deg i)) (i : I) (x : A) :
    (C (freeRemove β i x)).toTensorProduct = (L i).rTensor A (C x).toTensorProduct := by
  simp only [← toTensorProduct_freeHalfComul 𝒯 hι χ]
  let f := B (ι R i)
  let contract := (TensorProduct.lid R A).toLinearMap ∘ₗ f.rTensor A
  have hc : contract ∘ₗ δ = L i := LinearMap.ext fun z => by
    simpa [contract, toTensorProduct_freeHalfComul, SigmaDerivation.coe_toLinearMap] using
      freeHalfComul_contract_left 𝒯 hι χ hχ i z
  have hassoc : TensorProduct.assoc R A A A ((δ).rTensor A (δ x)) = (δ).lTensor A (δ x) := by
    have h := congrArg BraidedTensorProduct.toTensorProduct
      (DFunLike.congr_fun (freeHalfComul_coassoc 𝒯 hι χ) x)
    apply (LinearEquiv.lTensor A (ofLinearEquiv 𝒯 𝒯 χ)).injective
    rw [LinearMap.rTensor_comp_apply, LinearMap.lTensor_comp_apply, toTensorProduct_freeHalfComul,
      ← LinearEquiv.coe_rTensor, ← LinearEquiv.coe_lTensor, ← LinearEquiv.symm_lTensor]
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    simpa only [GradedAlgHom.comp_apply, toTensorProduct_assocGraded, toTensorProduct_mapGraded,
      GradedAlgHom.id_toAlgHom, AlgHom.toLinearMap_id, LinearMap.rTensor_def,
      LinearMap.lTensor_def] using h
  let g := (TensorProduct.lid R (A ⊗[R] A)).toLinearMap ∘ₗ f.rTensor (A ⊗[R] A)
  have hl : g ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ (δ).rTensor A = (L i).rTensor A := by
    rw [← hc]
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul]
    induction δ a using TensorProduct.inductionOn with
    | tmul u v => simp [g, contract, TensorProduct.smul_tmul']
    | add u v hu hv =>
      simpa only [TensorProduct.add_tmul, LinearEquiv.map_add, map_add] using
        (congrArg₂ (· + ·) hu hv)
  have hr : g ∘ₗ (δ).lTensor A = δ ∘ₗ contract := by
    apply TensorProduct.ext'
    intro a b
    simp [g, contract]
  have hlx := DFunLike.congr_fun hl (δ x)
  have hrx := DFunLike.congr_fun hr (δ x)
  have hcx := DFunLike.congr_fun hc x
  rw [← SigmaDerivation.coe_toLinearMap, ← hcx]
  exact hrx.symm.trans ((congrArg g hassoc).symm.trans hlx)

/-- In Lusztig's form, multiplication is adjoint to the free braided coproduct against the
tensor product form. -/
theorem freePairing_mul_left_eq_tmul_freeHalfComul
    (hχ : ∀ i j, χ (deg i) (deg j) = χ (deg j) (deg i)) (x y z : A) :
    B (x * y) z = BB (x ⊗ₜ[R] y) ((C z).toTensorProduct) := by
  simp only [← toTensorProduct_freeHalfComul 𝒯 hι χ]
  induction x using FreeAlgebra.induction_ι_mul generalizing z with
  | one =>
    let e := augmentLeft 𝒯 𝒯 χ ε (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)
    have h : BB (1 ⊗ₜ[R] y) ∘ₗ (ofLinearEquiv 𝒯 𝒯 χ).symm.toLinearMap =
        B y ∘ₗ e.toLinearMap := by
      apply linearMap_ext
      intro a b
      simp [e, smul_eq_mul, mul_comm]
    have he : e (C z) = z := DFunLike.congr_fun (augmentLeft_comp_freeHalfComul 𝒯 hι χ) z
    rw [one_mul]
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
      he] using
      (DFunLike.congr_fun h (C z)).symm
  | smul a x hx => simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply,
      ← TensorProduct.smul_tmul', hx]
  | add x x' hx hx' => simp only [add_mul, map_add, LinearMap.add_apply, TensorProduct.add_tmul,
      hx, hx']
  | ι_mul i x hx =>
    have h : BB ((ι R i * x) ⊗ₜ[R] y) =
        BB (x ⊗ₜ[R] y) ∘ₗ (L i).rTensor A := by
      apply TensorProduct.ext'
      intro a b
      simp
    rw [mul_assoc, freePairing_ι_mul_left, hx, toTensorProduct_freeHalfComul 𝒯 hι χ,
      freeHalfComul_freeRemove 𝒯 hι χ hχ]
    simpa only [LinearMap.comp_apply, toTensorProduct_freeHalfComul 𝒯 hι χ] using
      (DFunLike.congr_fun h (δ z)).symm

end Pairing

section Radical

variable {K : Type*} [Field K] [DecidableEq I]
variable (𝒯 : G → Submodule K (FreeAlgebra K I)) [GradedAlgebra 𝒯]
variable (hι : ∀ i, ι K i ∈ 𝒯 (deg i))
variable (χ : AddChar G (AddChar G K))
variable (hχ : ∀ i j, χ (deg i) (deg j) = χ (deg j) (deg i))

local notation "β" => fun i j => χ (deg i) (deg j)
local notation "p" => AlgHom.toLinearMap (halfMk β hχ)
local notation "B" => halfPairing β hχ

/-- The coproduct of a radical vector vanishes after passing to the half algebra in
both factors. -/
theorem map_halfMk_freeHalfComul_eq_zero {x : FreeAlgebra K I} (hx : x ∈ halfRadical β) :
    TensorProduct.map p p (freeHalfComul 𝒯 hι χ x).toTensorProduct = 0 := by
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
  rw [freePairing_mul_left_eq_tmul_freeHalfComul 𝒯 hι χ hχ] at hax
  exact (DFunLike.congr_fun he _).trans hax

include hχ in
/-- The pairing radical is a coideal. Its coproduct lies in the sum of the images of
the radical tensored with the free algebra on either side. Its counit is zero by
`halfAugmentation_halfMk` and `halfMk_eq_zero_iff`. -/
theorem freeHalfComul_mem_halfRadical_tensor_sup {x : FreeAlgebra K I} (hx : x ∈ halfRadical β) :
    (freeHalfComul 𝒯 hι χ x).toTensorProduct ∈
      LinearMap.range ((halfRadical β).subtype.rTensor (FreeAlgebra K I)) ⊔
      LinearMap.range ((halfRadical β).subtype.lTensor (FreeAlgebra K I)) := by
  have hsurj : Function.Surjective p := halfMk_surjective β hχ
  have hex : Function.Exact (halfRadical β).subtype p := by
    rw [LinearMap.exact_iff, ker_halfMk, Submodule.range_subtype]
  rw [sup_comm, ← TensorProduct.map_ker hex hsurj hex hsurj]
  exact map_halfMk_freeHalfComul_eq_zero 𝒯 hι χ hχ hx

end Radical

end TauCeti
