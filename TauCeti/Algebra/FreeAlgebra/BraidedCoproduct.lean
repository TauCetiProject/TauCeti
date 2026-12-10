/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeAlgebra.Augmentation
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Augmentation
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Primitive
import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# The braided coproduct of a free algebra

Given an internal grading with homogeneous free generators and a bicharacter on the degrees,
the free algebra maps to its braided tensor square by sending each generator to the sum of
its two tensor inclusions. This map is coassociative, and the constant term is its counit.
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
def freeBraidedComul : 𝒯 →ₐᵍ[R] grading 𝒯 𝒯 χ :=
  GradedAlgHom.ofAdjoinRangeEqTop
    (FreeAlgebra.lift R fun i => tmul 𝒯 𝒯 χ (ι R i) 1 + tmul 𝒯 𝒯 χ 1 (ι R i))
    (adjoin_range_ι R I) hι fun i => by
      rw [FreeAlgebra.lift_ι_apply]
      exact add_mem
        (by simpa only [add_zero] using tmul_mem_grading 𝒯 𝒯 χ (hι i) (SetLike.one_mem_graded 𝒯))
        (by simpa only [zero_add] using tmul_mem_grading 𝒯 𝒯 χ (SetLike.one_mem_graded 𝒯) (hι i))

/-- The algebra homomorphism underlying the free braided coproduct is the lift of the
diagonal generator assignment. -/
theorem freeBraidedComul_toAlgHom :
    (freeBraidedComul 𝒯 hι χ).toAlgHom =
      FreeAlgebra.lift R (fun i => tmul 𝒯 𝒯 χ (ι R i) 1 + tmul 𝒯 𝒯 χ 1 (ι R i)) := by
  apply AlgHom.ext
  intro x
  rw [GradedAlgHom.coe_toAlgHom, freeBraidedComul, GradedAlgHom.coe_ofAdjoinRangeEqTop]

/-- Each free generator is primitive for the braided coproduct. -/
@[simp]
theorem freeBraidedComul_ι (i : I) :
    freeBraidedComul 𝒯 hι χ (ι R i) = tmul 𝒯 𝒯 χ (ι R i) 1 + tmul 𝒯 𝒯 χ 1 (ι R i) := by
  rw [← GradedAlgHom.coe_toAlgHom, freeBraidedComul_toAlgHom, FreeAlgebra.lift_ι_apply]

/-- The two iterates of the free coproduct agree after reassociating the braided tensor factors. -/
theorem freeBraidedComul_coassoc :
    ((assocGraded 𝒯 𝒯 𝒯 χ).comp (mapGraded χ (freeBraidedComul 𝒯 hι χ) (.id R 𝒯))).comp
        (freeBraidedComul 𝒯 hι χ) =
      (mapGraded χ (.id R 𝒯) (freeBraidedComul 𝒯 hι χ)).comp (freeBraidedComul 𝒯 hι χ) :=
  coassoc_of_primitive (adjoin_range_ι R I) (freeBraidedComul_ι 𝒯 hι χ)

local notation "A" => FreeAlgebra R I
local notation "C" => freeBraidedComul 𝒯 hι χ
/-- The linear coproduct on the underlying tensor square of the free algebra. -/
def freeBraidedComulLinear : A →ₗ[R] A ⊗[R] A :=
  (ofLinearEquiv 𝒯 𝒯 χ).symm.toLinearMap ∘ₗ (C).toAlgHom.toLinearMap

local notation "δ" => freeBraidedComulLinear 𝒯 hι χ

/-- The linear coproduct is the underlying tensor of the braided algebra coproduct. -/
@[simp]
theorem freeBraidedComulLinear_apply (x : A) :
    δ x = (C x).toTensorProduct := by simp [freeBraidedComulLinear]

/-- The linear coproduct of the empty word is the tensor of two units. -/
theorem freeBraidedComulLinear_one : δ (1 : A) = (1 : A) ⊗ₜ[R] (1 : A) := by
  rw [freeBraidedComulLinear_apply, map_one, toTensorProduct_one_eq_tmul]

/-- The coproduct after left multiplication by a generator is the sum of left
multiplication on the first factor and rescaling the first factor with left multiplication
on the second. -/
theorem freeBraidedComulLinear_ι_mul (i : I) (x : A) :
    δ (ι R i * x) = (LinearMap.mulLeft R (ι R i)).rTensor A (δ x) +
      TensorProduct.map (GradedAlgebra.rescale 𝒯 (χ (deg i))).toAlgHom.toLinearMap
        (LinearMap.mulLeft R (ι R i)) (δ x) := by
  simp only [freeBraidedComulLinear_apply, map_mul, freeBraidedComul_ι]
  induction C x using BraidedTensorProduct.inductionOn with
  | tmul a b =>
    rw [add_mul, toTensorProduct_add, tmul_one_mul_tmul, tmul_mul_tmul_of_mem_left 𝒯 𝒯 χ _ (hι i)]
    simp
  | add a b ha hb =>
    simp only [mul_add, toTensorProduct_add, map_add, ha, hb]
    abel

/-- Coassociativity of the free braided coproduct on the underlying tensor products. -/
theorem freeBraidedComul_coassoc_toTensorProduct (x : A) :
    TensorProduct.assoc R A A A ((δ).rTensor A (δ x)) =
      (δ).lTensor A (δ x) := by
  simp only [freeBraidedComulLinear_apply]
  exact coassoc_toTensorProduct_of_coassoc (freeBraidedComul_coassoc 𝒯 hι χ) x

/-- Applying the constant term to the left tensor factor is a left counit identity. -/
@[simp]
theorem augmentLeft_comp_freeBraidedComul :
    (augmentLeft 𝒯 𝒯 χ algebraMapInv (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)).comp
      (freeBraidedComul 𝒯 hι χ).toAlgHom = AlgHom.id R (FreeAlgebra R I) :=
  augmentLeft_comp_eq_id_of_primitive (adjoin_range_ι R I) (freeBraidedComul_ι 𝒯 hι χ)
    (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι) (by simp)

/-- Applying the constant term to the right tensor factor is a right counit identity. -/
@[simp]
theorem augmentRight_comp_freeBraidedComul :
    (augmentRight 𝒯 𝒯 χ algebraMapInv (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)).comp
      (freeBraidedComul 𝒯 hι χ).toAlgHom = AlgHom.id R (FreeAlgebra R I) :=
  augmentRight_comp_eq_id_of_primitive (adjoin_range_ι R I) (freeBraidedComul_ι 𝒯 hι χ)
    (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι) (by simp)

/-- Applying the constant term to the left tensor factor recovers the input. -/
@[simp]
theorem augmentLeft_freeBraidedComul_apply (x : A) :
    augmentLeft 𝒯 𝒯 χ algebraMapInv (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι) (C x) = x :=
  DFunLike.congr_fun (augmentLeft_comp_freeBraidedComul 𝒯 hι χ) x

/-- Applying the constant term to the right tensor factor recovers the input. -/
@[simp]
theorem augmentRight_freeBraidedComul_apply (x : A) :
    augmentRight 𝒯 𝒯 χ algebraMapInv (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι) (C x) = x :=
  DFunLike.congr_fun (augmentRight_comp_freeBraidedComul 𝒯 hι χ) x

/-- The constant term on the first factor is a counit for the linear coproduct. -/
@[simp]
theorem lid_rTensor_algebraMapInv_comp_freeBraidedComulLinear :
    (TensorProduct.lid R A).toLinearMap ∘ₗ
      (algebraMapInv : A →ₐ[R] R).toLinearMap.rTensor A ∘ₗ δ = LinearMap.id := by
  let e := augmentLeft 𝒯 𝒯 χ algebraMapInv (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)
  have he : (TensorProduct.lid R A).toLinearMap ∘ₗ
      (algebraMapInv : A →ₐ[R] R).toLinearMap.rTensor A ∘ₗ
      (ofLinearEquiv 𝒯 𝒯 χ).symm.toLinearMap = e.toLinearMap := by
    apply linearMap_ext
    intro a b
    simp [e]
  apply LinearMap.ext
  intro x
  simpa only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ofLinearEquiv_symm_apply,
    AlgHom.toLinearMap_apply, freeBraidedComulLinear_apply, augmentLeft_freeBraidedComul_apply,
    LinearMap.id_apply] using DFunLike.congr_fun he (C x)

/-- The constant term on the second factor is a counit for the linear coproduct. -/
@[simp]
theorem rid_lTensor_algebraMapInv_comp_freeBraidedComulLinear :
    (TensorProduct.rid R A).toLinearMap ∘ₗ
      (algebraMapInv : A →ₐ[R] R).toLinearMap.lTensor A ∘ₗ δ = LinearMap.id := by
  let e := augmentRight 𝒯 𝒯 χ algebraMapInv (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)
  have he : (TensorProduct.rid R A).toLinearMap ∘ₗ
      (algebraMapInv : A →ₐ[R] R).toLinearMap.lTensor A ∘ₗ
      (ofLinearEquiv 𝒯 𝒯 χ).symm.toLinearMap = e.toLinearMap := by
    apply linearMap_ext
    intro a b
    simp [e]
  apply LinearMap.ext
  intro x
  simpa only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ofLinearEquiv_symm_apply,
    AlgHom.toLinearMap_apply, freeBraidedComulLinear_apply, augmentRight_freeBraidedComul_apply,
    LinearMap.id_apply] using DFunLike.congr_fun he (C x)

end TauCeti
