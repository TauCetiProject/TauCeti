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
def freeBraidedComul : 𝒯 →ₐᵍ[R] grading 𝒯 𝒯 χ where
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

/-- The algebra homomorphism underlying the free braided coproduct is the lift of the
diagonal generator assignment. -/
theorem freeBraidedComul_toAlgHom :
    (freeBraidedComul 𝒯 hι χ).toAlgHom =
      FreeAlgebra.lift R (fun i => tmul 𝒯 𝒯 χ (ι R i) 1 + tmul 𝒯 𝒯 χ 1 (ι R i)) :=
  (rfl)

/-- Each free generator is primitive for the braided coproduct. -/
@[simp]
theorem freeBraidedComul_ι (i : I) :
    freeBraidedComul 𝒯 hι χ (ι R i) = tmul 𝒯 𝒯 χ (ι R i) 1 + tmul 𝒯 𝒯 χ 1 (ι R i) :=
  FreeAlgebra.lift_ι_apply _ _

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

/-- The coproduct of a word with an initial generator is obtained by multiplying the
diagonal generator by the coproduct of the remaining word in the braided tensor square. -/
theorem freeBraidedComulLinear_list_prod_cons (i : I) (w : List I) :
    δ (((i :: w).map (ι R)).prod) =
      ((tmul 𝒯 𝒯 χ (ι R i) 1 + tmul 𝒯 𝒯 χ 1 (ι R i)) * C (w.map (ι R)).prod).toTensorProduct := by
  simp

/-- Coassociativity of the free braided coproduct on the underlying tensor products. -/
theorem freeBraidedComul_coassoc_toTensorProduct (x : A) :
    TensorProduct.assoc R A A A ((δ).rTensor A (C x).toTensorProduct) =
      (δ).lTensor A (C x).toTensorProduct := by
  have h := congrArg (fun z => ((ofLinearEquiv 𝒯 𝒯 χ).lTensor A).symm z.toTensorProduct)
    (DFunLike.congr_fun (freeBraidedComul_coassoc 𝒯 hι χ) x)
  simp only [GradedAlgHom.comp_apply, toTensorProduct_assocGraded,
    LinearEquiv.symm_apply_apply] at h
  simpa [freeBraidedComulLinear, ← LinearEquiv.coe_toLinearMap, LinearMap.rTensor_def,
    LinearMap.lTensor_def, TensorProduct.map_map] using h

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

end TauCeti
