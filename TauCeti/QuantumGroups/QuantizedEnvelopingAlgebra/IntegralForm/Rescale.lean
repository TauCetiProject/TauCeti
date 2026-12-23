/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

/-!
# Rescaling the generators of the specialized integral form

Let `cᵢ` be units of `A = ℤ[v, v⁻¹]`. The automorphism `Eᵢ ↦ cᵢ Eᵢ`, `Fᵢ ↦ cᵢ⁻¹ Fᵢ`, `K_y ↦ K_y` of
the quantized enveloping algebra restricts to the automorphism `integralFormRescale` of Lusztig's
integral form `U_A`. This file takes its base change to each specialization `U_R = R ⊗_A U_A`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.specializedRescale`: the automorphism of `U_R`.
-/

public section

noncomputable section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] (c : ι → ℤ[T;T⁻¹]ˣ)

variable (D R) in
/-- The automorphism of the specialized integral form `U_R` that multiplies `Eᵢ^(n)` by `cᵢⁿ` and
`Fᵢ^(n)` by `cᵢ⁻ⁿ` and fixes the toral part, for units `cᵢ` of `ℤ[v, v⁻¹]`. -/
def specializedRescale : IntegralFormBaseChange D R ≃ₐ[R] IntegralFormBaseChange D R :=
  Algebra.TensorProduct.congr AlgEquiv.refl (integralFormRescale D _ c)

@[simp]
theorem specializedRescale_tmul (r : R) (x : integralForm D (FractionRing ℤ[T;T⁻¹])) :
    specializedRescale D R c (r ⊗ₜ x) = r ⊗ₜ integralFormRescale D _ c x := by
  rw [specializedRescale, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq]

@[simp]
theorem specializedRescale_symm :
    (specializedRescale D R c).symm = specializedRescale D R fun i => (c i)⁻¹ := by
  rw [specializedRescale, ← Algebra.TensorProduct.congr_symm, AlgEquiv.refl_symm,
    integralFormRescale_symm, specializedRescale]

@[simp]
theorem specializedRescale_specializedDividedE (i : ι) (n : ℕ) :
    specializedRescale D R c (specializedDividedE D R i n) =
      algebraMap ℤ[T;T⁻¹] R (c i ^ n : ℤ[T;T⁻¹]ˣ) • specializedDividedE D R i n := by
  rw [specializedDividedE_def, specializedRescale_tmul, integralFormRescale_quantumDividedPower_e,
    tmul_smul, algebraMap_smul]

@[simp]
theorem specializedRescale_specializedDividedF (i : ι) (n : ℕ) :
    specializedRescale D R c (specializedDividedF D R i n) =
      algebraMap ℤ[T;T⁻¹] R ((c i)⁻¹ ^ n : ℤ[T;T⁻¹]ˣ) • specializedDividedF D R i n := by
  rw [specializedDividedF_def, specializedRescale_tmul, integralFormRescale_quantumDividedPower_f,
    tmul_smul, algebraMap_smul]

@[simp]
theorem specializedRescale_specializedK (y : Y) :
    specializedRescale D R c (specializedK D R y) = specializedK D R y := by
  rw [specializedK_def, specializedRescale_tmul]
  exact congrArg _ (Subtype.ext (by rw [coe_integralFormRescale, rescale_k]))

@[simp]
theorem specializedRescale_specializedToralBinomial (y : Y) (b : ℤ) (n : ℕ) :
    specializedRescale D R c (specializedToralBinomial D R y b n) =
      specializedToralBinomial D R y b n := by
  rw [specializedToralBinomial_def, specializedRescale_tmul]
  exact congrArg _ (Subtype.ext (by rw [coe_integralFormRescale, rescale_toralBinomial]))

@[simp]
theorem specializedRescale_specializedSimpleToralBinomial (i : ι) (n : ℕ) :
    specializedRescale D R c (specializedSimpleToralBinomial D R i n) =
      specializedSimpleToralBinomial D R i n := by
  rw [specializedSimpleToralBinomial_def, specializedRescale_tmul]
  exact congrArg _ (Subtype.ext (by rw [coe_integralFormRescale, rescale_simpleToralBinomial]))

end TauCeti.QuantizedEnvelopingAlgebra
