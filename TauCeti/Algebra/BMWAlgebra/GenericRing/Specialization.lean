/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BMWAlgebra.GenericRing.Basic
public import Mathlib.Data.Int.Interval
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic

/-!
# Specializations of the generic ring of the Birman–Murakami–Wenzl algebras

This file constructs specializations of the generic ring
`Λ = ℤ[λ^{±1}, z, δ] / (λ⁻¹ - λ - z (δ - 1))` of Morton and Wassermann: two to the parameters of the
Brauer algebra, and one for each `m` to those of the quantum symplectic action.

* At `λ = 1` and `z = 0` the skein relation says that the two crossings agree, and `δ` is free:
  these are the parameters of the Brauer algebra over `ℤ[δ]`.
* At `λ = -1` and `z = 0` the same holds after changing the sign of the crossings. This is the
  previous specialization composed with the sign involution `λ ↦ -λ`, `z ↦ -z`, `δ ↦ δ`.
* For each `m`, the parameters `λ = -q^{-(2m+1)}`, `z = q - q⁻¹` and
  `δ = 1 - ∑_{i=-m}^{m} q^{2i}` over `ℤ[q, q⁻¹]` are those of the action of the
  Birman–Murakami–Wenzl algebra on tensor powers of the `2m`-dimensional representation of the
  quantum group of type `C_m`. At `q = 1` they become `λ = -1`, `z = 0` and `δ = -2m`.

## Main definitions

* `TauCeti.BMWAlgebra.GenericRing.brauerSpecialization`: `Λ → ℤ[δ]` with `λ ↦ 1`, `z ↦ 0`.
* `TauCeti.BMWAlgebra.GenericRing.signInvolution`: the involution `λ ↦ -λ`, `z ↦ -z` of `Λ`.
* `TauCeti.BMWAlgebra.GenericRing.negBrauerSpecialization`: `Λ → ℤ[δ]` with `λ ↦ -1`, `z ↦ 0`.
* `TauCeti.BMWAlgebra.GenericRing.symplecticSpecialization`: `Λ → ℤ[q, q⁻¹]` with
  `λ ↦ -q^{-(2m+1)}`, `z ↦ q - q⁻¹`.

## Main results

* `TauCeti.BMWAlgebra.GenericRing.brauerSpecialization_comp_signInvolution`: the specialization at
  `λ = -1` is the one at `λ = 1` after the sign involution.
* `TauCeti.BMWAlgebra.GenericRing.eval₂_id_one_comp_symplecticSpecialization`: the symplectic
  specialization at `q = 1` is the specialization at `λ = -1` with `δ = -2m`.

## References

* H. R. Morton and A. J. Wassermann, *A basis for the Birman–Wenzl algebra*,
  [arXiv:1012.3116](https://arxiv.org/abs/1012.3116), §2.2 and §4.
* J. Hu, *BMW algebra, quantized coordinate algebra and type C Schur–Weyl duality*,
  Represent. Theory 15 (2011), [arXiv:0708.3009](https://arxiv.org/abs/0708.3009), §3, for the
  symplectic parameters.
-/

public section

open LaurentPolynomial (T genericUnit)
open Finset
open scoped LaurentPolynomial Polynomial

namespace TauCeti.BMWAlgebra.GenericRing

/-! ### The Brauer specializations -/

/-- **The Brauer specialization** `Λ → ℤ[δ]` of the generic ring, with `λ ↦ 1`, `z ↦ 0` and
`δ ↦ δ`. -/
noncomputable def brauerSpecialization : GenericRing →+* ℤ[X] :=
  lift 1 0 .X (by simp)

@[simp]
theorem brauerSpecialization_lam : brauerSpecialization lam = 1 := by
  simp [brauerSpecialization]

@[simp]
theorem brauerSpecialization_inv_lam : brauerSpecialization ↑lam⁻¹ = 1 := by
  simp [brauerSpecialization]

@[simp]
theorem brauerSpecialization_z : brauerSpecialization z = 0 := by
  simp [brauerSpecialization]

@[simp]
theorem brauerSpecialization_δ : brauerSpecialization δ = .X := by
  simp [brauerSpecialization]

/-- **The sign-twisted Brauer specialization** `Λ → ℤ[δ]` of the generic ring, with `λ ↦ -1`,
`z ↦ 0` and `δ ↦ δ`. -/
noncomputable def negBrauerSpecialization : GenericRing →+* ℤ[X] :=
  lift (-1) 0 .X (by simp)

@[simp]
theorem negBrauerSpecialization_lam : negBrauerSpecialization lam = -1 := by
  simp [negBrauerSpecialization]

@[simp]
theorem negBrauerSpecialization_inv_lam : negBrauerSpecialization ↑lam⁻¹ = -1 := by
  simp [negBrauerSpecialization]

@[simp]
theorem negBrauerSpecialization_z : negBrauerSpecialization z = 0 := by
  simp [negBrauerSpecialization]

@[simp]
theorem negBrauerSpecialization_δ : negBrauerSpecialization δ = .X := by
  simp [negBrauerSpecialization]

/-! ### The sign involution -/

/-- The ring endomorphism of the generic ring underlying `signInvolution`. -/
private noncomputable def signHom : GenericRing →+* GenericRing :=
  lift (-lam) (-z) δ <| by
    rw [inv_neg, Units.val_neg, Units.val_neg]
    linear_combination -inv_lam_sub_lam

private theorem signHom_comp_signHom : signHom.comp signHom = .id _ := by
  ext <;> simp [signHom]

/-- **The sign involution** of the generic ring: the ring automorphism with `λ ↦ -λ`, `z ↦ -z` and
`δ ↦ δ`. -/
noncomputable def signInvolution : GenericRing ≃+* GenericRing :=
  .ofRingHom signHom signHom signHom_comp_signHom signHom_comp_signHom

@[simp]
theorem signInvolution_lam : signInvolution lam = -lam := by
  simp [signInvolution, signHom]

@[simp]
theorem signInvolution_inv_lam : signInvolution ↑lam⁻¹ = -↑lam⁻¹ := by
  simp [signInvolution, signHom]

@[simp]
theorem signInvolution_z : signInvolution z = -z := by
  simp [signInvolution, signHom]

@[simp]
theorem signInvolution_δ : signInvolution δ = δ := by
  simp [signInvolution, signHom]

@[simp]
theorem signInvolution_symm : signInvolution.symm = signInvolution :=
  (rfl)

@[simp]
theorem signInvolution_signInvolution (x : GenericRing) :
    signInvolution (signInvolution x) = x := by
  simpa using signInvolution.symm_apply_apply x

/-- The Brauer specialization at `λ = -1` is the one at `λ = 1` after the sign involution. -/
theorem brauerSpecialization_comp_signInvolution :
    brauerSpecialization.comp (signInvolution : GenericRing →+* GenericRing) =
      negBrauerSpecialization := by
  ext <;> simp

/-! ### The symplectic specializations -/

private theorem val_neg_genericUnit_zpow (m : ℕ) :
    (↑(-genericUnit ℤ ^ (-(2 * m + 1 : ℤ))) : ℤ[T;T⁻¹]) = -T (-(2 * m + 1)) := by
  rw [Units.val_neg, LaurentPolynomial.genericUnit_zpow_val]

private theorem val_inv_neg_genericUnit_zpow (m : ℕ) :
    (↑(-genericUnit ℤ ^ (-(2 * m + 1 : ℤ)))⁻¹ : ℤ[T;T⁻¹]) = -T (2 * m + 1) := by
  rw [inv_neg, ← zpow_neg, neg_neg, Units.val_neg, LaurentPolynomial.genericUnit_zpow_val]

/-- **The symplectic specialization** `Λ → ℤ[q, q⁻¹]` of the generic ring, with
`λ ↦ -q^{-(2m+1)}`, `z ↦ q - q⁻¹` and `δ ↦ 1 - ∑_{i=-m}^{m} q^{2i}`. -/
noncomputable def symplecticSpecialization (m : ℕ) : GenericRing →+* ℤ[T;T⁻¹] :=
  lift (-genericUnit ℤ ^ (-(2 * m + 1 : ℤ))) (T 1 - T (-1))
      (1 - ∑ i ∈ Icc (-(m : ℤ)) m, T (2 * i)) <| by
    -- The loop parameter is `1 - [2m + 1]_q`, and `(q - q⁻¹) [2m + 1]_q = q^(2m+1) - q^(-(2m+1))`.
    rw [val_neg_genericUnit_zpow, val_inv_neg_genericUnit_zpow,
      ← laurentQuantumInteger_two_mul_add_one_eq_sum_Icc]
    linear_combination T_sub_T_neg_mul_laurentQuantumInteger (2 * m + 1)

variable (m : ℕ)

@[simp]
theorem symplecticSpecialization_lam :
    symplecticSpecialization m lam = -T (-(2 * m + 1)) := by
  rw [symplecticSpecialization, lift_lam, val_neg_genericUnit_zpow]

@[simp]
theorem symplecticSpecialization_inv_lam :
    symplecticSpecialization m ↑lam⁻¹ = -T (2 * m + 1) := by
  rw [symplecticSpecialization, lift_inv_lam, val_inv_neg_genericUnit_zpow]

@[simp]
theorem symplecticSpecialization_z : symplecticSpecialization m z = T 1 - T (-1) := by
  rw [symplecticSpecialization, lift_z]

@[simp]
theorem symplecticSpecialization_δ :
    symplecticSpecialization m δ = 1 - ∑ i ∈ Icc (-(m : ℤ)) m, T (2 * i) := by
  rw [symplecticSpecialization, lift_δ]

/-- For `m = 1` the symplectic loop parameter is `-q² - q⁻²`. -/
theorem symplecticSpecialization_one_δ :
    symplecticSpecialization 1 δ = -T 2 - T (-2) := by
  have h : Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [symplecticSpecialization_δ, h]
  simp
  ring

/-- **The symplectic specialization at `q = 1`** is the Brauer specialization at `λ = -1` with loop
parameter `δ = -2m`. -/
theorem eval₂_id_one_comp_symplecticSpecialization :
    (LaurentPolynomial.eval₂ (.id ℤ) 1).comp (symplecticSpecialization m) =
      (Polynomial.evalRingHom (-2 * m : ℤ)).comp negBrauerSpecialization := by
  ext
  · simp
  · simp
  · simp
    omega

/-- The order of `λ` and `λ⁻¹` in the relation of the generic ring matters: the parameters of the
symplectic specialization do not satisfy the relation `λ - λ⁻¹ = z (δ - 1)`. -/
theorem symplecticSpecialization_lam_sub_inv_lam_ne :
    symplecticSpecialization m lam - symplecticSpecialization m ↑lam⁻¹ ≠
      symplecticSpecialization m z * (symplecticSpecialization m δ - 1) := by
  intro h
  have hrel := congr(symplecticSpecialization m $inv_lam_sub_lam)
  rw [map_sub, map_mul, map_sub, map_one, ← h, symplecticSpecialization_lam,
    symplecticSpecialization_inv_lam] at hrel
  -- The coefficients of `q ^ (2 * m + 1)` on the two sides are `-1` and `1`.
  have hcoeff := congr(($hrel).coeff (2 * m + 1))
  simp [LaurentPolynomial.T_apply] at hcoeff
  split_ifs at hcoeff <;> omega

end TauCeti.BMWAlgebra.GenericRing
