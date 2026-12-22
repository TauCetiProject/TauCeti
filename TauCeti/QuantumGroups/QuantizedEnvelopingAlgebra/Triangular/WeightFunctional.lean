/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition
import TauCeti.Algebra.FreeAlgebra.Rescale

/-!
# The highest-weight functional of a weight

Let `U = U_q(D)` over a field, with `q ≠ 0`, and let `μ` be a weight. By the triangular
decomposition there is a linear functional `p : U → K` with

`p (x(F) K_w z(E)) = ε(x) q^⟨μ, w⟩ ε(z)`,

where `ε` is the augmentation of Lusztig's algebra `f`. In the Verma module with highest weight
`μ` and highest vector `v`, `p u` is the coefficient of `v` in `u v`.

This file proves that `p (Fᵢ u) = 0`, `p (K_y u) = q^⟨μ, y⟩ p u` and `p (u Eᵢ) = 0`. So `p` is
multiplicative for left multiplication by the negative Borel subalgebra, and restricts to its
character of weight `μ`. Because `p` is defined on all of `U`, it also gives the characters of the
Borel subalgebras of the specializations of Lusztig's integral form.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weightFunctional`: the functional `p`.

## Main results

* `weightFunctional_f_mul`, `weightFunctional_k_mul`, `weightFunctional_mul_e`: the three rules.
* `weightFunctional_laurentEval_mul`: the rule for a Laurent polynomial in `K_y`, for instance a
  toral binomial.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K}

local notation "ε" => halfAugmentation (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "U" => QuantizedEnvelopingAlgebra D q

/-- Moving `K_y` from left to right past an element of the negative half rescales its generators.
-/
theorem k_mul_negativeHalf (y : Y) (x : H) :
    k D q y * negativeHalf D q x =
      negativeHalf D q (halfScale _ (cartanBraiding_symm D q) (torusScale D q y) x) *
        k D q y := by
  obtain ⟨x, rfl⟩ := halfMk_surjective _ (cartanBraiding_symm D q) x
  rw [halfScale_halfMk, negativeHalf_halfMk, negativeHalf_halfMk]
  exact mul_lift_eq_lift_diagScale_mul (torusScale D q y)
    (fun j => by rw [k_mul_f, torusScale_apply]) x

/-- The functional on `U` with `x(F) K_w z(E) ↦ ε(x) q^⟨μ, w⟩ ε(z)`, read off the triangular
decomposition. -/
def weightFunctional (hq : q ≠ 0) (μ : X) : U →ₗ[K] K :=
  LinearMap.mul' K K ∘ₗ
    TensorProduct.map (halfAugmentation _ _).toLinearMap
      (LinearMap.mul' K K ∘ₗ TensorProduct.map
        (AddMonoidAlgebra.lift K K Y
          { toFun := fun y => q ^ D.pairing μ y.toAdd
            map_one' := by simp
            map_mul' := fun a b => by simp [zpow_add₀ hq] }).toLinearMap
        (halfAugmentation _ _).toLinearMap) ∘ₗ
      (triangularEquiv hq).symm.toLinearMap

variable (hq : q ≠ 0) (μ : X)

theorem weightFunctional_negativeHalf_mul_k_mul_positiveHalf (x : H) (w : Y) (z : H) :
    weightFunctional D hq μ (negativeHalf D q x * (k D q w * positiveHalf D q z)) =
      ε x * (q ^ D.pairing μ w * ε z) := by
  have h := triangularEquiv_symm_mul hq x z (AddMonoidAlgebra.single w (1 : K))
  rw [torusAlgHom_single, one_smul] at h
  simp only [weightFunctional, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]
  simp

@[simp]
theorem weightFunctional_one : weightFunctional D hq μ 1 = 1 := by
  simpa using weightFunctional_negativeHalf_mul_k_mul_positiveHalf D hq μ 1 0 1

/-- The functional vanishes on `Fᵢ U`. -/
@[simp]
theorem weightFunctional_f_mul (i : ι) (u : U) : weightFunctional D hq μ (f D q i * u) = 0 := by
  induction u using triangular_induction hq with
  | zero => simp
  | add a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | smul c a ha => rw [mul_smul_comm, map_smul, ha, smul_zero]
  | mon x w z =>
    rw [← mul_assoc, ← negativeHalf_generator D q i, ← map_mul,
      weightFunctional_negativeHalf_mul_k_mul_positiveHalf, map_mul, halfAugmentation_generator,
      zero_mul, zero_mul]

/-- Left multiplication by `K_y` multiplies the functional by `q^⟨μ, y⟩`. -/
@[simp]
theorem weightFunctional_k_mul (y : Y) (u : U) :
    weightFunctional D hq μ (k D q y * u) = q ^ D.pairing μ y * weightFunctional D hq μ u := by
  induction u using triangular_induction hq with
  | zero => simp
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | smul c a ha => rw [mul_smul_comm, map_smul, ha, map_smul, mul_smul_comm]
  | mon x w z =>
    rw [← mul_assoc, k_mul_negativeHalf, mul_assoc, ← mul_assoc (k D q y), k_mul_k,
      weightFunctional_negativeHalf_mul_k_mul_positiveHalf,
      weightFunctional_negativeHalf_mul_k_mul_positiveHalf, halfAugmentation_halfScale, map_add,
      zpow_add₀ hq]
    ring

/-- The functional vanishes on `U Eᵢ`. -/
@[simp]
theorem weightFunctional_mul_e (i : ι) (u : U) : weightFunctional D hq μ (u * e D q i) = 0 := by
  induction u using triangular_induction hq with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  | smul c a ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]
  | mon x w z =>
    rw [mul_assoc, mul_assoc, ← positiveHalf_generator D q i, ← map_mul,
      weightFunctional_negativeHalf_mul_k_mul_positiveHalf, map_mul, halfAugmentation_generator,
      mul_zero, mul_zero, mul_zero]

/-- Left multiplication by the value at `K_y` of a Laurent polynomial multiplies the functional by
the value at `q^⟨μ, y⟩`. -/
theorem weightFunctional_laurentEval_mul (y : Y) (p : K[T;T⁻¹]) (u : U) :
    weightFunctional D hq μ (laurentEval (kUnitsHom D q (.ofAdd y)) p * u) =
      laurentEval (Units.mk0 q hq ^ D.pairing μ y) p * weightFunctional D hq μ u := by
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, add_mul, add_mul, map_add, hp, hr]
  | C_mul_T n b =>
    simp only [map_mul, AlgHom.apply_laurentPolynomial_C, laurentEval_T, kUnitsHom_zpow,
      val_kUnitsHom, Algebra.algebraMap_self_apply, ← Algebra.smul_def, smul_mul_assoc, map_smul,
      weightFunctional_k_mul, smul_eq_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      ← zpow_mul, mul_comm n]
    ring

/-- The functional vanishes on `Fᵢ^(n) U` for `n ≠ 0`. -/
theorem weightFunctional_quantumDividedPower_f_mul (c : K) (i : ι) {n : ℕ} (hn : n ≠ 0) (u : U) :
    weightFunctional D hq μ (quantumDividedPower c (f D q i) n * u) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [quantumDividedPower_def, Nat.succ_eq_add_one, pow_succ', smul_mul_assoc, map_smul,
    mul_assoc, weightFunctional_f_mul, smul_zero]

/-- The functional vanishes on `U Eᵢ^(n)` for `n ≠ 0`. -/
theorem weightFunctional_mul_quantumDividedPower_e (c : K) (i : ι) {n : ℕ} (hn : n ≠ 0) (u : U) :
    weightFunctional D hq μ (u * quantumDividedPower c (e D q i) n) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [quantumDividedPower_def, Nat.succ_eq_add_one, pow_succ, mul_smul_comm, map_smul,
    ← mul_assoc, weightFunctional_mul_e, smul_zero]

end TauCeti.QuantizedEnvelopingAlgebra
