/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Verma
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.TorusCommutation

/-!
# The highest-weight functional of a weight

Let `U = U_q(D)` over a field, with `q ≠ 0`, let `f` be Lusztig's algebra with augmentation `ε`, and
let `μ` be a weight. The triangular decomposition gives a linear functional `p : U → K` with

`p (x(F) K_w z(E)) = ε(x) q^⟨μ, w⟩ ε(z)`.

It is the composite of the projection `highestProj : U → f` with `ε`. This file proves the rules
`p (Fᵢ u) = 0`, `p (K_y u) = q^⟨μ, y⟩ p u` and `p (u Eᵢ) = 0`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weightFunctional`: the functional `p`.

## Main results

* `weightFunctional_f_mul`, `weightFunctional_k_mul`, `weightFunctional_mul_e`: the three rules.
* `weightFunctional_laurentEval_mul`: the rule for a Laurent polynomial in `K_y`, for instance a
  toral binomial.
-/

public section

open LaurentPolynomial

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K}

local notation "ε" => halfAugmentation (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "U" => QuantizedEnvelopingAlgebra D q

/-- The functional on `U` with `x(F) K_w z(E) ↦ ε(x) q^⟨μ, w⟩ ε(z)`: the projection `highestProj`
to Lusztig's algebra, followed by the augmentation. -/
def weightFunctional (hq : q ≠ 0) (μ : X) : U →ₗ[K] K :=
  (halfAugmentation _ _).toLinearMap ∘ₗ highestProj D q hq μ

variable (hq : q ≠ 0) (μ : X)

theorem weightFunctional_apply (u : U) :
    weightFunctional D hq μ u = ε (highestProj D q hq μ u) :=
  (rfl)

/-- The value of the functional on a triangular monomial. -/
@[simp]
theorem weightFunctional_negativeHalf_mul_k_mul_positiveHalf (x : H) (w : Y) (z : H) :
    weightFunctional D hq μ (negativeHalf D q x * (k D q w * positiveHalf D q z)) =
      ε x * (q ^ D.pairing μ w * ε z) := by
  rw [weightFunctional_apply, highestProj_mon, map_smul, smul_eq_mul, mul_comm]

/-- The functional is `1` at `1`. -/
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
    have h : f D q i * (negativeHalf D q x * (k D q w * positiveHalf D q z)) =
        negativeHalf D q (halfGenerator _ _ i * x) * (k D q w * positiveHalf D q z) := by
      rw [map_mul, negativeHalf_generator, mul_assoc]
    rw [h, weightFunctional_negativeHalf_mul_k_mul_positiveHalf]
    simp

/-- Left multiplication by `K_y` multiplies the functional by `q^⟨μ, y⟩`. -/
@[simp]
theorem weightFunctional_k_mul (y : Y) (u : U) :
    weightFunctional D hq μ (k D q y * u) = q ^ D.pairing μ y * weightFunctional D hq μ u := by
  induction u using triangular_induction hq with
  | zero => simp
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | smul c a ha => rw [mul_smul_comm, map_smul, ha, map_smul, mul_smul_comm]
  | mon x w z =>
    have h : k D q y * (negativeHalf D q x * (k D q w * positiveHalf D q z)) =
        negativeHalf D q (halfScale _ _ (torusScale D q y) x) *
          (k D q (y + w) * positiveHalf D q z) := by
      rw [← mul_assoc, k_mul_negativeHalf, mul_assoc, ← mul_assoc (k D q y), k_mul_k]
    rw [h]
    simp [halfAugmentation_halfScale, zpow_add₀ hq, mul_left_comm, mul_assoc]

/-- The functional vanishes on `U Eᵢ`. -/
@[simp]
theorem weightFunctional_mul_e (i : ι) (u : U) : weightFunctional D hq μ (u * e D q i) = 0 := by
  rw [weightFunctional_apply, highestProj_mul_e, map_zero]

/-- Left multiplication by the value at `K_y` of a Laurent polynomial multiplies the functional by
the value at `q^⟨μ, y⟩`. -/
theorem weightFunctional_laurentEval_mul (y : Y) (p : K[T;T⁻¹]) (u : U) :
    weightFunctional D hq μ (laurentEval (kUnitsHom D q (.ofAdd y)) p * u) =
      laurentEval (Units.mk0 q hq ^ D.pairing μ y) p * weightFunctional D hq μ u := by
  let ψ : K[T;T⁻¹] →ₗ[K] K := weightFunctional D hq μ ∘ₗ LinearMap.mulRight K u ∘ₗ
    (laurentEval (kUnitsHom D q (.ofAdd y))).toLinearMap
  have hψ (r : K[T;T⁻¹]) :
      ψ r = weightFunctional D hq μ (laurentEval (kUnitsHom D q (.ofAdd y)) r * u) := rfl
  have hT (r : K[T;T⁻¹]) : laurentEval (kUnitsHom D q (.ofAdd y)) (T 1 * r) * u =
      k D q y * (laurentEval (kUnitsHom D q (.ofAdd y)) r * u) := by
    rw [map_mul, laurentEval_T_one, val_kUnitsHom, mul_assoc]
  have h := map_smul_eq_laurentEval_smul (Units.mk0 q hq ^ D.pairing μ y) ψ (fun r => by
    rw [hψ, hψ, smul_eq_mul, hT, weightFunctional_k_mul]
    simp) p 1
  simpa [hψ] using h

/-- The functional vanishes on `Fᵢ^(n) U` for `n ≠ 0`. -/
@[simp]
theorem weightFunctional_quantumDividedPower_f_mul (c : K) (i : ι) {n : ℕ} (hn : n ≠ 0) (u : U) :
    weightFunctional D hq μ (quantumDividedPower c (f D q i) n * u) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [quantumDividedPower_def, Nat.succ_eq_add_one, pow_succ', smul_mul_assoc, map_smul,
    mul_assoc, weightFunctional_f_mul, smul_zero]

/-- The functional vanishes on `U Eᵢ^(n)` for `n ≠ 0`. -/
@[simp]
theorem weightFunctional_mul_quantumDividedPower_e (c : K) (i : ι) {n : ℕ} (hn : n ≠ 0) (u : U) :
    weightFunctional D hq μ (u * quantumDividedPower c (e D q i) n) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [quantumDividedPower_def, Nat.succ_eq_add_one, pow_succ, mul_smul_comm, map_smul,
    ← mul_assoc, weightFunctional_mul_e, smul_zero]

end TauCeti.QuantizedEnvelopingAlgebra
