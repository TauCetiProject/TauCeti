/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Basic

import TauCeti.QuantumGroups.HalfAlgebra.RankOne

/-!
# The coefficient of a power of a generator in Lusztig's half algebra

Let `f` be Lusztig's half algebra over a field `K` for a symmetric braiding `χ`, with generators
`θⱼ`, and fix `i`. The linear form `(θᵢⁿ, -)` vanishes on every word other than `θᵢⁿ`. Divided by
the norm `(θᵢⁿ, θᵢⁿ)`, when this is not zero, it is the coefficient of `θᵢⁿ` in the words in the
generators (`TauCeti.halfPowerCoeff`). The coefficient of `θᵢⁿ` is therefore well defined on `f`,
although the words satisfy relations there. Left multiplication by `θⱼ`, `j ≠ i`, sends every
element to one with all these coefficients zero. Left multiplication by `θᵢ` shifts them: the
coefficient of `θᵢⁿ⁺¹` in `θᵢ x` is the coefficient of `θᵢⁿ` in `x`, if the norm of `θᵢⁿ⁺¹` is not
zero.

If the norm of `θᵢⁿ` is zero, for instance if `χᵢᵢ` is a root of unity other than `1` and `n` is
large, then `TauCeti.halfPowerCoeff χ hχ i n` is the zero form.

## Main definitions

* `TauCeti.halfPowerCoeff χ hχ i n`: the coefficient of `θᵢⁿ`, a linear form on `f`.

## Main results

* `TauCeti.halfPowerCoeff_generator_mul_of_ne`, `TauCeti.halfPowerCoeff_generator_pow_mul`: the
  effect of left multiplication by the generators.
* `TauCeti.halfPowerCoeff_generator_pow`: the values on the powers of `θᵢ`, if the norm of `θᵢⁿ` is
  not zero.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra

variable {I K : Type*} [Field K] [DecidableEq I] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)

local notation "θ" => halfGenerator χ hχ
local notation "N(" i ", " n ")" => freePairing χ (ι K i ^ n) (ι K i ^ n)

/-- The coefficient of `θᵢⁿ` in an element of Lusztig's half algebra: the pairing with `θᵢⁿ`,
divided by the norm of `θᵢⁿ`. It is zero if this norm is zero. -/
def halfPowerCoeff (i : I) (n : ℕ) : Half χ hχ →ₗ[K] K :=
  (N(i, n))⁻¹ • halfPairing χ hχ (θ i ^ n)

theorem halfPowerCoeff_apply (i : I) (n : ℕ) (x : Half χ hχ) :
    halfPowerCoeff χ hχ i n x = (N(i, n))⁻¹ * halfPairing χ hχ (θ i ^ n) x := (rfl)

/-- The coefficient of `θᵢ⁰ = 1` is the augmentation. -/
@[simp]
theorem halfPowerCoeff_zero (i : I) (x : Half χ hχ) :
    halfPowerCoeff χ hχ i 0 x = halfAugmentation χ hχ x := by
  simp [halfPowerCoeff_apply]

/-- The coefficients of the positive powers of `θᵢ` in `1` are zero. -/
@[simp]
theorem halfPowerCoeff_succ_one (i : I) (n : ℕ) : halfPowerCoeff χ hχ i (n + 1) 1 = 0 := by
  simp [halfPowerCoeff_apply]

/-- The norm of `θᵢⁿ⁺¹` is the norm of `θᵢⁿ` times `1 + χᵢᵢ + ⋯ + χᵢᵢⁿ`. -/
private theorem norm_succ (i : I) (n : ℕ) :
    N(i, n + 1) = N(i, n) * ∑ m ∈ Finset.range (n + 1), χ i i ^ m := by
  simp only [freePairing_ι_pow_ι_pow, Finset.prod_range_succ]

/-- Left multiplication by a generator other than `θᵢ` makes every coefficient of a power of `θᵢ`
zero. -/
@[simp]
theorem halfPowerCoeff_generator_mul_of_ne {i j : I} (hij : j ≠ i) (n : ℕ) (x : Half χ hχ) :
    halfPowerCoeff χ hχ i n (θ j * x) = 0 := by
  have hr : halfRemove χ hχ j (θ i ^ n) = 0 := by
    rw [← halfMk_ι, ← map_pow, halfRemove_halfMk, freeRemove_ι_pow_of_ne χ hij, map_zero]
  have hp : halfPairing χ hχ (θ i ^ n) (θ j * x) = 0 := by
    rw [halfPairing_generator_mul_right, hr, map_zero, LinearMap.zero_apply]
  simp [halfPowerCoeff_apply, hp]

/-- If the norm of `θᵢⁿ⁺¹` is not zero, then the coefficient of `θᵢⁿ⁺¹` in `θᵢ x` is the coefficient
of `θᵢⁿ` in `x`. -/
@[simp]
theorem halfPowerCoeff_succ_generator_mul {i : I} {n : ℕ} (hn : N(i, n + 1) ≠ 0) (x : Half χ hχ) :
    halfPowerCoeff χ hχ i (n + 1) (θ i * x) = halfPowerCoeff χ hχ i n x := by
  have hp : halfPairing χ hχ (θ i ^ (n + 1)) (θ i * x) =
      (∑ m ∈ Finset.range (n + 1), χ i i ^ m) * halfPairing χ hχ (θ i ^ n) x := by
    rw [halfPairing_generator_mul_right, halfRemove_generator_pow_succ, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
  rw [norm_succ] at hn
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hn
  rw [halfPowerCoeff_apply, halfPowerCoeff_apply, hp, norm_succ]
  field_simp

/-- If the norm of `θᵢⁿ` is not zero, then the coefficient of `θᵢⁿ` in `θᵢᵐ x` is the coefficient of
`θᵢⁿ⁻ᵐ` in `x` if `m ≤ n`, and zero otherwise. -/
@[simp]
theorem halfPowerCoeff_generator_pow_mul {i : I} {n : ℕ} (hn : N(i, n) ≠ 0) (m : ℕ)
    (x : Half χ hχ) :
    halfPowerCoeff χ hχ i n (θ i ^ m * x) =
      if m ≤ n then halfPowerCoeff χ hχ i (n - m) x else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp
    | succ n =>
      have hn' : N(i, n) ≠ 0 := left_ne_zero_of_mul (norm_succ χ i n ▸ hn)
      rw [halfPowerCoeff_succ_generator_mul χ hχ hn, ih hn']
      simp

/-- If the norm of `θᵢⁿ` is not zero, then the coefficient of `θᵢⁿ` in `θᵢᵐ` is `1` if `m = n`, and
zero otherwise. -/
@[simp]
theorem halfPowerCoeff_generator_pow {i : I} {n : ℕ} (hn : N(i, n) ≠ 0) (m : ℕ) :
    halfPowerCoeff χ hχ i n (θ i ^ m) = if m = n then 1 else 0 := by
  have h := halfPairing_generator_pow_aeval χ hχ i n (Polynomial.X ^ m)
  rw [Polynomial.aeval_X_pow, Polynomial.coeff_X_pow] at h
  rw [halfPowerCoeff_apply, h, inv_mul_cancel_left₀ hn]
  simp only [eq_comm]

end TauCeti
