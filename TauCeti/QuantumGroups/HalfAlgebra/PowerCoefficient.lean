/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Basic

/-!
# The coefficient of a power of a generator in Lusztig's half algebra

Let `f` be Lusztig's half algebra over a field `K` for a symmetric braiding `χ`, with generators
`θⱼ`, and fix `i`. The linear form `(θᵢⁿ, -)` vanishes on every word other than `θᵢⁿ`. Divided by
the norm `(θᵢⁿ, θᵢⁿ)`, when this is not zero, it is the coefficient of `θᵢⁿ` in the words in the
generators (`TauCeti.halfPowerCoeff`). The coefficient of `θᵢⁿ` is therefore well defined on `f`,
although the words satisfy relations there. Left multiplication by `θⱼ`, `j ≠ i`, sends every
element to one with all these coefficients zero, and left multiplication by `θᵢ` shifts them.

If the norm of `θᵢⁿ` is zero, for instance if `χᵢᵢ` is a root of unity other than `1` and `n` is
large, then `TauCeti.halfPowerCoeff χ hχ i n` is the zero form.

## Main definitions

* `TauCeti.halfPowerCoeff χ hχ i n`: the coefficient of `θᵢⁿ`, a linear form on `f`.

## Main results

* `TauCeti.halfPowerCoeff_generator_mul_of_ne`, `TauCeti.halfPowerCoeff_generator_pow_mul`: the
  effect of left multiplication by the generators.
* `TauCeti.halfPowerCoeff_generator_pow`: the values on the powers of `θᵢ`.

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

private theorem halfRemove_generator_pow_succ (i : I) (n : ℕ) :
    halfRemove χ hχ i (θ i ^ (n + 1)) = (∑ m ∈ Finset.range (n + 1), χ i i ^ m) • θ i ^ n := by
  rw [← halfMk_ι, ← map_pow, halfRemove_halfMk, freeRemove_ι_pow_succ, map_smul, map_pow]

/-- Left multiplication by a generator other than `θᵢ` makes every coefficient of a power of `θᵢ`
zero. -/
theorem halfPowerCoeff_generator_mul_of_ne {i j : I} (hij : j ≠ i) (n : ℕ) (x : Half χ hχ) :
    halfPowerCoeff χ hχ i n (θ j * x) = 0 := by
  rw [halfPowerCoeff_apply, (isSymm_halfPairing χ hχ).eq, halfPairing_generator_mul_left,
    ← halfMk_ι χ hχ i, ← map_pow, halfRemove_halfMk, freeRemove_ι_pow_of_ne χ hij, map_zero,
    map_zero, mul_zero]

/-- Left multiplication by `θᵢ` shifts the coefficients of the powers of `θᵢ`. -/
theorem halfPowerCoeff_succ_generator_mul {i : I} {n : ℕ} (hn : N(i, n + 1) ≠ 0) (x : Half χ hχ) :
    halfPowerCoeff χ hχ i (n + 1) (θ i * x) = halfPowerCoeff χ hχ i n x := by
  have h : N(i, n + 1) = N(i, n) * ∑ m ∈ Finset.range (n + 1), χ i i ^ m := by
    simp only [freePairing_ι_pow_ι_pow, Finset.prod_range_succ]
  have hs : ∑ m ∈ Finset.range (n + 1), χ i i ^ m ≠ 0 := fun h0 => hn (by rw [h, h0, mul_zero])
  simp only [halfPowerCoeff_apply]
  rw [(isSymm_halfPairing χ hχ).eq, halfPairing_generator_mul_left, halfRemove_generator_pow_succ,
    map_smul, smul_eq_mul, (isSymm_halfPairing χ hχ).eq, h, mul_inv, mul_assoc,
    inv_mul_cancel_left₀ hs]

/-- Left multiplication by `θᵢᵐ` shifts the coefficients of the powers of `θᵢ` by `m`. -/
theorem halfPowerCoeff_generator_pow_mul {i : I} (hi : ∀ n, N(i, n) ≠ 0) (n m : ℕ) (x : Half χ hχ) :
    halfPowerCoeff χ hχ i n (θ i ^ m * x) =
      if m ≤ n then halfPowerCoeff χ hχ i (n - m) x else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp
    | succ n =>
      rw [halfPowerCoeff_succ_generator_mul χ hχ (hi _), ih]
      simp

/-- The coefficients of the powers of `θᵢ` in a power of `θᵢ`. -/
theorem halfPowerCoeff_generator_pow {i : I} (hi : ∀ n, N(i, n) ≠ 0) (n m : ℕ) :
    halfPowerCoeff χ hχ i n (θ i ^ m) = if m = n then 1 else 0 := by
  have h := halfPowerCoeff_generator_pow_mul χ hχ hi n m 1
  rw [mul_one] at h
  rw [h]
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hmn)
    rw [ite_eq_left hmn.le, ite_eq_right hmn.ne, hk, halfPowerCoeff_apply, halfPairing_one_right,
      map_pow (halfAugmentation χ hχ)]
    simp
  · simp
  · rw [ite_eq_right hmn.not_ge, ite_eq_right hmn.ne']

end TauCeti
