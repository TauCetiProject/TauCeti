/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Basic

import Mathlib.Tactic.LinearCombination

/-!
# The form on products of two generators

For `i ≠ j` the products `θᵢ θⱼ` and `θⱼ θᵢ` of the half algebra have norm `1` and inner product
`χ i j`, so `α θᵢ θⱼ + β θⱼ θᵢ` has norm `α² + β² + 2 α β χ i j`. Over a field in which `2`, `3` and
`5` are not zero, the vector with `α = 3/5` and `β = 4/5` has norm `1 + (24/25) χ i j`, and it is
none of `± θᵢ θⱼ`, `± θⱼ θᵢ`.

The motivation is Lusztig's characterization of the canonical basis up to sign by almost unit norms.
In type `A₂`, where `χ i j = v⁻¹`, these two products are its elements in degree `αᵢ + αⱼ`. The
vector above suggests that the characterization fails for rational coefficients; that conclusion is
not stated here.

## Main results

* `TauCeti.halfPairing_generator_mul_generator`: the form on two products of two generators.
* `TauCeti.halfPairing_smul_add_smul_self`: the norm of `α θᵢ θⱼ + β θⱼ θᵢ`.
* `TauCeti.halfPairing_three_fifths_four_fifths`: the vector with coefficients `3/5` and `4/5`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2 and §14.2.
-/

public section

namespace TauCeti

section CommRing

variable {I R : Type*} [CommRing R] [DecidableEq I] (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)

local notation "θ" => halfGenerator χ hχ

/-- The form on two products of two generators. For words of any length on the free algebra see
`TauCeti.freePairing_prod_ofFn_prod_ofFn`. -/
theorem halfPairing_generator_mul_generator (i j k l : I) :
    halfPairing χ hχ (θ i * θ j) (θ k * θ l) =
      (if i = k then if j = l then 1 else 0 else 0) +
        if i = l then if j = k then χ i k else 0 else 0 := by
  rw [halfPairing_generator_mul_left, SigmaDerivation.leibniz, halfScale_generator,
    halfRemove_generator, halfRemove_generator]
  split_ifs <;> simp_all [add_comm]

/-- For `i ≠ j` the norm of `α θᵢ θⱼ + β θⱼ θᵢ` is `α² + β² + 2 α β χ i j`. -/
theorem halfPairing_smul_add_smul_self {i j : I} (h : i ≠ j) (α β : R) :
    halfPairing χ hχ (α • (θ i * θ j) + β • (θ j * θ i)) (α • (θ i * θ j) + β • (θ j * θ i)) =
      α ^ 2 + β ^ 2 + 2 * α * β * χ i j := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    halfPairing_generator_mul_generator, h, h.symm, hχ j i, ite_true, ite_false]
  ring

end CommRing

variable {I K : Type*} [Field K] [DecidableEq I] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)

local notation "θ" => halfGenerator χ hχ

/-- **A rational vector with norm `1 + (24/25) χ i j`.** Over a field in which `30 ≠ 0`, for
`i ≠ j`, the vector `x = (3 θᵢ θⱼ + 4 θⱼ θᵢ) / 5` has this norm, and is none of `± θᵢ θⱼ`,
`± θⱼ θᵢ`. -/
theorem halfPairing_three_fifths_four_fifths (h30 : (30 : K) ≠ 0) {i j : I} (h : i ≠ j) :
    let x := (3 / 5 : K) • (θ i * θ j) + (4 / 5 : K) • (θ j * θ i)
    halfPairing χ hχ x x = 1 + 24 / 25 * χ i j ∧ x ≠ θ i * θ j ∧ x ≠ -(θ i * θ j) ∧
      x ≠ θ j * θ i ∧ x ≠ -(θ j * θ i) := by
  intro x
  have h5 : (5 : K) ≠ 0 := fun e => h30 (by linear_combination 6 * e)
  have h24 : (24 : K) ≠ 0 := by
    have h2 : (2 : K) ≠ 0 := fun e => h30 (by linear_combination 15 * e)
    have h3 : (3 : K) ≠ 0 := fun e => h30 (by linear_combination 10 * e)
    rw [show (24 : K) = 2 ^ 3 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 3 h2) h3
  have hs := mul_inv_cancel₀ h5
  -- The inner products of `x` with the two products of generators.
  have h1 : halfPairing χ hχ x (θ i * θ j) = 3 / 5 + 4 / 5 * χ i j := by
    simp [x, halfPairing_generator_mul_generator, h, h.symm, hχ j i]
  have h2 : halfPairing χ hχ x (θ j * θ i) = 3 / 5 * χ i j + 4 / 5 := by
    simp [x, halfPairing_generator_mul_generator, h, h.symm]
  have h11 : halfPairing χ hχ (θ i * θ j) (θ i * θ j) = 1 := by
    simp [halfPairing_generator_mul_generator, h]
  have h12 : halfPairing χ hχ (θ i * θ j) (θ j * θ i) = χ i j := by
    simp [halfPairing_generator_mul_generator, h]
  have h21 : halfPairing χ hχ (θ j * θ i) (θ i * θ j) = χ i j := by
    simp [halfPairing_generator_mul_generator, h.symm, hχ j i]
  have h22 : halfPairing χ hχ (θ j * θ i) (θ j * θ i) = 1 := by
    simp [halfPairing_generator_mul_generator, h.symm]
  refine ⟨?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [halfPairing_smul_add_smul_self χ hχ h, show (25 : K) = 5 ^ 2 by norm_num]
    field_simp
    ring
  · rw [e, h11] at h1
    rw [e, h12] at h2
    exact h24 (by linear_combination (-20 : K) * h1 - 40 * h2 +
      (-4 * (3 + 4 * χ i j) - 8 * (3 * χ i j + 4)) * hs)
  · rw [e, map_neg, LinearMap.neg_apply, h11] at h1
    rw [e, map_neg, LinearMap.neg_apply, h12] at h2
    exact h24 (by linear_combination (-20 : K) * h1 + 10 * h2 +
      (-4 * (3 + 4 * χ i j) + 2 * (3 * χ i j + 4)) * hs)
  · rw [e, h21] at h1
    rw [e, h22] at h2
    exact h24 (by linear_combination (-45 : K) * h1 - 15 * h2 +
      (-9 * (3 + 4 * χ i j) - 3 * (3 * χ i j + 4)) * hs)
  · rw [e, map_neg, LinearMap.neg_apply, h21] at h1
    rw [e, map_neg, LinearMap.neg_apply, h22] at h2
    exact h24 (by linear_combination (5 : K) * h1 - 15 * h2 +
      (1 * (3 + 4 * χ i j) - 3 * (3 * χ i j + 4)) * hs)

end TauCeti
