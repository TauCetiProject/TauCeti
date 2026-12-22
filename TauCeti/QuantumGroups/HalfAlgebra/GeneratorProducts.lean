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
`χ i j`, so `α θᵢ θⱼ + β θⱼ θᵢ` has norm `α² + β² + 2 α β χ i j`. In characteristic zero, the vector
with `α = 3/5` and `β = 4/5` has norm `1 + (24/25) χ i j`, and it is none of `± θᵢ θⱼ`, `± θⱼ θᵢ`.

The motivation is Lusztig's characterization of the canonical basis up to sign by almost unit norms.
In type `A₂` these two products are its elements in degree `αᵢ + αⱼ`. The vector above suggests that
the characterization fails for rational coefficients; that conclusion is not stated here.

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

/-- The form on two products of two generators. -/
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

/-- **A rational vector of almost unit norm.** In characteristic zero, for `i ≠ j`, the vector
`x = (3 θᵢ θⱼ + 4 θⱼ θᵢ) / 5` has norm `1 + (24/25) χ i j`, and is none of `± θᵢ θⱼ`, `± θⱼ θᵢ`. -/
theorem halfPairing_three_fifths_four_fifths [CharZero K] {i j : I} (h : i ≠ j) :
    let x := (3 / 5 : K) • (θ i * θ j) + (4 / 5 : K) • (θ j * θ i)
    halfPairing χ hχ x x = 1 + 24 / 25 * χ i j ∧ x ≠ θ i * θ j ∧ x ≠ -(θ i * θ j) ∧
      x ≠ θ j * θ i ∧ x ≠ -(θ j * θ i) := by
  intro x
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
  · rw [halfPairing_smul_add_smul_self χ hχ h]
    ring
  · rw [e, h11] at h1
    rw [e, h12] at h2
    exact one_ne_zero (α := K) (by linear_combination (-5 / 6 : K) * h1 - (5 / 3 : K) * h2)
  · rw [e, map_neg, LinearMap.neg_apply, h11] at h1
    rw [e, map_neg, LinearMap.neg_apply, h12] at h2
    exact one_ne_zero (α := K) (by linear_combination (-5 / 6 : K) * h1 + (5 / 12 : K) * h2)
  · rw [e, h21] at h1
    rw [e, h22] at h2
    exact one_ne_zero (α := K) (by linear_combination (-15 / 8 : K) * h1 - (5 / 8 : K) * h2)
  · rw [e, map_neg, LinearMap.neg_apply, h21] at h1
    rw [e, map_neg, LinearMap.neg_apply, h22] at h2
    exact one_ne_zero (α := K) (by linear_combination (5 / 24 : K) * h1 - (5 / 8 : K) * h2)

end TauCeti
