/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Algebra.Algebra.Basic
import TauCeti.Algebra.Ring.GeomSum

/-!
# Lowering a string of vectors

Let `A`, `L` and `S` be operators with `L A = χ A L + 1 - S²` and `S A = χ A S`. If
`χ A (L x) = 0`, for example if `L x = 0`, and `S x = s x`, then `L` maps `Aⁿ⁺¹ x` to a multiple of
`Aⁿ x`, and this file computes the factor. This is the rank-one calculation for a skew derivation
`L`, the braided adjoint action `A` of a generator, and the scaling `S` by a bicharacter.

## Main results

* `TauCeti.lower_iterate_succ`: `L (Aⁿ⁺¹ x) = (1 + χ + ⋯ + χⁿ) (1 - s² χⁿ) Aⁿ x`.
* `TauCeti.geom_sum_zpow_mul_one_sub_ne_zero`: the factor is not zero if `χ` and `s` are powers `pᵃ`
  and `pᵇ` of an element `p` of a division ring that is not a root of unity, `a ≠ 0` and
  `2b + an ≠ 0`.
-/

public section

open Finset

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The recursion of the lowering coefficients `(1 + χ + ⋯ + χⁿ) (1 - s² χⁿ)`. -/
private theorem lowering_coeff_succ (χ s : R) (n : ℕ) :
    χ * ((∑ k ∈ range (n + 1), χ ^ k) * (1 - s ^ 2 * χ ^ n)) + 1 -
        χ ^ (n + 1) * s * (χ ^ (n + 1) * s) =
      (∑ k ∈ range (n + 1 + 1), χ ^ k) * (1 - s ^ 2 * χ ^ (n + 1)) := by
  have h : ∑ k ∈ range (n + 1), χ ^ k + χ ^ (n + 1) = χ * ∑ k ∈ range (n + 1), χ ^ k + 1 := by
    rw [← sum_range_succ, geom_sum_succ]
  rw [sum_range_succ _ (n + 1)]
  linear_combination -h

/-- **Lowering a string.** Let `L (A y) = χ A (L y) + y - S (S y)` and `S (A y) = χ A (S y)` for
all `y`. If `χ A (L x) = 0`, for example if `L x = 0`, and `S x = s x`, then
`L (Aⁿ⁺¹ x) = (1 + χ + ⋯ + χⁿ) (1 - s² χⁿ) Aⁿ x`. -/
theorem lower_iterate_succ {A L S : M →ₗ[R] M} {χ s : R}
    (hLA : ∀ y, L (A y) = χ • A (L y) + y - S (S y)) (hSA : ∀ y, S (A y) = χ • A (S y))
    {x : M} (hL : χ • A (L x) = 0) (hS : S x = s • x) (n : ℕ) :
    L (A^[n + 1] x) =
      ((∑ k ∈ range (n + 1), χ ^ k) * (1 - s ^ 2 * χ ^ n)) • A^[n] x := by
  have hSn (n : ℕ) : S (A^[n] x) = (χ ^ n * s) • A^[n] x := by
    have h : S * A = χ • (A * S) := LinearMap.ext hSA
    simpa [pow_apply_eq_iterate, hS, smul_smul] using
      LinearMap.congr_fun (mul_pow_of_mul_eq_smul_mul h n) x
  induction n with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero_apply, hLA, hL, hS,
      map_smul, sum_range_one, pow_zero]
    module
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n + 1), hLA, ih, map_smul,
      ← Function.iterate_succ_apply' A, hSn, map_smul, hSn, ← lowering_coeff_succ]
    module

/-- The factor in `TauCeti.lower_iterate_succ` is not zero for `χ = pᵃ` and `s = pᵇ`, if the element
`p` of a division ring is not a root of unity, `a ≠ 0` and `2b + an ≠ 0`. The element `p` may be
zero. -/
theorem geom_sum_zpow_mul_one_sub_ne_zero {K : Type*} [DivisionRing K] {p : K}
    (hp : ¬IsOfFinOrder p) {a b : ℤ} (ha : a ≠ 0) {n : ℕ} (hn : 2 * b + a * n ≠ 0) :
    (∑ k ∈ range (n + 1), (p ^ a) ^ k) * (1 - (p ^ b) ^ 2 * (p ^ a) ^ n) ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) (fun h => ?_)
  · have h1 := pow_eq_one_of_geom_sum_eq_zero h
    rw [← zpow_natCast, ← zpow_mul] at h1
    exact hp (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, mul_ne_zero ha (by omega), h1⟩)
  · rw [sub_eq_zero, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h
    rcases eq_or_ne p 0 with rfl | h0
    · rcases eq_or_ne b 0 with rfl | hb
      · rw [zero_zpow (a * n) (by simpa using hn), mul_zero] at h
        exact one_ne_zero h
      · rw [zero_zpow (b * (2 : ℕ)) (by simpa using hb), zero_mul] at h
        exact one_ne_zero h
    · rw [← zpow_add₀ h0] at h
      exact hp (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, by push_cast; rwa [mul_comm b], h.symm⟩)

end TauCeti
