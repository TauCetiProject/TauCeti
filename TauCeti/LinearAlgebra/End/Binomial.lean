/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Powers on a generalized eigenspace for the eigenvalue one

A bound on the nilpotence degree of `u - 1` at a vector truncates the
binomial expansion at that vector. Over a ring with binomial coefficients
in its polynomial ring, each linear coordinate is polynomial in the exponent.
-/

public section

open Polynomial

namespace Module.End

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The binomial sum for the orbit of a vector stops at the first vanishing power. -/
theorem pow_apply_eq_sum_choose_of_sub_one_pow_apply_eq_zero (u : End R V)
    (v : V) {d : ℕ} (hd : ((u - 1) ^ d) v = 0)
    (n : ℕ) : (u ^ n) v = ∑ k ∈ Finset.range d, n.choose k • (((u - 1) ^ k) v) := by
  have he := (Commute.one_right (u - 1)).add_pow n
  simp only [sub_add_cancel, one_pow, mul_one, ← nsmul_eq_mul'] at he
  rw [he, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ ↦ rfl)
  · intro k _ hk
    have hdk : d ≤ k := not_lt.mp (mt Finset.mem_range.mpr hk)
    have hz : ((u - 1) ^ k) v = 0 := (u - 1).iterateKer.monotone hdk hd
    rw [hz, smul_zero]
  · intro k _ hk
    simp only [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (show n < k by omega), zero_smul]

/-- Each linear coordinate of this orbit is polynomial in the exponent. -/
theorem exists_polynomial_pow_apply_of_sub_one_pow_apply_eq_zero
    [BinomialRing R] [BinomialRing R[X]] (u : End R V) (v : V) {d : ℕ}
    (hd : ((u - 1) ^ d) v = 0)
    (ℓ : V →ₗ[R] R) :
    ∃ p : R[X], ∀ n : ℕ, p.eval (n : R) = ℓ ((u ^ n) v) := by
  refine ⟨∑ k ∈ Finset.range d, Ring.choose (X : R[X]) k * C (ℓ (((u - 1) ^ k) v)), fun n ↦ ?_⟩
  rw [eval_finsetSum, pow_apply_eq_sum_choose_of_sub_one_pow_apply_eq_zero u v hd n,
    map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_mul, eval_C, map_nsmul, nsmul_eq_mul]
  congr 1
  rw [← coe_evalRingHom, Ring.map_choose, coe_evalRingHom, eval_X, Ring.choose_natCast]

end Module.End
