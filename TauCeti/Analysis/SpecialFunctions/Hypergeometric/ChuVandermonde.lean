/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Chu–Vandermonde identity

For `n : ℕ`, the terminating Gauss hypergeometric series at `z = 1` is

`₂F₁(−n, b; c; 1) = (c − b)ₙ / (c)ₙ`  (DLMF 15.4.24),

whenever `(c)ₙ ≠ 0`. This is the case `a = −n` of Gauss's summation theorem; here it is proved
directly, over any topological field of characteristic zero, from the finite-sum form
`TauCeti.ordinaryHypergeometric_neg_nat_eq_sum` and the Pochhammer form of Chu–Vandermonde
`TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer`.

## Main results

* `TauCeti.ordinaryHypergeometric_neg_nat_one`: DLMF 15.4.24.
* `TauCeti.sum_choose_mul_ascPochhammer_eval`: the finite form `∑ⱼ C(n, j) (u)ⱼ (v)ₙ₋ⱼ = (u + v)ₙ`
  for commuting elements `u`, `v` of a ring.

## Implementation notes

The hypothesis is `(c)ₙ ≠ 0`, which allows `c = −m` with `m ≥ n`; then `(c)ₖ ≠ 0` for `k ≤ n`
and the series stops before Mathlib's junk inverse `0⁻¹` is reached.

## References

* NIST Digital Library of Mathematical Functions, 15.4.24, <https://dlmf.nist.gov/15.4.E24>.

The proofs are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Hypergeometric/EulerIntegral.lean` and `DLMF/Hypergeometric/Basic/GaussSeries.lean`.
-/

public section

open Finset Polynomial
open scoped Nat

namespace TauCeti

variable {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]

/-- **Chu–Vandermonde** (DLMF 15.4.24): `₂F₁(−n, b; c; 1) = (c − b)ₙ / (c)ₙ` when `(c)ₙ ≠ 0`. -/
theorem ordinaryHypergeometric_neg_nat_one (n : ℕ) (b : K) {c : K}
    (hc : (ascPochhammer K n).eval c ≠ 0) :
    ordinaryHypergeometric (-n : K) b c (1 : K) =
      (ascPochhammer K n).eval (c - b) / (ascPochhammer K n).eval c := by
  rw [ordinaryHypergeometric_neg_nat_eq_sum, eq_div_iff hc, sum_mul,
    ← sum_neg_one_pow_mul_choose_ascPochhammer]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  -- `(c)ₙ = (c)ₖ (c + k)ₙ₋ₖ`, so `(c)ₖ ≠ 0` and the `k`-th term can be cleared.
  have hadd := ascPochhammer_add_eval c k (n - k)
  rw [Nat.add_sub_of_le hk'] at hadd
  have hck : (ascPochhammer K k).eval c ≠ 0 := by
    intro h
    rw [hadd, h, zero_mul] at hc
    exact hc rfl
  have hkf : (k ! : K) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [hadd, ascPochhammer_eval_neg_natCast, one_pow, smul_eq_mul, mul_one]
  field_simp

/-- **The Chu–Vandermonde identity** for rising factorials of commuting elements of a ring. -/
theorem sum_choose_mul_ascPochhammer_eval {R : Type*} [Ring R] (n : ℕ) {u v : R}
    (h : Commute u v) :
    ∑ j ∈ range (n + 1), (n.choose j : R) * (ascPochhammer R j).eval u *
      (ascPochhammer R (n - j)).eval v = (ascPochhammer R n).eval (u + v) := by
  have asc (x : R) (k : ℕ) :
      (ascPochhammer R k).eval x = (-1) ^ k * (descPochhammer R k).eval (-x) := by
    rw [descPochhammer_eval_neg, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_mul]
  rw [asc, neg_add, ← sum_choose_mul_descPochhammer_eval n h.neg_left.neg_right, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j + (n - j) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have hs : (-1 : R) ^ n = (-1) ^ j * (-1) ^ (n - j) := by rw [← pow_add, hjn]
  rw [asc u, asc v, hs]
  rcases neg_one_pow_eq_or R j with h₁ | h₁ <;> rcases neg_one_pow_eq_or R (n - j) with h₂ | h₂ <;>
    simp [h₁, h₂]

end TauCeti
