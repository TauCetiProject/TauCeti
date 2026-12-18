/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots

/-!
# Shifts of a polynomial summed over a finite set, and power sums

For a finite set `T` in a ring, the power sums `S(k) = ∑_{u ∈ T} u ^ k` govern the
coefficients of `∑_{u ∈ T} F(X + u)` and of `∑_{u ∈ T} (f + u) ^ w`, compared with `|T| F` and
`|T| f ^ w`. If the power sums vanish in low degrees, the first comparison has an explicit
coefficient and, over a commutative ring, the second has none in high degrees. These are the
computations in P. Müller's polynomial proof of Burnside's theorem on permutation groups of
prime degree. In a domain, a set of nonzero elements whose cardinality is nonzero in the domain
has a nonvanishing power sum `S(k)` with `1 ≤ k ≤ |T|`.

The statements are adapted from B. Braams, `lean-POLY`
(<https://github.com/bjbraams/lean-POLY>), file `POLY/Composition/BurnsidePrime.lean`.

## Main results

* `Polynomial.coeff_sum_taylor_sub`: if `S(k) = 0` for `1 ≤ k ≤ s` and `deg F ≤ j + s + 1`, the
  coefficient of `X ^ j` in `∑_{u ∈ T} F(X + u) - |T| F` is `C(j + s + 1, s + 1) F_{j+s+1} S(s+1)`.
* `Polynomial.coeff_sum_add_C_pow_sub_eq_zero`: if `S(k) = 0` for `1 ≤ k < r` and
  `deg f · (w - k) < j` for `r ≤ k ≤ w`, the coefficient of `X ^ j` in
  `∑_{u ∈ T} (f + u) ^ w - |T| f ^ w` vanishes.
* `Finset.exists_sum_pow_ne_zero`: a set `T` of nonzero elements of a domain with `|T| ≠ 0` in
  the domain has `S(k) ≠ 0` for some `1 ≤ k ≤ |T|`.

## References

* P. Müller, *Permutation groups of prime degree, a quick proof of Burnside's theorem*,
  Arch. Math. 85 (2005), 15–17.
-/

public section

open Finset

namespace Polynomial

/-- If the power sums `S(k) = ∑_{u ∈ T} u ^ k` vanish for `1 ≤ k ≤ s` and `deg F ≤ j + s + 1`,
then the coefficient of `X ^ j` in `∑_{u ∈ T} F(X + u) - |T| F` is
`C(j + s + 1, s + 1) F_{j + s + 1} S(s + 1)`. -/
theorem coeff_sum_taylor_sub {K : Type*} [Ring K] (F : K[X]) (T : Finset K) {j s : ℕ}
    (hF : F.natDegree ≤ j + (s + 1)) (hS : ∀ k, 1 ≤ k → k < s + 1 → ∑ u ∈ T, u ^ k = 0) :
    (∑ u ∈ T, taylor u F - C (#T : K) * F).coeff j =
      ((j + (s + 1)).choose (s + 1) : K) * F.coeff (j + (s + 1)) * ∑ u ∈ T, u ^ (s + 1) := by
  have hdeg : ∀ u, (hasseDeriv j F).eval u =
      ∑ i ∈ range (s + 2), ((i + j).choose j : K) * F.coeff (i + j) * u ^ i := by
    intro u
    rw [eval_eq_sum_range' (n := s + 2) ((natDegree_hasseDeriv_le F j).trans_lt (by omega))]
    simp only [hasseDeriv_coeff]
  rw [coeff_sub, finsetSum_coeff, coeff_C_mul]
  simp only [taylor_coeff, hdeg]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_range_succ, sum_range_succ', sum_eq_zero fun i hi ↦ by
    rw [hS (i + 1) (by omega) (by simp only [mem_range] at hi; omega), mul_zero]]
  simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, sum_const, nsmul_eq_mul,
    mul_one]
  rw [add_comm (s + 1) j, Nat.choose_symm_add, ← Nat.cast_comm, add_sub_cancel_left]

/-- If the power sums `S(k) = ∑_{u ∈ T} u ^ k` vanish for `1 ≤ k < r`, and
`deg f · (w - k) < j` for `r ≤ k ≤ w`, then the coefficient of `X ^ j` in
`∑_{u ∈ T} (f + u) ^ w - |T| f ^ w` vanishes. -/
theorem coeff_sum_add_C_pow_sub_eq_zero {K : Type*} [CommRing K] (f : K[X]) (T : Finset K)
    {w j r : ℕ} (hS : ∀ k, 1 ≤ k → k < r → ∑ u ∈ T, u ^ k = 0)
    (hdeg : ∀ k, r ≤ k → k ≤ w → f.natDegree * (w - k) < j) :
    (∑ u ∈ T, (f + C u) ^ w - C (#T : K) * f ^ w).coeff j = 0 := by
  have hexp : ∑ u ∈ T, (f + C u) ^ w - C (#T : K) * f ^ w =
      ∑ k ∈ range w, C ((∑ u ∈ T, u ^ (k + 1)) * (w.choose (k + 1) : K)) *
        f ^ (w - (k + 1)) := by
    simp only [add_comm f, add_pow, sum_comm (s := T), sum_range_succ', pow_zero, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, sum_add_distrib, sum_const,
      nsmul_eq_mul, map_natCast, add_sub_cancel_right]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [map_pow, map_natCast]
    ring
  rw [hexp, finsetSum_coeff]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [mem_range] at hk
  rw [coeff_C_mul]
  rcases Nat.lt_or_ge (k + 1) r with hkr | hkr
  · rw [hS (k + 1) (by omega) hkr, zero_mul, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_pow_le.trans_lt ?_), mul_zero]
    rw [mul_comm]
    exact hdeg (k + 1) hkr (by omega)

end Polynomial

namespace Finset

open Polynomial

/-- A set `T` of nonzero elements of a domain whose cardinality is nonzero in the domain has a
nonvanishing power sum `∑_{u ∈ T} u ^ k` with `1 ≤ k ≤ |T|`. In characteristic `p > 0` the
condition on the cardinality says that `T` is nonempty and `p ∤ |T|`. -/
theorem exists_sum_pow_ne_zero {R : Type*} [CommRing R] [IsDomain R] {T : Finset R}
    (h0 : (0 : R) ∉ T) (hT : (#T : R) ≠ 0) :
    ∃ k, 1 ≤ k ∧ k ≤ #T ∧ ∑ u ∈ T, u ^ k ≠ 0 := by
  by_contra! h
  -- Summing `P = ∏_{u ∈ T} (X - u)` over its roots gives `|T| P(0) = 0`.
  set P : R[X] := ∏ u ∈ T, (X - C u)
  have hPdeg : P.natDegree = #T := by
    rw [natDegree_prod_of_monic _ _ fun u _ ↦ monic_X_sub_C u]
    simp
  have hsum : ∑ u ∈ T, P.eval u = 0 :=
    sum_eq_zero fun u hu ↦ by rw [eval_prod]; exact prod_eq_zero hu (by simp)
  have hev : ∀ u, P.eval u = ∑ i ∈ range (#T + 1), P.coeff i * u ^ i :=
    fun u ↦ eval_eq_sum_range' (by omega) u
  simp only [hev] at hsum
  rw [sum_comm] at hsum
  simp only [← mul_sum] at hsum
  rw [sum_range_succ', sum_eq_zero fun i hi ↦ by
    rw [h (i + 1) (by omega) (by simp only [mem_range] at hi; omega), mul_zero]] at hsum
  simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one, zero_add] at hsum
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_prod, prod_ne_zero_iff]
    intro u hu
    rw [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    rintro rfl
    exact h0 hu
  exact mul_ne_zero hP0 hT hsum

end Finset
