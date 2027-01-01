/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Polynomial.AdjustedCriticalOrbit
public import TauCeti.NumberTheory.ArithmeticFunction.Moebius.Quotient
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.Divisors.RigidDivisibility

/-!
# Stoll's lemma on the critical orbit of `t ^ 2 + a`

For `a : ℤ` with `-a` not a square, the critical orbit `x n = f^[n] 0` of `f t = t ^ 2 + a` has
nonzero terms and is rigidly divisible: if `m` is the least positive index with `p ∣ x m` and `e` is
the exponent of `p` in `x m`, then `x (m + j) ≡ x j` modulo `p ^ (e + 1)` for `j ≥ 1`. Stoll's
adjusted critical orbit `c = adjustedCriticalOrbit (X ^ 2 + C a) 0 0` satisfies `c 1 = -a` and
`c n = x n` for `n ≠ 1`; it has the same absolute values as `x`. Hence the terms of `c` are
products over divisors of pairwise coprime integers, the Möbius quotients `mobiusQuotient c n`.

## Main results

* `TauCeti.iterate_sq_add_ne_zero`: the critical orbit of `t ^ 2 + a` does not vanish.
* `TauCeti.exists_padicValInt_iterate_sq_add_eq_ite`,
  `TauCeti.exists_factorization_natAbs_iterate_sq_add_eq_ite`: the valuations along the orbit.
* `TauCeti.exists_padicValInt_adjustedCriticalOrbit_eq_ite`: the valuations along Stoll's
  adjusted critical orbit.
* `TauCeti.exists_prod_divisors_eq_adjustedCriticalOrbit_isCoprime`: Stoll's lemma, for Stoll's
  adjusted critical orbit (`c 1 = -a`).
* `TauCeti.cast_eq_mobiusQuotient_of_prod_divisors_eq_adjustedCriticalOrbit`: such factors are the
  Möbius quotients of Stoll's adjusted critical orbit.

## References

* M. Stoll, *Galois groups over ℚ of some iterated polynomials*, Arch. Math. (Basel) 59 (1992),
  239–244, Lemma 1.1.
-/

public section

open Polynomial

namespace TauCeti

section Orbit

variable {R : Type*} [CommRing R] {a : R} {x : ℕ → R}

/-- Along a sequence with `x (n + 1) = x n ^ 2 + a`, a congruence `x i ≡ x j` modulo `N`
propagates to `x (i + k) ≡ x (j + k)`. -/
theorem dvd_sub_add_of_sq_add (hx : ∀ n, x (n + 1) = x n ^ 2 + a) {N : R} {i j : ℕ}
    (h : N ∣ x i - x j) (k : ℕ) : N ∣ x (i + k) - x (j + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← add_assoc, ← add_assoc, hx, hx, show x (i + k) ^ 2 + a - (x (j + k) ^ 2 + a) =
      (x (i + k) - x (j + k)) * (x (i + k) + x (j + k)) by ring]
    exact ih.mul_right _

/-- A sequence with `x 0 = 0` and `x (n + 1) = x n ^ 2 + a` is periodic modulo `N` from the
index `1` on, with period `m`, as soon as `N ∣ x m ^ 2`. -/
theorem dvd_sub_mul_add_of_sq_add (hx : ∀ n, x (n + 1) = x n ^ 2 + a) (h0 : x 0 = 0)
    {N : R} {m : ℕ} (hN : N ∣ x m ^ 2) (q j : ℕ) : N ∣ x (q * m + (j + 1)) - x (j + 1) := by
  have hx1 : x 1 = a := by simpa [h0] using hx 0
  have h1 : N ∣ x (m + 1) - x 1 := by
    rw [hx m, hx1]
    simpa using hN
  induction q with
  | zero => simp
  | succ q ih =>
    have h2 := dvd_sub_add_of_sq_add hx h1 (q * m + j)
    rw [show m + 1 + (q * m + j) = (q + 1) * m + (j + 1) by ring,
      show 1 + (q * m + j) = q * m + (j + 1) by ring] at h2
    simpa using dvd_add h2 ih

end Orbit

/-- For a sequence with `x 0 = 0` and `x (n + 1) = x n ^ 2 + a`, and `m` the least positive
index with `p ∣ x m`, the `p`-adic valuation of `x n`, for `n ≥ 1`, is that of `x m` when `m ∣ n`
and `0` otherwise. -/
theorem padicValInt_eq_ite_of_sq_add {a : ℤ} {x : ℕ → ℤ} (hx : ∀ n, x (n + 1) = x n ^ 2 + a)
    (h0 : x 0 = 0)
    {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m) (hpm : (p : ℤ) ∣ x m)
    (hmin : ∀ k, 0 < k → k < m → ¬ (p : ℤ) ∣ x k) (n : ℕ) (hn : 0 < n) :
    padicValInt p (x n) = if m ∣ n then padicValInt p (x m) else 0 := by
  obtain ⟨q, j, hj, rfl⟩ : ∃ q j, j < m ∧ n = q * m + (j + 1) :=
    ⟨(n - 1) / m, (n - 1) % m, Nat.mod_lt _ hm, by rw [← add_assoc, Nat.div_add_mod']; omega⟩
  have hdiv : m ∣ q * m + (j + 1) ↔ j + 1 = m := by
    rw [Nat.dvd_add_right (dvd_mul_left m q)]
    exact ⟨fun h ↦ le_antisymm (by omega) (Nat.le_of_dvd (by omega) h), fun h ↦ h ▸ dvd_rfl⟩
  by_cases hjm : j + 1 = m
  swap
  · simp only [mt hdiv.1 hjm, ↓reduceIte]
    exact padicValInt.eq_zero_of_not_dvd fun h ↦ hmin (j + 1) (by omega) (by omega) (by
      simpa using dvd_sub h (dvd_sub_mul_add_of_sq_add hx h0 (dvd_pow hpm two_ne_zero) q j))
  simp only [hdiv.2 hjm, ↓reduceIte]
  by_cases hm0 : x m = 0
  · have h := dvd_sub_mul_add_of_sq_add hx h0 (N := 0) (m := m) (by simp [hm0]) q j
    rw [zero_dvd_iff, sub_eq_zero, hjm] at h
    rw [hjm, h]
  have he : 1 ≤ padicValInt p (x m) :=
    ((padicValInt_dvd_iff 1 (x m)).1 (by simpa using hpm)).resolve_left hm0
  have hN : (p : ℤ) ^ (padicValInt p (x m) + 1) ∣ x m ^ 2 := by
    refine (pow_dvd_pow (p : ℤ) (show _ + 1 ≤ padicValInt p (x m) * 2 by omega)).trans ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (padicValInt_dvd _) 2
  have hper := dvd_sub_mul_add_of_sq_add hx h0 hN q j
  rw [hjm] at hper ⊢
  have h1 : (p : ℤ) ^ padicValInt p (x m) ∣ x (q * m + m) := by
    simpa using dvd_add ((pow_dvd_pow (p : ℤ) (Nat.le_succ _)).trans hper)
      (padicValInt_dvd (x m))
  have h2 : ¬ (p : ℤ) ^ (padicValInt p (x m) + 1) ∣ x (q * m + m) := fun h ↦ by
    have h3 := ((padicValInt_dvd_iff _ (x m)).1 (by simpa using dvd_sub h hper)).resolve_left
      hm0
    omega
  have hy : x (q * m + m) ≠ 0 := fun h ↦ h2 (by rw [h]; exact dvd_zero _)
  have h4 := ((padicValInt_dvd_iff _ _).1 h1).resolve_left hy
  have h5 : ¬ padicValInt p (x m) + 1 ≤ padicValInt p (x (q * m + m)) :=
    fun h ↦ h2 ((padicValInt_dvd_iff _ _).2 (Or.inr h))
  omega


/-- If `-a` is not a square, the critical orbit of `t ^ 2 + a` has no zero after its start. -/
theorem iterate_sq_add_ne_zero {a : ℤ} (ha : ¬IsSquare (-a)) {n : ℕ} (hn : 0 < n) :
    (fun t : ℤ ↦ t ^ 2 + a)^[n] 0 ≠ 0 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Function.iterate_succ_apply']
    intro h
    exact ha ⟨(fun t : ℤ ↦ t ^ 2 + a)^[k] 0, by linear_combination -h⟩

/-- A prime `p` dividing some term `x n` with `n ≥ 1` of the critical orbit `x` of `t ^ 2 + a`
has an index `m ≥ 1` such that, for `n ≥ 1`, the `p`-adic valuation of `x n` is that
of `x m` when `m ∣ n`, and `0` otherwise. -/
theorem exists_padicValInt_iterate_sq_add_eq_ite {a : ℤ} {p : ℕ} (hp : p.Prime)
    (hdvd : ∃ n, 0 < n ∧ (p : ℤ) ∣ (fun t : ℤ ↦ t ^ 2 + a)^[n] 0) :
    ∃ m, 0 < m ∧ (p : ℤ) ∣ (fun t : ℤ ↦ t ^ 2 + a)^[m] 0 ∧
      ∀ n, 0 < n → padicValInt p ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0) =
        if m ∣ n then padicValInt p ((fun t : ℤ ↦ t ^ 2 + a)^[m] 0) else 0 := by
  classical
  have := Fact.mk hp
  have hs : ∀ n, (fun t : ℤ ↦ t ^ 2 + a)^[n + 1] 0 = ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0) ^ 2 + a :=
    fun n ↦ Function.iterate_succ_apply' _ n 0
  exact ⟨Nat.find hdvd, (Nat.find_spec hdvd).1, (Nat.find_spec hdvd).2, fun n hn ↦
    padicValInt_eq_ite_of_sq_add (x := fun n ↦ (fun t : ℤ ↦ t ^ 2 + a)^[n] 0) hs rfl
      (Nat.find_spec hdvd).1 (Nat.find_spec hdvd).2
      (fun _ hk hkm hpk ↦ Nat.find_min hdvd hkm ⟨hk, hpk⟩) n hn⟩

/-- If `-a` is not a square, a prime `p` dividing some term `x n` with `n ≥ 1` of the critical
orbit `x` of `t ^ 2 + a` has an index `m ≥ 1` such that, for `n ≥ 1`, the exponent of `p` in
`|x n|` is that
in `|x m|` when `m ∣ n`, and `0` otherwise. -/
theorem exists_factorization_natAbs_iterate_sq_add_eq_ite {a : ℤ} (ha : ¬IsSquare (-a))
    {p : ℕ} (hp : p.Prime) (hdvd : ∃ n, 0 < n ∧ p ∣ ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0).natAbs) :
    ∃ m, 0 < m ∧ 0 < ((fun t : ℤ ↦ t ^ 2 + a)^[m] 0).natAbs.factorization p ∧
      ∀ n, 0 < n → ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0).natAbs.factorization p =
        if m ∣ n then ((fun t : ℤ ↦ t ^ 2 + a)^[m] 0).natAbs.factorization p else 0 := by
  obtain ⟨n, hn, hpn⟩ := hdvd
  obtain ⟨m, hm, hpm, hv⟩ := exists_padicValInt_iterate_sq_add_eq_ite hp
    ⟨n, hn, Int.ofNat_dvd_left.2 hpn⟩
  refine ⟨m, hm, hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.2 (iterate_sq_add_ne_zero ha hm))
    (Int.ofNat_dvd_left.1 hpm), fun k hk ↦ ?_⟩
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  -- The integer valuation is the valuation of the absolute value.
  simpa [padicValInt] using hv k hk

/-- The adjusted critical orbit of `t ^ 2 + a`, with first term `-a`, has the same absolute
values as the critical orbit. -/
theorem natAbs_adjustedCriticalOrbit (a : ℤ) (n : ℕ) :
    (adjustedCriticalOrbit (X ^ 2 + C a : ℤ[X]) 0 0 n).natAbs =
      ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0).natAbs := by
  rw [adjustedCriticalOrbit_X_sq_add_C]
  split_ifs with h
  · subst h
    simp
  · rfl

/-- If `-a` is not a square, Stoll's adjusted critical orbit of `t ^ 2 + a` does not vanish at
positive indices. -/
theorem adjustedCriticalOrbit_X_sq_add_C_ne_zero {a : ℤ} (ha : ¬IsSquare (-a)) {n : ℕ}
    (hn : 0 < n) : adjustedCriticalOrbit (X ^ 2 + C a : ℤ[X]) 0 0 n ≠ 0 := by
  rw [← Int.natAbs_ne_zero, natAbs_adjustedCriticalOrbit, Int.natAbs_ne_zero]
  exact iterate_sq_add_ne_zero ha hn

/-- Let `c = adjustedCriticalOrbit (X ^ 2 + C a) 0 0`. A prime `p` dividing some
`c n`, `n ≥ 1`, has an index `m ≥ 1` such that, for `n ≥ 1`, the `p`-adic valuation of `c n` is
that of `c m` when `m ∣ n`, and `0` otherwise. -/
theorem exists_padicValInt_adjustedCriticalOrbit_eq_ite {a : ℤ} {p : ℕ} (hp : p.Prime)
    (hdvd : ∃ n, 0 < n ∧ (p : ℤ) ∣ adjustedCriticalOrbit (X ^ 2 + C a : ℤ[X]) 0 0 n) :
    ∃ m, 0 < m ∧ (p : ℤ) ∣ adjustedCriticalOrbit (X ^ 2 + C a : ℤ[X]) 0 0 m ∧
      ∀ n, 0 < n → padicValInt p (adjustedCriticalOrbit (X ^ 2 + C a : ℤ[X]) 0 0 n) =
        if m ∣ n then padicValInt p (adjustedCriticalOrbit (X ^ 2 + C a : ℤ[X]) 0 0 m)
        else 0 := by
  let x : ℕ → ℤ := fun n ↦ (fun t : ℤ ↦ t ^ 2 + a)^[n] 0
  let c : ℕ → ℤ := adjustedCriticalOrbit (X ^ 2 + C a : ℤ[X]) 0 0
  have habs : ∀ n, (c n).natAbs = (x n).natAbs := natAbs_adjustedCriticalOrbit a
  have hd : ∀ n, (p : ℤ) ∣ c n ↔ (p : ℤ) ∣ x n := fun n ↦ by
    rw [Int.ofNat_dvd_left, Int.ofNat_dvd_left, habs]
  have hv : ∀ n, padicValInt p (c n) = padicValInt p (x n) := fun n ↦ by
    -- Both integer valuations depend only on the absolute values.
    simp only [padicValInt, habs n]
  obtain ⟨n, hn, hpn⟩ := hdvd
  obtain ⟨m, hm, hpm, h⟩ := exists_padicValInt_iterate_sq_add_eq_ite hp ⟨n, hn, (hd n).1 hpn⟩
  refine ⟨m, hm, (hd m).2 hpm, fun k hk ↦ ?_⟩
  rw [hv, hv]
  exact h k hk

/-- **Stoll's lemma.** Let `c = adjustedCriticalOrbit (X ^ 2 + C a) 0 0`, the adjusted critical
orbit of `t ^ 2 + a`. If `-a` is not a square, the terms of `c` are products over divisors of
pairwise coprime integers. -/
theorem exists_prod_divisors_eq_adjustedCriticalOrbit_isCoprime {a : ℤ} (ha : ¬IsSquare (-a)) :
    ∃ b : ℕ → ℤ,
      (∀ n, 0 < n → ∏ d ∈ n.divisors, b d = adjustedCriticalOrbit (X ^ 2 + C a : ℤ[X]) 0 0 n) ∧
      ∀ m n, m ≠ n → IsCoprime (b m) (b n) := by
  obtain ⟨bN, hprod, hcop⟩ := exists_prod_divisors_eq_coprime_of_rigid
    (c := fun n ↦ ((fun t : ℤ ↦ t ^ 2 + a)^[n] 0).natAbs)
    (fun n hn ↦ Int.natAbs_ne_zero.2 (iterate_sq_add_ne_zero ha hn))
    (fun _ hp h ↦ exists_factorization_natAbs_iterate_sq_add_eq_ite ha hp h)
  obtain ⟨b, hnat, hb⟩ := exists_prod_divisors_eq_of_prod_divisors_eq_natAbs
    (x := adjustedCriticalOrbit (X ^ 2 + C a : ℤ[X]) 0 0)
    (fun n hn ↦ adjustedCriticalOrbit_X_sq_add_C_ne_zero ha hn)
    (fun n hn ↦ (hprod n hn).trans (natAbs_adjustedCriticalOrbit a n).symm)
  refine ⟨b, hb, fun m n hmn ↦ ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, hnat, hnat]
  exact hcop m n hmn

/-- Let `c = adjustedCriticalOrbit (X ^ 2 + C a) 0 0`, the adjusted critical orbit of
`t ^ 2 + a`. If `-a` is not a square, a sequence whose products over divisors are the terms of
`c` is the sequence of Möbius quotients of `c`. -/
theorem cast_eq_mobiusQuotient_of_prod_divisors_eq_adjustedCriticalOrbit {a : ℤ}
    (ha : ¬IsSquare (-a)) {b : ℕ → ℤ}
    (hb : ∀ n, 0 < n → ∏ d ∈ n.divisors, b d =
      adjustedCriticalOrbit (X ^ 2 + C a : ℤ[X]) 0 0 n) {n : ℕ}
    (hn : 0 < n) :
    (b n : ℚ) = mobiusQuotient
      (fun k ↦ (Int.cast (adjustedCriticalOrbit (X ^ 2 + C a : ℤ[X]) 0 0 k) : ℚ)) n := by
  have hb0 : ∀ k, 0 < k → b k ≠ 0 := fun k hk h ↦
    adjustedCriticalOrbit_X_sq_add_C_ne_zero ha hk
      (by rw [← hb k hk]; exact Finset.prod_eq_zero (Nat.mem_divisors_self k hk.ne') h)
  rw [mobiusQuotient_eq_prod_divisorsAntidiagonal]
  exact ((ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero
    (f := fun k ↦ (b k : ℚ))
    (g := fun k ↦ (Int.cast (adjustedCriticalOrbit (X ^ 2 + C a : ℤ[X]) 0 0 k) : ℚ))
    (fun k hk ↦ by exact_mod_cast hb0 k hk)
    (fun k hk ↦ by exact_mod_cast adjustedCriticalOrbit_X_sq_add_C_ne_zero ha hk)).1
    (fun k hk ↦ by exact_mod_cast hb k hk) n hn).symm

end TauCeti
