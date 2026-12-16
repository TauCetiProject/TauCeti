/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Combinatorics.Enumerative.Stirling.Basic
import TauCeti.Combinatorics.Enumerative.Stirling.GeneratingFunction
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Stirling numbers as symmetric functions of consecutive integers

The unsigned Stirling numbers of the first kind are the elementary symmetric polynomials of
`0, 1, …, n - 1`, and the Stirling numbers of the second kind are the complete homogeneous
symmetric polynomials of `1, 2, …, k`.

## Main results

* `TauCeti.stirlingFirst_eq_aeval_esymm`: `[n, n - j] = e_j(0, 1, …, n - 1)` for `j ≤ n`.
* `TauCeti.stirlingSecond_add_eq_aeval_hsymm`: `S(n + k, k) = h_n(1, 2, …, k)`.

Both hold in every commutative semiring.

## Implementation notes

The first identity reads off the coefficients of the rising factorial
`X (X + 1) ⋯ (X + n - 1)` with Vieta's formula. The second compares two ordinary generating
functions: `∑ₙ S(n, k) Xⁿ · ∏_{j = 1}^k (1 - j X) = Xᵏ` (`Nat.mk_stirlingSecond_mul_prod`) and
`∑ₙ h_n(1, …, k) Xⁿ = ∏_{j = 1}^k ∑ₙ (j X)ⁿ` (`TauCeti.mk_aeval_hsymm_eq_prod_mk_pow`). This
needs subtraction, so it is done in a commutative ring first; the case of the integers gives
the identity in `ℕ`, and the general case follows by casting.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, (1.29).
* L. Comtet, *Advanced Combinatorics*, Theorem 5.2D.
* Ch. A. Charalambides, *Enumerative Combinatorics*, Theorems 8.1 and 8.11.
-/

public section

namespace TauCeti

open Finset

/-- The rising factorial is the product `X (X + 1) ⋯ (X + n - 1)`. -/
theorem ascPochhammer_eq_prod_X_add_C (R : Type*) [CommSemiring R] (n : ℕ) :
    ascPochhammer R n = ∏ i ∈ range n, (Polynomial.X + Polynomial.C (i : R)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, prod_range_succ, ih]
    simp

/-- 4.4: `[n, n - j] = e_j(0, 1, …, n - 1)` for `j ≤ n` (Stanley, (1.29); Charalambides,
Theorem 8.1, (8.11)). -/
theorem stirlingFirst_eq_aeval_esymm {R : Type*} [CommSemiring R] {n j : ℕ} (hj : j ≤ n) :
    (Nat.stirlingFirst n (n - j) : R) =
      MvPolynomial.aeval (fun i : Fin n => ((i : ℕ) : R)) (MvPolynomial.esymm (Fin n) R j) := by
  have hcard : Multiset.card (univ : Finset (Fin n)).val = n := by simp
  have h := Multiset.prod_X_add_C_coeff' (univ : Finset (Fin n)).val
    (fun i : Fin n => ((i : ℕ) : R)) (k := n - j) (by rw [hcard]; exact Nat.sub_le n j)
  rw [hcard, Nat.sub_sub_self hj] at h
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, ← h, ← coeff_ascPochhammer (R := R),
    ascPochhammer_eq_prod_X_add_C, ← Fin.prod_univ_eq_prod_range, prod_eq_multiset_prod]

/-- The geometric series: `(∑ₙ aⁿ Xⁿ) (1 - a X) = 1`. -/
theorem mk_pow_mul_one_sub_C_mul_X {S : Type*} [CommRing S] (a : S) :
    (PowerSeries.mk fun n => a ^ n) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one S)
  simpa [PowerSeries.rescale_mk, PowerSeries.rescale_X] using h

/-- The product of the geometric series `∑ₙ (j X)ⁿ` over `1 ≤ j ≤ k` is the inverse of
`∏_{j = 1}^k (1 - j X)`. -/
theorem prod_range_mk_pow_mul_prod_Icc (S : Type*) [CommRing S] (k : ℕ) :
    (∏ i ∈ range k, PowerSeries.mk fun n => ((i : S) + 1) ^ n) *
      ∏ j ∈ Icc 1 k, (1 - (j : PowerSeries S) * PowerSeries.X) = 1 := by
  induction k with
  | zero =>
    rw [Icc_eq_empty_of_lt (by decide : 0 < (1 : ℕ)), prod_empty, range_zero, prod_empty, mul_one]
  | succ k ih =>
    rw [prod_range_succ, prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), mul_mul_mul_comm,
      ih, one_mul]
    simpa using mk_pow_mul_one_sub_C_mul_X ((k : S) + 1)

/-- `S(n + k, k) = h_n(1, 2, …, k)` in a commutative ring; see
`TauCeti.stirlingSecond_add_eq_aeval_hsymm` for commutative semirings. -/
theorem stirlingSecond_add_eq_aeval_hsymm_of_commRing {S : Type*} [CommRing S] (n k : ℕ) :
    (Nat.stirlingSecond (n + k) k : S) =
      MvPolynomial.aeval (fun i : Fin k => ((i : ℕ) : S) + 1)
        (MvPolynomial.hsymm (Fin k) S n) := by
  have aux : ∀ G P H Y : PowerSeries S, G * P = Y → H * P = 1 → G = Y * H := by
    intro G P H Y h1 h2
    rw [← h1, mul_assoc, mul_comm P H, h2, mul_one]
  have hH : PowerSeries.mk (fun m => MvPolynomial.aeval (fun i : Fin k => ((i : ℕ) : S) + 1)
      (MvPolynomial.hsymm (Fin k) S m)) =
      ∏ i ∈ range k, PowerSeries.mk fun m => ((i : S) + 1) ^ m := by
    rw [mk_aeval_hsymm_eq_prod_mk_pow]
    exact Fin.prod_univ_eq_prod_range (fun i : ℕ => PowerSeries.mk fun m => ((i : S) + 1) ^ m) k
  have h2 := prod_range_mk_pow_mul_prod_Icc S k
  rw [← hH] at h2
  have hc := congrArg (PowerSeries.coeff (n + k))
    (aux _ _ _ _ (Nat.mk_stirlingSecond_mul_prod (R := S) k) h2)
  rwa [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk] at hc

/-- Casting `h_n` evaluated at natural numbers: the cast of `h_n(f)` is `h_n` of the casts. -/
theorem natCast_aeval_hsymm {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]
    (f : σ → ℕ) (n : ℕ) :
    ((MvPolynomial.aeval f (MvPolynomial.hsymm σ ℕ n) : ℕ) : R) =
      MvPolynomial.aeval (fun i => (f i : R)) (MvPolynomial.hsymm σ R n) := by
  have h := MvPolynomial.map_aeval_eq_aeval_map (Nat.castRingHom R) (Nat.castRingHom R)
    (Subsingleton.elim _ _) (MvPolynomial.hsymm σ ℕ n) f
  simpa [MvPolynomial.map_hsymm] using h

/-- 4.4: `S(n + k, k) = h_n(1, 2, …, k)` (Comtet, Theorem 5.2D, [2e]; Charalambides,
Theorem 8.11). -/
theorem stirlingSecond_add_eq_aeval_hsymm {R : Type*} [CommSemiring R] (n k : ℕ) :
    (Nat.stirlingSecond (n + k) k : R) =
      MvPolynomial.aeval (fun i : Fin k => ((i : ℕ) : R) + 1) (MvPolynomial.hsymm (Fin k) R n) := by
  have hN : Nat.stirlingSecond (n + k) k =
      MvPolynomial.aeval (fun i : Fin k => (i : ℕ) + 1) (MvPolynomial.hsymm (Fin k) ℕ n) := by
    have hZ := stirlingSecond_add_eq_aeval_hsymm_of_commRing (S := ℤ) n k
    have hc := natCast_aeval_hsymm ℤ (fun i : Fin k => (i : ℕ) + 1) n
    simp only [Nat.cast_add, Nat.cast_one] at hc
    rw [← hc] at hZ
    exact_mod_cast hZ
  rw [hN, natCast_aeval_hsymm]
  simp only [Nat.cast_add, Nat.cast_one]

end TauCeti
