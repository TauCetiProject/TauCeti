/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Probability.QueueingNetwork.GordonNewell
import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv

/-!
# Normalising constants, the arrival theorem and mean values of a closed network

A closed migration process with `J` stations and `N` customers has the Gordon–Newell law
`closedLaw α φ N`, the product weights `closedWeight α φ` divided by the normalising constant
`G(N) = normalizingConstant α φ N`. This file relates the laws and the constants for different
numbers of customers.

## Main definitions

* `TauCeti.Probability.meanCount α φ N j`: the mean number `L_j(N)` of customers at station `j`
  under the Gordon–Newell law with `N` customers.

## Main statements

* `TauCeti.Probability.powerSeries_mk_normalizingConstant`: the generating function
  `∑_N G(N) zᴺ` is the product over the stations of `∑_n α j ^ n / ∏_{r = 1}^{n} φ j r · zⁿ`.
* `TauCeti.Probability.closedLaw_add_single_mul`: the **arrival theorem**. For `α ≥ 0` and
  nonnegative service rates, with `φ j (m j + 1) ≠ 0` unless `α j = 0`, the law with `N + 1`
  customers at `m + e_j`, times the service rate `φ j (m j + 1)`, is `α j G(N) / G(N + 1)` times
  the law with `N` customers at `m`.
* `TauCeti.Probability.sum_closedLaw_add_single_mul`: if `φ j r ≠ 0` for `r ≥ 1` or `α j = 0`, the
  sum of the left side over the states `m` with `N` customers is `α j G(N) / G(N + 1)`.
* `TauCeti.Probability.sum_closedLaw_succ_mul_mul`: for `α ≥ 0` and nonnegative service rates, with
  `φ j r ≠ 0` for `r ≥ 1` unless `α j = 0`, the mean of `φ j (n j) * n j` with `N + 1` customers is
  `α j (1 + L_j(N)) G(N) / G(N + 1)`.
* `TauCeti.Probability.meanCount_succ` and `TauCeti.Probability.normalizingConstant_div_succ`:
  for `α ≥ 0` and nonnegative service rates, `L_j(N + 1) = α j (1 + L_j(N)) G(N) / G(N + 1)` if
  station `j` is a single server (`φ j r = 1` for `r ≥ 1`), and
  `G(N) / G(N + 1) = (N + 1) / ∑_k α k (1 + L_k(N))` if every station is.
* `TauCeti.Probability.meanCount_recursion`: if `α ≥ 0` and every station is a single server,
  `L_j(N + 1) = (N + 1) α j (1 + L_j(N)) / ∑_k α k (1 + L_k(N))`. With `L_j(0) = 0`
  (`TauCeti.Probability.meanCount_zero`) this computes the mean numbers of customers without the
  normalising constants.

In a network with routing matrix `lam`, a customer leaves station `j` from the state `m + e_j` at
rate `φ j (m j + 1) ∑_{k ≠ j} lam j k`, and leaves the other customers in the state `m`. The last
factor does not depend on `m`. So, for positive data under which the Gordon–Newell law is the
equilibrium law (`TauCeti.Probability.stationary_iff_eq_closedLaw`) and at least two stations, the
arrival theorem says that in equilibrium a customer moving from station `j` sees the other `N`
customers distributed by the Gordon–Newell law with `N` customers, and that the throughput of
station `j` is `α j G(N) / G(N + 1) ∑_{k ≠ j} lam j k`.

The mean values follow from the arrival theorem by summing it against `m j + 1`, and the recursion
from `∑_j L_j(N + 1) = N + 1`. This is the mean value analysis of Reiser and Lavenberg. It replaces
the sum over `k` of the probabilities `α j ^ k G(N - k) / G(N)` that a single server holds at least
`k` customers, the subject of Kelly's Exercise 2.3.8. Kelly's networks have positive data. The
arrival theorem is stated here for `α ≥ 0` and nonnegative service rates, nonzero at the station
concerned unless `α j = 0`; if `G(N) = 0`, both sides vanish, since a division by `0` gives `0`.

## References

* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979, Exercises 2.3.1, pp. 46–47
  (the arrival theorem; Kelly's `B_N` is `1 / G(N)`), 2.3.6, pp. 47–48 (the generating function),
  and 2.3.8, p. 48 (single servers).
* M. Reiser and S. S. Lavenberg, *Mean-value analysis of closed multichain queuing networks*,
  J. ACM 27 (1980), 313–322 (the mean value recursion and its derivation from the arrival theorem).
-/

public section

open Finset

namespace TauCeti.Probability

variable {J : ℕ}

/-- **The generating function of the normalising constants**: for all real `α` and `φ`, the formal
power series `∑_N G(N) zᴺ` is the product over the stations `j` of
`∑_n α j ^ n / ∏_{r = 1}^{n} φ j r · zⁿ`. -/
theorem powerSeries_mk_normalizingConstant (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) :
    PowerSeries.mk (normalizingConstant α φ) =
      ∏ j, PowerSeries.mk fun n ↦ α j ^ n / ∏ r ∈ Icc 1 n, φ j r := by
  ext N
  simp only [PowerSeries.coeff_prod, PowerSeries.coeff_mk, normalizingConstant_def,
    ← piAntidiag_univ_fin_eq_antidiagonalTuple, sum_piAntidiag_eq_sum_finsuppAntidiag,
    closedWeight_def]

/-- For a state `m` with `N` customers, the law with `N + 1` customers at `m + e_j`, times the
service rate there, in terms of the product weight of `m`. -/
private theorem closedLaw_add_single_mul_of_mem {α : Fin J → ℝ} {φ : Fin J → ℕ → ℝ} {N : ℕ}
    {j : Fin J} {m : Fin J → ℕ} (hm : m ∈ Nat.antidiagonalTuple J N)
    (hj : α j ≠ 0 → φ j (m j + 1) ≠ 0) :
    closedLaw α φ (N + 1) (m + Pi.single j 1) * φ j (m j + 1) =
      closedWeight α φ m * (α j / normalizingConstant α φ (N + 1)) := by
  rw [closedLaw_of_mem _ _ (Nat.add_single_mem_antidiagonalTuple_iff.2 hm), closedWeight_add_single,
    div_mul_eq_mul_div, mul_assoc, div_mul_cancel_of_imp (not_imp_not.1 hj), mul_div_assoc]

/-- **The arrival theorem for closed networks.** Let `α ≥ 0`, let the service rates be
nonnegative, and let `φ j (m j + 1) ≠ 0` unless `α j = 0`. Then the Gordon–Newell law with `N + 1`
customers at `m + e_j`, times the rate `φ j (m j + 1)` at which station `j` serves there, is
`α j G(N) / G(N + 1)` times the Gordon–Newell law with `N` customers at `m`. Both sides vanish if
`m` does not have `N` customers. -/
theorem closedLaw_add_single_mul {α : Fin J → ℝ} (hα : ∀ j, 0 ≤ α j) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → 0 ≤ φ j r) (N : ℕ) {j : Fin J} {m : Fin J → ℕ}
    (hj : α j ≠ 0 → φ j (m j + 1) ≠ 0) :
    closedLaw α φ (N + 1) (m + Pi.single j 1) * φ j (m j + 1) =
      α j * (normalizingConstant α φ N / normalizingConstant α φ (N + 1)) * closedLaw α φ N m := by
  by_cases hm : m ∈ Nat.antidiagonalTuple J N
  · rw [closedLaw_add_single_mul_of_mem hm hj, closedLaw_of_mem _ _ hm]
    rcases eq_or_ne (normalizingConstant α φ N) 0 with hG | hG
    · simp [(normalizingConstant_eq_zero_iff hα hφ).1 hG m hm]
    · field_simp
  · rw [closedLaw_of_notMem _ _ (mt Nat.add_single_mem_antidiagonalTuple_iff.1 hm),
      closedLaw_of_notMem _ _ hm, zero_mul, mul_zero]

/-- **The mean service rate at a station.** If `φ j r ≠ 0` for `r ≥ 1` or `α j = 0`, then the mean
of the service rate `φ j` under the Gordon–Newell law with `N + 1` customers, summed over the states
`m + e_j` in which station `j` is occupied, is `α j G(N) / G(N + 1)`. Multiplied by
`∑_{k ≠ j} lam j k`, it is the throughput of station `j` in a network with routing matrix `lam`. -/
theorem sum_closedLaw_add_single_mul {α : Fin J → ℝ} {φ : Fin J → ℕ → ℝ} (N : ℕ) {j : Fin J}
    (hj : ∀ r, 1 ≤ r → α j ≠ 0 → φ j r ≠ 0) :
    ∑ m ∈ Nat.antidiagonalTuple J N, closedLaw α φ (N + 1) (m + Pi.single j 1) * φ j (m j + 1) =
      α j * (normalizingConstant α φ N / normalizingConstant α φ (N + 1)) := by
  rw [sum_congr rfl fun m hm ↦ closedLaw_add_single_mul_of_mem hm (hj _ (Nat.le_add_left 1 _)),
    ← sum_mul, ← normalizingConstant_def, mul_div_left_comm]

/-- The **mean number of customers** `L_j(N)` at station `j` under the Gordon–Newell law with `N`
customers. -/
noncomputable def meanCount (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (N : ℕ) (j : Fin J) : ℝ :=
  ∑ n ∈ Nat.antidiagonalTuple J N, closedLaw α φ N n * n j

/-- The defining formula of `meanCount`. -/
theorem meanCount_def (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (N : ℕ) (j : Fin J) :
    meanCount α φ N j = ∑ n ∈ Nat.antidiagonalTuple J N, closedLaw α φ N n * n j := (rfl)

/-- Without customers the mean numbers are `0`. -/
@[simp]
theorem meanCount_zero (α : Fin J → ℝ) (φ : Fin J → ℕ → ℝ) (j : Fin J) :
    meanCount α φ 0 j = 0 := by
  simp [meanCount_def, Nat.antidiagonalTuple_zero_right]

/-- For `α ≥ 0` and nonnegative service rates, the mean numbers of customers are nonnegative. -/
theorem meanCount_nonneg {α : Fin J → ℝ} (hα : ∀ j, 0 ≤ α j) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → 0 ≤ φ j r) (N : ℕ) (j : Fin J) : 0 ≤ meanCount α φ N j := by
  rw [meanCount_def]
  exact sum_nonneg fun n _ ↦ mul_nonneg (closedLaw_nonneg hα hφ N n) (Nat.cast_nonneg _)

/-- If the normalising constant is nonzero, the mean numbers of customers at the stations add up
to the number `N` of customers. -/
theorem sum_meanCount {α : Fin J → ℝ} {φ : Fin J → ℕ → ℝ} {N : ℕ}
    (hG : normalizingConstant α φ N ≠ 0) : ∑ j, meanCount α φ N j = N := by
  have h (n : Fin J → ℕ) (hn : n ∈ Nat.antidiagonalTuple J N) :
      ∑ j, closedLaw α φ N n * n j = closedLaw α φ N n * N := by
    rw [← mul_sum, ← Nat.cast_sum, Nat.mem_antidiagonalTuple.1 hn]
  simp only [meanCount_def]
  rw [sum_comm, sum_congr rfl h, ← sum_mul,
    ← sum_coe_sort (Nat.antidiagonalTuple J N) (closedLaw α φ N), sum_closedLaw_of_ne_zero hG,
    one_mul]

/-- **Mean values for general service rates.** Let `α ≥ 0`, let the service rates be nonnegative,
and let `φ j r ≠ 0` for `r ≥ 1` or `α j = 0`. Then the mean of `φ j (n j) * n j` under the
Gordon–Newell law with `N + 1` customers is `α j (1 + L_j(N)) G(N) / G(N + 1)`. -/
theorem sum_closedLaw_succ_mul_mul {α : Fin J → ℝ} (hα : ∀ j, 0 ≤ α j) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → 0 ≤ φ j r) (N : ℕ) {j : Fin J}
    (hj : ∀ r, 1 ≤ r → α j ≠ 0 → φ j r ≠ 0) :
    ∑ n ∈ Nat.antidiagonalTuple J (N + 1), closedLaw α φ (N + 1) n * φ j (n j) * n j =
      α j * (1 + meanCount α φ N j) *
        (normalizingConstant α φ N / normalizingConstant α φ (N + 1)) := by
  -- Only the states `m + e_j`, with `m` a state with `N` customers, contribute.
  rw [← sum_filter_of_ne (p := (1 ≤ · j)) fun n _ hn ↦ Nat.one_le_iff_ne_zero.2 fun h ↦
      hn (by rw [h, Nat.cast_zero, mul_zero]),
    ← Nat.map_addRightEmbedding_single_antidiagonalTuple, sum_map]
  simp only [addRightEmbedding_apply, Pi.add_apply, Pi.single_eq_same, Nat.cast_add_one,
    mul_add_one, sum_add_distrib, sum_closedLaw_add_single_mul N hj]
  simp only [closedLaw_add_single_mul hα hφ N (hj _ (Nat.le_add_left 1 _)), mul_assoc, ← mul_sum,
    ← meanCount_def]
  ring

/-- **Mean value at a single server.** Let `α ≥ 0`, let the service rates be nonnegative, and let
station `j` be a single server: `φ j r = 1` for `r ≥ 1`. Then
`L_j(N + 1) = α j (1 + L_j(N)) G(N) / G(N + 1)`. -/
theorem meanCount_succ {α : Fin J → ℝ} (hα : ∀ j, 0 ≤ α j) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → 0 ≤ φ j r) (N : ℕ) {j : Fin J} (hj : ∀ r, 1 ≤ r → φ j r = 1) :
    meanCount α φ (N + 1) j = α j * (1 + meanCount α φ N j) *
      (normalizingConstant α φ N / normalizingConstant α φ (N + 1)) := by
  rw [← sum_closedLaw_succ_mul_mul hα hφ N fun r hr _ ↦ by simp [hj r hr], meanCount_def]
  refine sum_congr rfl fun n _ ↦ ?_
  rcases Nat.eq_zero_or_pos (n j) with h | h
  · simp [h]
  · rw [hj _ h, mul_one]

/-- **Ratio of normalising constants for single servers.** If `α ≥ 0` and every station is a single
server, `φ j r = 1` for `r ≥ 1`, then `G(N) / G(N + 1) = (N + 1) / ∑_k α k (1 + L_k(N))`. -/
theorem normalizingConstant_div_succ {α : Fin J → ℝ} (hα : ∀ j, 0 ≤ α j) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → φ j r = 1) (N : ℕ) :
    normalizingConstant α φ N / normalizingConstant α φ (N + 1) =
      (N + 1) / ∑ k, α k * (1 + meanCount α φ N k) := by
  have hφ' (j : Fin J) (r : ℕ) (hr : 1 ≤ r) : 0 ≤ φ j r := zero_le_one.trans_eq (hφ j r hr).symm
  rcases eq_or_ne (normalizingConstant α φ (N + 1)) 0 with hG | hG
  · -- The state with all customers at `k` has weight `0`, so `α k = 0`, and both sides are `0`.
    have hα0 (k : Fin J) : α k = 0 := by
      have h := (normalizingConstant_eq_zero_iff hα hφ').1 hG (Pi.single k (N + 1))
        (by simp [Nat.mem_antidiagonalTuple])
      rw [closedWeight_single, prod_congr rfl fun r hr ↦ hφ k r (mem_Icc.1 hr).1, prod_const_one,
        div_one] at h
      exact (pow_eq_zero_iff N.succ_ne_zero).1 h
    simp [hG, hα0]
  · have h := sum_meanCount hG
    simp only [fun j ↦ meanCount_succ hα hφ' N (hφ j), ← sum_mul, Nat.cast_add_one] at h
    refine eq_div_of_mul_eq (fun h0 ↦ ?_) (by rw [mul_comm, h])
    rw [h0, zero_mul] at h
    exact N.cast_add_one_ne_zero h.symm

/-- **The mean value recursion.** If `α ≥ 0` and every station is a single server, `φ j r = 1` for
`r ≥ 1`, then `L_j(N + 1) = (N + 1) α j (1 + L_j(N)) / ∑_k α k (1 + L_k(N))`. -/
theorem meanCount_recursion {α : Fin J → ℝ} (hα : ∀ j, 0 ≤ α j) {φ : Fin J → ℕ → ℝ}
    (hφ : ∀ j r, 1 ≤ r → φ j r = 1) (N : ℕ) (j : Fin J) :
    meanCount α φ (N + 1) j =
      (N + 1) * (α j * (1 + meanCount α φ N j)) / ∑ k, α k * (1 + meanCount α φ N k) := by
  rw [meanCount_succ hα (fun j r hr ↦ zero_le_one.trans_eq (hφ j r hr).symm) N (hφ j),
    normalizingConstant_div_succ hα hφ N, mul_div_assoc', mul_comm (α j * _)]

section Examples

/-! ### Examples

Three single servers with `α = (1, 1/2, 2/3)`: the recursion gives `L(1) = (6/13, 3/13, 4/13)` and
`G(1) / G(2) = 78/115`.

Three machines and one repairer: station `0` holds the working machines, each failing at rate `1`,
so `φ 0 r = r`, and station `1` holds the machines under repair, one repaired at a time at rate
`2`, so `φ 1 r = 1`. The traffic equations have the solution `α = (2, 1)`, and the law of the number
of machines under repair is `(4/19, 6/19, 6/19, 3/19)`. -/

example : meanCount ![1, 1 / 2, 2 / 3] (fun _ _ ↦ 1) 1 = ![6 / 13, 3 / 13, 4 / 13] ∧
    normalizingConstant ![1, 1 / 2, 2 / 3] (fun _ _ ↦ 1) 1 /
      normalizingConstant ![1, 1 / 2, 2 / 3] (fun _ _ ↦ 1) 2 = 78 / 115 := by
  have hα (j : Fin 3) : 0 ≤ (![1, 1 / 2, 2 / 3] : Fin 3 → ℝ) j := by fin_cases j <;> norm_num
  have h1 : meanCount ![1, 1 / 2, 2 / 3] (fun _ _ ↦ 1) 1 = ![6 / 13, 3 / 13, 4 / 13] := by
    funext j
    rw [meanCount_recursion hα (fun _ _ _ ↦ rfl) 0 j]
    fin_cases j <;> norm_num [Fin.sum_univ_three]
  refine ⟨h1, ?_⟩
  rw [normalizingConstant_div_succ hα (fun _ _ _ ↦ rfl) 1, h1]
  norm_num [Fin.sum_univ_three]

example : (fun n : Fin 4 ↦ closedLaw ![2, 1] ![fun r ↦ r, fun _ ↦ 1] 3 ![3 - n, n]) =
    ![4 / 19, 6 / 19, 6 / 19, 3 / 19] := by
  have hG : normalizingConstant ![2, 1] ![fun r ↦ (r : ℝ), fun _ ↦ 1] 3 = 19 / 3 := by
    norm_num [normalizingConstant_def, closedWeight_def, Nat.antidiagonalTuple_two,
      Nat.antidiagonal_succ, prod_Icc_succ_top]
  funext n
  rw [closedLaw_of_mem _ _ (Nat.mem_antidiagonalTuple.2 (by simp; omega)), hG]
  fin_cases n <;> norm_num [closedWeight_def, prod_Icc_succ_top]

end Examples

end TauCeti.Probability
