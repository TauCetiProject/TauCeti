/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.SquarefreeTotientSum.Asymptotic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# The finite range of Montgomery and Vaughan's diagonal bound

Montgomery and Vaughan's weighted large sieve proves the Brun–Titchmarsh inequality with
constant `2` from the lower bound `log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)` for every real
`u ≥ 6`. Büthe's explicit asymptotic
(`TauCeti.abs_sum_Icc_moebius_sq_div_totient_sub_le`) gives this bound from `10⁹` on, so it is
equivalent to its finite range `6 ≤ u < 10⁹`, which this file states as a hypothesis. From
`10⁹` on, the asymptotic gives the sharper constant `1.289`, which Büthe's weighted prime count
needs.

## Main results

* `TauCeti.log_add_le_sum_Icc_moebius_sq_div_totient`: `log u + 1.289 ≤ S(u)` for `u ≥ 10⁹`.
* `TauCeti.MVDiagonalFiniteRange`: the finite-range proposition `log u + 1.07 ≤ S(u)` for
  `6 ≤ u < 10⁹`, with its unfolding `TauCeti.mvDiagonalFiniteRange_def`.
* `TauCeti.mvDiagonalFiniteRange_iff`: its equivalence with the bound for every `u ≥ 6`.

## References

* H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), Lemma 7.
* J. Büthe, *A Brun–Titchmarsh inequality for weighted sums over prime numbers*, Acta Arith.
  166 (2014), Lemma 4.5.
-/

public section

open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius Nat

namespace TauCeti

/-- **The diagonal bound from `10⁹` on.** For every real `u ≥ 10⁹`,
`log u + 1.289 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)`: in the explicit asymptotic, `γ > 0.577`, the primes
up to `23` give `∑_p log p / (p (p - 1)) > 0.714`, and `58 / √u < 0.002`. -/
theorem log_add_le_sum_Icc_moebius_sq_div_totient {u : ℝ} (hu : 10 ^ 9 ≤ u) :
    log u + 1.289 ≤ ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q := by
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have h := (abs_le.1 (abs_sum_Icc_moebius_sq_div_totient_sub_le hu0)).1
  have hγ := eulerMascheroniConstant_gt_d5
  -- the error term
  have hsqrt : (31622 : ℝ) ≤ √u :=
    (le_sqrt (by norm_num) hu0.le).2 (le_trans (by norm_num) hu)
  have herr : 58 / √u ≤ 58 / 31622 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt
  -- the prime series, through its terms at the primes up to `23`
  have hp := Nat.sum_primeFactors_log_div_rpow_mul_sub_one_le 223092870 le_rfl
  have hfac : Nat.primeFactors 223092870 = {2, 3, 5, 7, 11, 13, 17, 19, 23} := by
    rw [show (223092870 : ℕ) = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 by norm_num]
    simp only [Nat.primeFactors_mul, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, or_self,
      not_false_eq_true, Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 3),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 5),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 7),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 11),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 13),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 17),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 19),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 23)]
    rfl
  rw [hfac] at hp
  simp only [rpow_one] at hp
  norm_num [sum_insert] at hp
  -- lower bounds for the logarithms of the primes from those of `2`, `3` and `5`
  have l2 := log_two_gt_d9
  have l3 := log_three_gt_d9
  have l5 := log_five_gt_d9
  have hmul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      Real.log (a * b) = Real.log a + Real.log b :=
    log_mul ha.ne' hb.ne'
  have h7 : Real.log 6 ≤ Real.log 7 := log_le_log (by norm_num) (by norm_num)
  have h11 : Real.log 10 ≤ Real.log 11 := log_le_log (by norm_num) (by norm_num)
  have h13 : Real.log 12 ≤ Real.log 13 := log_le_log (by norm_num) (by norm_num)
  have h17 : Real.log 16 ≤ Real.log 17 := log_le_log (by norm_num) (by norm_num)
  have h19 : Real.log 18 ≤ Real.log 19 := log_le_log (by norm_num) (by norm_num)
  have h23 : Real.log 20 ≤ Real.log 23 := log_le_log (by norm_num) (by norm_num)
  have l4 := hmul 2 2 (by norm_num) (by norm_num)
  have l6 := hmul 2 3 (by norm_num) (by norm_num)
  have l10 := hmul 2 5 (by norm_num) (by norm_num)
  have l12 := hmul 4 3 (by norm_num) (by norm_num)
  have l16 := hmul 4 4 (by norm_num) (by norm_num)
  have l18 := hmul 6 3 (by norm_num) (by norm_num)
  have l20 := hmul 4 5 (by norm_num) (by norm_num)
  norm_num at l4 l6 l10 l12 l16 l18 l20
  linarith

/-- **Montgomery and Vaughan's diagonal bound on its finite range**: for every real `u` with
`6 ≤ u < 10⁹`, `log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)`. From `10⁹` on, the bound holds
unconditionally (`TauCeti.log_add_le_sum_Icc_moebius_sq_div_totient`). -/
def MVDiagonalFiniteRange : Prop :=
  ∀ u : ℝ, 6 ≤ u → u < 10 ^ 9 → log u + 1.07 ≤ ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q

/-- Unfolding `TauCeti.MVDiagonalFiniteRange`: the bound
`log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)` for every real `u` with `6 ≤ u < 10⁹`. -/
theorem mvDiagonalFiniteRange_def :
    MVDiagonalFiniteRange ↔
      ∀ u : ℝ, 6 ≤ u → u < 10 ^ 9 → log u + 1.07 ≤ ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q :=
  Iff.rfl

/-- `TauCeti.MVDiagonalFiniteRange` is equivalent to Montgomery and Vaughan's bound
`log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)` for every real `u ≥ 6`, since the range from `10⁹` on
follows from `TauCeti.log_add_le_sum_Icc_moebius_sq_div_totient`. -/
theorem mvDiagonalFiniteRange_iff :
    MVDiagonalFiniteRange ↔
      ∀ u : ℝ, 6 ≤ u → log u + 1.07 ≤ ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q := by
  refine ⟨fun h u hu ↦ ?_, fun h ↦ mvDiagonalFiniteRange_def.2 fun u hu _ ↦ h u hu⟩
  rcases lt_or_ge u (10 ^ 9) with hlt | hge
  · exact mvDiagonalFiniteRange_def.1 h u hu hlt
  · exact (log_add_le_sum_Icc_moebius_sq_div_totient hge).trans' (by linarith)

end TauCeti
