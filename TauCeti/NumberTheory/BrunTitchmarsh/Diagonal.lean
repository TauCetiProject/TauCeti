/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.SquarefreeTotientSum.Asymptotic
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# The finite range of Montgomery and Vaughan's diagonal bound

Montgomery and Vaughan's weighted large sieve proves the Brun–Titchmarsh inequality with
constant `2` from the lower bound `log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)` for every real
`u ≥ 6`. Büthe's explicit asymptotic
(`TauCeti.abs_sum_Icc_moebius_sq_div_totient_sub_le`) gives this bound from `10⁹` on, so it is
equivalent to its finite range `6 ≤ u < 10⁹`, which this file states as a hypothesis.

## Main results

* `TauCeti.log_add_le_sum_Icc_moebius_sq_div_totient`: `log u + 1.07 ≤ S(u)` for `u ≥ 10⁹`.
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
`log u + 1.07 ≤ ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)`: in the explicit asymptotic, `γ > 0.577`, the primes
`2` and `3` give `∑_p log p / (p (p - 1)) > 0.513`, and `58 / √u < 0.002`. -/
theorem log_add_le_sum_Icc_moebius_sq_div_totient {u : ℝ} (hu : 10 ^ 9 ≤ u) :
    log u + 1.07 ≤ ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q := by
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have h := (abs_le.1 (abs_sum_Icc_moebius_sq_div_totient_sub_le hu0)).1
  have hγ := eulerMascheroniConstant_gt_d5
  -- the error term
  have hsqrt : (31622 : ℝ) ≤ √u :=
    (le_sqrt (by norm_num) hu0.le).2 (le_trans (by norm_num) hu)
  have herr : 58 / √u ≤ 58 / 31622 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt
  -- the prime series, through its terms at `2` and `3`
  have hc : Summable fun p : Nat.Primes ↦ Real.log p / ((p : ℝ) * (p - 1)) := by
    have hg := vonMangoldt.hasSum_prime_log_div_rpow_mul_sub_one (σ := 1) (by norm_num)
    simp only [rpow_one] at hg
    exact hg.summable
  have hc₀ (p : Nat.Primes) : 0 ≤ Real.log p / ((p : ℝ) * (p - 1)) := by
    have hp : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
    exact div_nonneg (log_nonneg hp.le) (mul_nonneg (by linarith) (by linarith))
  have h23 := (sum_pair (f := fun p : Nat.Primes ↦ Real.log p / ((p : ℝ) * (p - 1)))
    (a := ⟨2, Nat.prime_two⟩) (b := ⟨3, Nat.prime_three⟩)
    fun h ↦ by simpa using congrArg Subtype.val h).symm.le.trans
      (hc.sum_le_tsum _ fun p _ ↦ hc₀ p)
  have hlog2 := log_two_gt_d9
  have hlog3 : 1 < Real.log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    exact exp_one_lt_d9.trans (by norm_num)
  norm_num at h23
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
is `TauCeti.log_add_le_sum_Icc_moebius_sq_div_totient`. -/
theorem mvDiagonalFiniteRange_iff :
    MVDiagonalFiniteRange ↔
      ∀ u : ℝ, 6 ≤ u → log u + 1.07 ≤ ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q := by
  refine ⟨fun h u hu ↦ ?_, fun h ↦ mvDiagonalFiniteRange_def.2 fun u hu _ ↦ h u hu⟩
  rcases lt_or_ge u (10 ^ 9) with hlt | hge
  · exact mvDiagonalFiniteRange_def.1 h u hu hlt
  · exact log_add_le_sum_Icc_moebius_sq_div_totient hge

end TauCeti
