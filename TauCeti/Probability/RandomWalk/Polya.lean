/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Multinomial
import TauCeti.Analysis.SpecificLimits.CentralBinomial
import TauCeti.Data.Nat.Choose.Central
import TauCeti.Data.Nat.Choose.Vandermonde
import TauCeti.Probability.RandomWalk.Return
import Mathlib.Analysis.PSeries

/-!
# Pólya's theorem

The simple random walk on `ℤ^d = Fin d → ℤ` returns to the origin almost surely if `d ≤ 2`, and
with probability less than one if `d ≥ 3`. For `d = 2` it is at the origin at infinitely many times
almost surely, for `d ≥ 3` at only finitely many. For `d = 1` the former follows in the same way
from the infinite Green sum, by `TauCeti.Probability.ae_infinite_setOf_partialSum_eq_zero_iff`.

By the return criterion for random walks, both cases are statements about the Green sum
`∑ₙ P(Sₙ = 0)`, the mean number of visits to the origin. At time `2 n` the walk is at the origin
with probability `(2 d)⁻²ⁿ centralBinom n ∑ₘ multinomial(m)²`, summed over the `m : Fin d → ℕ` with
`∑ⱼ mⱼ = n`.

* In dimension one, the only `m` is `n` itself, with multinomial coefficient one, so
  `P(S₂ₙ = 0) = centralBinom n / 4ⁿ`, whose sum over `n` is infinite.
* In dimension two, Vandermonde's identity `Nat.sum_piAntidiag_fin_two_multinomial_sq` turns the
  sum into `centralBinom n`, so the return probability is `u₂ₙ²`, where `u₂ₙ = centralBinom n / 4ⁿ`
  is the return probability of the simple random walk on `ℤ`. Since `u₂ₙ² ≥ 1 / (4 n)`, the Green
  sum is infinite (`TauCeti.tsum_centralBinom_div_four_pow_sq_eq_top`).
* In every dimension the numbers `multinomial(m) / dⁿ` add up to one and are of order at most
  `n ^ (-(d - 1) / 2)`, so the sum of their squares is too
  (`Nat.sum_piAntidiag_multinomial_sq_le`), and `u₂ₙ` is of order `n ^ (-1/2)`. So
  `P(S₂ₙ = 0)` is of order at most `n ^ (-d / 2)`, and the Green sum is finite for `d ≥ 3`.

## Main results

* `TauCeti.Probability.IsLatticeWalk.tsum_measure_partialSum_eq_zero_eq_top_one`: in `ℤ¹`, the
  Green sum `∑ₙ P(Sₙ = 0)` is infinite.
* `TauCeti.Probability.IsLatticeWalk.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div_sq`:
  in `ℤ²`, `P(S₂ₙ = 0) = (centralBinom n / 4ⁿ)²`.
* `TauCeti.Probability.IsLatticeWalk.tsum_measure_partialSum_eq_zero_eq_top_two`: in `ℤ²`, the
  Green sum `∑ₙ P(Sₙ = 0)` is infinite.
* `TauCeti.Probability.IsLatticeWalk.measure_exists_partialSum_eq_zero_eq_one_two`: the walk on
  `ℤ²` returns to the origin almost surely.
* `TauCeti.Probability.IsLatticeWalk.ae_frequently_partialSum_eq_zero_two`: **Pólya's theorem in
  dimension two**, the walk on `ℤ²` is at the origin at infinitely many times almost surely.
* `TauCeti.Probability.IsLatticeWalk.measureReal_partialSum_two_mul_eq_zero_le`: in `ℤ^d`,
  `P(S₂ₙ = 0) ≤ e (e d / n) ^ (d / 2)` for `n ≠ 0`.
* `TauCeti.Probability.IsLatticeWalk.tsum_measure_partialSum_eq_zero_lt_top`: for `d ≥ 3`, the
  Green sum is finite.
* `TauCeti.Probability.IsLatticeWalk.measure_exists_partialSum_eq_zero_lt_one`: **Pólya's theorem
  in dimensions three and more**, the walk returns to the origin with probability less than one.
* `TauCeti.Probability.IsLatticeWalk.ae_finite_setOf_partialSum_eq_zero`: for `d ≥ 3`, the walk is
  at the origin at only finitely many times almost surely.
* `TauCeti.Probability.IsLatticeWalk.measure_exists_partialSum_eq_zero_eq_one_iff_le_two`: the walk
  on `ℤ^d` returns to the origin almost surely if and only if `d ≤ 2`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, Theorem 5.4.4 and its proof, pp. 289–290.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §2.5, Pólya's Theorem, pp. 38 and 41.
* G. Pólya, *Über eine Aufgabe der Wahrscheinlichkeitsrechnung betreffend die Irrfahrt im
  Straßennetz*, Math. Ann. 84 (1921), 149–160.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal

namespace TauCeti.Probability.IsLatticeWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Recurrence

variable {ξ : ℕ → Ω → Fin 2 → ℤ}

/-- **Return probabilities in the plane.** At time `2 n` the simple random walk on `ℤ²` is at the
origin with probability `(centralBinom n / 4ⁿ)²`, the square of the return probability of the
simple random walk on `ℤ` at the same time. -/
theorem measure_partialSum_two_mul_eq_zero_eq_centralBinom_div_sq (h : IsLatticeWalk 2 P ξ)
    (n : ℕ) :
    P {ω | partialSum ξ (2 * n) ω = 0} = ((n.centralBinom : ℝ≥0∞) / 4 ^ n) ^ 2 := by
  have h4 : (2 * ((2 : ℕ) : ℝ≥0∞)) ^ (2 * n) = (4 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2]
    norm_num
  rw [h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_mul_sum_div,
    Nat.sum_piAntidiag_fin_two_multinomial_sq, h4, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, mul_pow, ENNReal.inv_pow, Nat.cast_mul, sq (n.centralBinom : ℝ≥0∞)]

/-- **The Green sum in the plane diverges.** The mean number `∑ₙ P(Sₙ = 0)` of visits of the
simple random walk on `ℤ²` to the origin is infinite. -/
theorem tsum_measure_partialSum_eq_zero_eq_top_two (h : IsLatticeWalk 2 P ξ) :
    ∑' n, P {ω | partialSum ξ n ω = 0} = ∞ := by
  simp only [h.tsum_measure_partialSum_eq_zero_eq_tsum_two_mul,
    h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div_sq,
    tsum_centralBinom_div_four_pow_sq_eq_top]

/-- **Recurrence in the plane.** The simple random walk on `ℤ²` returns to the origin at a
positive time almost surely. -/
theorem measure_exists_partialSum_eq_zero_eq_one_two (h : IsLatticeWalk 2 P ξ) :
    P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} = 1 :=
  (measure_exists_partialSum_eq_zero_eq_one_iff h.indep h.hasLaw).2
    h.tsum_measure_partialSum_eq_zero_eq_top_two

/-- **Pólya's theorem in dimension two** (Durrett, Theorem 5.4.4). Almost surely the simple random
walk on `ℤ²` is at the origin at infinitely many times. -/
theorem ae_frequently_partialSum_eq_zero_two (h : IsLatticeWalk 2 P ξ) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, partialSum ξ n ω = 0 := by
  filter_upwards [(ae_infinite_setOf_partialSum_eq_zero_iff h.indep h.hasLaw).2
    h.tsum_measure_partialSum_eq_zero_eq_top_two] with ω hω
  exact Nat.frequently_atTop_iff_infinite.2 hω

end Recurrence

section Transience

variable {d : ℕ} {ξ : ℕ → Ω → Fin d → ℤ}

/-- **The return probabilities are `O(n ^ (-d / 2))`.** At time `2 n`, for `n ≠ 0`, the simple
random walk on `ℤ^d` is at the origin with probability at most `e (e d / n) ^ (d / 2)`. -/
theorem measureReal_partialSum_two_mul_eq_zero_le (h : IsLatticeWalk d P ξ) {n : ℕ} (hn : n ≠ 0) :
    P.real {ω | partialSum ξ (2 * n) ω = 0} ≤
      Real.exp 1 * (Real.exp 1 * d / n) ^ (d / 2 : ℝ) := by
  have hd : (0 : ℝ) < d := mod_cast Nat.pos_of_ne_zero h.dim_ne_zero
  have hn' : (0 : ℝ) < n := mod_cast Nat.pos_of_ne_zero hn
  have hcentral : (n.centralBinom : ℝ) * √n ≤ 4 ^ n := by
    refine le_trans ?_ (Nat.centralBinom_mul_sqrt_le_four_pow n)
    gcongr
    linarith
  rw [measureReal_def, h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_mul_sum_div]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat]
  rw [div_le_iff₀ (by positivity), Nat.cast_mul]
  calc (n.centralBinom : ℝ) *
        (∑ m ∈ (univ : Finset (Fin d)).piAntidiag n, Nat.multinomial univ m ^ 2 : ℕ)
      ≤ n.centralBinom *
          (Real.exp 1 * √n * (Real.exp 1 * d / n) ^ (d / 2 : ℝ) * (d ^ n) ^ 2) := by
        gcongr
        simpa using Nat.sum_piAntidiag_multinomial_sq_le (univ : Finset (Fin d)) hn
    _ = n.centralBinom * √n * (Real.exp 1 * (Real.exp 1 * d / n) ^ (d / 2 : ℝ) * (d ^ n) ^ 2) := by
        ring
    _ ≤ 4 ^ n * (Real.exp 1 * (Real.exp 1 * d / n) ^ (d / 2 : ℝ) * (d ^ n) ^ 2) := by gcongr
    _ = _ := by
        have h4 : (4 : ℝ) ^ n = 2 ^ (2 * n) := by rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
        rw [h4]
        ring

/-- **The Green sum is finite in dimensions three and more.** For `d ≥ 3`, the mean number
`∑ₙ P(Sₙ = 0)` of visits of the simple random walk on `ℤ^d` to the origin is finite. -/
theorem tsum_measure_partialSum_eq_zero_lt_top (h : IsLatticeWalk d P ξ) (hd : 3 ≤ d) :
    ∑' n, P {ω | partialSum ξ n ω = 0} < ∞ := by
  have := h.indep.isProbabilityMeasure
  rw [h.tsum_measure_partialSum_eq_zero_eq_tsum_two_mul,
    tsum_congr fun n ↦ (ofReal_measureReal (μ := P) (s := {ω | partialSum ξ (2 * n) ω = 0})).symm]
  have hd' : (1 : ℝ) < d / 2 := by
    have : (3 : ℝ) ≤ d := mod_cast hd
    linarith
  refine Summable.tsum_ofReal_lt_top <| Summable.of_norm_bounded_eventually_nat
    (((Real.summable_nat_rpow_inv.2 hd').mul_left
      (Real.exp 1 * (Real.exp 1 * d) ^ (d / 2 : ℝ)))) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  refine (h.measureReal_partialSum_two_mul_eq_zero_le hn).trans_eq ?_
  rw [Real.div_rpow (by positivity) n.cast_nonneg]
  ring

/-- **Pólya's theorem in dimensions three and more** (Durrett, Theorem 5.4.4). For `d ≥ 3`, the
simple random walk on `ℤ^d` returns to the origin with probability less than one. -/
theorem measure_exists_partialSum_eq_zero_lt_one (h : IsLatticeWalk d P ξ) (hd : 3 ≤ d) :
    P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} < 1 := by
  have := h.indep.isProbabilityMeasure
  exact prob_le_one.lt_of_ne fun h1 ↦ (h.tsum_measure_partialSum_eq_zero_lt_top hd).ne
    ((measure_exists_partialSum_eq_zero_eq_one_iff h.indep h.hasLaw).1 h1)

/-- For `d ≥ 3`, almost surely the simple random walk on `ℤ^d` is at the origin at only finitely
many times. -/
theorem ae_finite_setOf_partialSum_eq_zero (h : IsLatticeWalk d P ξ) (hd : 3 ≤ d) :
    ∀ᵐ ω ∂P, {n | partialSum ξ n ω = 0}.Finite :=
  ae_finite_setOfPred_mem (h.tsum_measure_partialSum_eq_zero_lt_top hd).ne

end Transience

/-- **The Green sum on the line diverges.** The mean number `∑ₙ P(Sₙ = 0)` of visits of the simple
random walk on `ℤ¹` to the origin is infinite. -/
theorem tsum_measure_partialSum_eq_zero_eq_top_one {ξ : ℕ → Ω → Fin 1 → ℤ}
    (h : IsLatticeWalk 1 P ξ) : ∑' n, P {ω | partialSum ξ n ω = 0} = ∞ := by
  rw [h.tsum_measure_partialSum_eq_zero_eq_tsum_two_mul]
  convert (NNReal.tsum_centralBinom_mul_pow_eq_top_iff (1 / 4)).2 le_rfl using 3 with n
  rw [h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_mul_sum_div]
  -- The only composition of `n` with one part is `n` itself.
  have h1 : ∑ m ∈ (univ : Finset (Fin 1)).piAntidiag n, Nat.multinomial univ m ^ 2 = 1 := by
    simp [piAntidiag_singleton_eq]
  have h4 : (2 * ((1 : ℕ) : ℝ≥0∞)) ^ (2 * n) = 4 ^ n := by
    rw [pow_mul]
    norm_num
  rw [h1, h4, mul_one, div_eq_mul_inv, ENNReal.inv_pow]
  simp

/-- **Pólya's theorem.** The simple random walk on `ℤ^d` returns to the origin almost surely if
and only if `d ≤ 2`. -/
theorem measure_exists_partialSum_eq_zero_eq_one_iff_le_two {d : ℕ} {ξ : ℕ → Ω → Fin d → ℤ}
    (h : IsLatticeWalk d P ξ) : P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} = 1 ↔ d ≤ 2 := by
  refine ⟨fun h1 ↦ not_lt.1 fun hd ↦ (h.measure_exists_partialSum_eq_zero_lt_one hd).ne h1,
    fun hd ↦ ?_⟩
  obtain rfl | rfl : d = 1 ∨ d = 2 := by have := h.dim_ne_zero; omega
  · exact (measure_exists_partialSum_eq_zero_eq_one_iff h.indep h.hasLaw).2
      h.tsum_measure_partialSum_eq_zero_eq_top_one
  · exact h.measure_exists_partialSum_eq_zero_eq_one_two

end TauCeti.Probability.IsLatticeWalk
