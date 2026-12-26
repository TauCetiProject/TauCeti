/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Lattice
import TauCeti.Analysis.SpecificLimits.CentralBinomial
import TauCeti.Data.Nat.Choose.Vandermonde
import TauCeti.Probability.RandomWalk.Return

/-!
# Pólya's theorem in dimension two

The simple random walk on the plane `ℤ² = Fin 2 → ℤ` is recurrent: almost surely it is at the
origin at infinitely many times.

At time `2 n` the walk is at the origin with probability
`(2 d)⁻²ⁿ centralBinom n ∑ₘ multinomial(m)²`, summed over the `m : Fin d → ℕ` with
`∑ⱼ mⱼ = n`. In dimension two, Vandermonde's identity
`Nat.sum_piAntidiag_fin_two_multinomial_sq` turns the sum into `centralBinom n`, so the return
probability is `u₂ₙ²`, where `u₂ₙ = centralBinom n / 4ⁿ` is the return probability of the simple
random walk on `ℤ`. Since `u₂ₙ² ≥ 1 / (4 n)`, the mean number of visits `∑ₙ P(Sₙ = 0)` to the
origin is infinite (`TauCeti.tsum_centralBinom_div_four_pow_sq_eq_top`), and the return criterion
for random walks turns this into almost sure return and infinitely many visits.

## Main results

* `TauCeti.Probability.IsLatticeWalk.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div_sq`:
  in `ℤ²`, `P(S₂ₙ = 0) = (centralBinom n / 4ⁿ)²`.
* `TauCeti.Probability.IsLatticeWalk.tsum_measure_partialSum_eq_zero_eq_top_two`: in `ℤ²`, the
  Green sum `∑ₙ P(Sₙ = 0)` is infinite.
* `TauCeti.Probability.IsLatticeWalk.measure_exists_partialSum_eq_zero_eq_one_two`: the walk on
  `ℤ²` returns to the origin almost surely.
* `TauCeti.Probability.IsLatticeWalk.ae_frequently_partialSum_eq_zero_two`: **Pólya's theorem in
  dimension two**, the walk on `ℤ²` is at the origin at infinitely many times almost surely.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, Theorem 5.4.4 and its proof, p. 289.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §2.5, Pólya's Theorem, p. 38.
* G. Pólya, *Über eine Aufgabe der Wahrscheinlichkeitsrechnung betreffend die Irrfahrt im
  Straßennetz*, Math. Ann. 84 (1921), 149–160.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace TauCeti.Probability.IsLatticeWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → Fin 2 → ℤ}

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
  refine top_unique (le_of_eq_of_le ?_ (tsum_comp_le_tsum_of_injective
    (mul_right_injective₀ two_ne_zero) fun n ↦ P {ω | partialSum ξ n ω = 0}))
  simp only [h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div_sq,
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

end TauCeti.Probability.IsLatticeWalk
