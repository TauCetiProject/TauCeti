/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Data.Nat.Choose.Central
import TauCeti.Probability.RandomWalk.Polya
import TauCeti.Probability.RandomWalk.Return

/-!
# Examples: Pólya's theorem

The simple random walk on `ℤ^d` is back at the origin at time `2 n` with probability
`(2 d)⁻²ⁿ C(2n, n) ∑ₘ multinomial(m)²`, the number of closed paths of length `2 n` divided by
`(2 d)²ⁿ`. These examples evaluate it after two and four steps, and use it to show how the two
halves of Pólya's theorem look in numbers.

* In `ℤ²`, the walk is back at the origin after two steps with probability `1 / 4` and after four
  steps with probability `9 / 64`, the squares of the values `1 / 2` and `3 / 8` on `ℤ`.
* In `ℤ³`, the same probabilities are `1 / 6` and `5 / 72`.
* In `ℤ²`, the mean number `∑_{n < N} P(S₂ₙ = 0)` of visits to the origin before time `2 N` grows
  like `log N / π`. It is infinite in the limit, which is why the walk is recurrent, but it grows
  slowly: by Wallis' formula `π n P(S₂ₙ = 0) → 1`, so the terms are comparable with the harmonic
  series `∑ 1 / (π n)`.
* In `ℤ³`, the Green function identity `∑ₙ P(Sₙ = 0) = (1 - ρ)⁻¹` turns the first three terms
  `1 + 1 / 6 + 5 / 72 = 89 / 72` of the Green sum into the lower bound `ρ ≥ 17 / 89` for the
  return probability `ρ`, which is less than one by Pólya's theorem.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, 2019, Theorem 5.4.4 and its proof.
-/

open Asymptotics Filter Finset MeasureTheory Real TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.Examples.RandomWalk.Polya

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Plane

variable {ξ : ℕ → Ω → Fin 2 → ℤ}

/-- In the plane, the walk is back at the origin after two steps with probability `1 / 4` and after
four steps with probability `9 / 64`. -/
example (h : IsLatticeWalk 2 P ξ) :
    P {ω | partialSum ξ 2 ω = 0} = 1 / 4 ∧ P {ω | partialSum ξ 4 ω = 0} = 9 / 64 := by
  refine ⟨(h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div_sq 1).trans ?_,
    (h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div_sq 2).trans ?_⟩
  all_goals
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose]

/-- In the plane, the mean number of visits to the origin before time `2 N` grows like
`log N / π`. -/
example (h : IsLatticeWalk 2 P ξ) :
    (fun N : ℕ ↦ ∑ n ∈ range N, P.real {ω | partialSum ξ (2 * n) ω = 0}) ~[atTop]
      fun N ↦ log N / π := by
  set u : ℕ → ℝ := fun n ↦ ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 with hu_def
  set v : ℕ → ℝ := fun n ↦ (π * (n + 1))⁻¹ with hv_def
  have hP (n : ℕ) : P.real {ω | partialSum ξ (2 * n) ω = 0} = u n := by
    rw [measureReal_def, h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div_sq]
    simp [hu_def, ENNReal.toReal_div]
  -- Wallis' product is `W n = 1 / ((2 n + 1) u n)`, and tends to `π / 2`.
  have hW (n : ℕ) : Wallis.W n = ((2 * n + 1) * u n)⁻¹ := by
    have hfac : (n.centralBinom : ℝ) * n.factorial * n.factorial = (2 * n).factorial :=
      mod_cast Nat.centralBinom_mul_factorial_mul_factorial n
    rw [Wallis.W_eq_factorial_ratio, ← hfac, hu_def, pow_mul, show (2 : ℝ) ^ 4 = 4 ^ 2 by norm_num,
      ← pow_mul, mul_comm 2 n, pow_mul]
    field_simp
  -- Hence `u n ~ 1 / (π (n + 1))`.
  have huv : u ~[atTop] v := by
    refine isEquivalent_of_tendsto_one ?_
    have hlim : Tendsto (fun n : ℕ ↦ π / 2 * (Wallis.W n)⁻¹ * ((2 * n + 2) / (2 * n + 1)))
        atTop (𝓝 (π / 2 * (π / 2)⁻¹ * 1)) :=
      (tendsto_const_nhds.mul (Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity))).mul
        (by simpa only [div_self (two_ne_zero (α := ℝ)), add_comm, mul_comm] using
          tendsto_add_mul_div_add_mul_atTop_nhds (2 : ℝ) 1 2 two_ne_zero)
    rw [mul_inv_cancel₀ (by positivity), one_mul] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [hW, inv_inv, Pi.div_apply, hv_def, div_inv_eq_mul]
    field_simp
  -- The partial sums of `v` are the harmonic numbers over `π`, which grow like `log N / π`.
  have hsum_v (N : ℕ) : ∑ n ∈ range N, v n = harmonic N / π := by
    rw [harmonic, Rat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [hv_def, mul_comm]
  have hharm : (fun N : ℕ ↦ (harmonic N : ℝ)) ~[atTop] fun N ↦ log N := by
    refine IsLittleO.isEquivalent ?_
    exact (Real.tendsto_harmonic_sub_log.isBigO_one ℝ).trans_isLittleO
      ((isLittleO_one_left_iff ℝ).2 (tendsto_abs_atTop_atTop.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  have hv_tendsto : Tendsto (fun N ↦ ∑ n ∈ range N, v n) atTop atTop := by
    simp_rw [hsum_v]
    exact (hharm.symm.tendsto_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_div_const pi_pos
  have hsum : (fun N : ℕ ↦ ∑ n ∈ range N, u n) ~[atTop] fun N ↦ ∑ n ∈ range N, v n := by
    refine IsLittleO.isEquivalent ((huv.isLittleO.sum_range (fun n ↦ by positivity)
      hv_tendsto).congr_left fun N ↦ ?_)
    simp [Finset.sum_sub_distrib]
  simp_rw [hP]
  refine hsum.trans ?_
  simp_rw [hsum_v]
  exact hharm.div IsEquivalent.refl

end Plane

section Space

variable {ξ : ℕ → Ω → Fin 3 → ℤ}

/-- In space, the walk is back at the origin after two steps with probability `1 / 6` and after
four steps with probability `5 / 72`: of the `6²` paths of length two, `6` are closed, and of the
`6⁴` paths of length four, `90` are. With the visit at time `0`, these terms of the Green sum add
up to `89 / 72`, and since the Green sum is `(1 - ρ)⁻¹` for the return probability `ρ`, the walk
returns to the origin with probability at least `17 / 89`. -/
example (h : IsLatticeWalk 3 P ξ) :
    P {ω | partialSum ξ 2 ω = 0} = 1 / 6 ∧ P {ω | partialSum ξ 4 ω = 0} = 5 / 72 ∧
      17 / 89 ≤ P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} := by
  have hsum₁ : ∑ m ∈ (univ : Finset (Fin 3)).piAntidiag 1, Nat.multinomial univ m ^ 2 = 3 := by
    decide
  have hsum₂ : ∑ m ∈ (univ : Finset (Fin 3)).piAntidiag 2, Nat.multinomial univ m ^ 2 = 15 := by
    decide
  have h₂ : P {ω | partialSum ξ 2 ω = 0} = 1 / 6 := by
    rw [h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_mul_sum_div 1, hsum₁,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose]
  have h₄ : P {ω | partialSum ξ 4 ω = 0} = 5 / 72 := by
    rw [h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_mul_sum_div 2, hsum₂,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose]
  refine ⟨h₂, h₄, ?_⟩
  have := h.indep.isProbabilityMeasure
  -- The Green sum is at least its terms at times `0`, `2` and `4`.
  have hG : (89 / 72 : ℝ≥0∞) ≤ (1 - P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0})⁻¹ := by
    rw [← tsum_measure_partialSum_eq_zero_eq_inv h.indep h.hasLaw]
    refine le_trans (le_of_eq ?_) (sum_le_tsum {0, 2, 4})
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h₂, h₄]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]
  -- Hence `1 - ρ ≤ 72 / 89`.
  have h89 : (17 / 89 : ℝ≥0∞) = 1 - (89 / 72)⁻¹ := by
    rw [ENNReal.inv_div (by simp) (by simp)]
    refine ENNReal.eq_sub_of_add_eq (by finiteness) ?_
    rw [ENNReal.div_add_div_same, show (17 + 72 : ℝ≥0∞) = 89 by norm_num,
      ENNReal.div_self (by simp) (by simp)]
  rw [h89]
  exact tsub_le_iff_left.2 (tsub_le_iff_right.1 (ENNReal.le_inv_iff_le_inv.1 hG))

end Space

end TauCeti.Examples.RandomWalk.Polya
