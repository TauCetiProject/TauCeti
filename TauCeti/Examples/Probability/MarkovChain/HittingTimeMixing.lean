/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Cycle
public import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Mixing
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Examples.Probability.MarkovChain.Exchange
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.MarkovChain.RelaxationTime

/-!
# Examples: hitting times from stationarity and mixing times

The bound `t_mix(1/4) ≤ 2 max_x E_π τ_x + 1` of
`ProbabilityTheory.Kernel.IsReversible.mixingTime_le_of_lazy` holds for lazy reversible chains.
This file evaluates both sides on small chains and shows that neither hypothesis can be dropped.

* The lazy walk on the cycle of length `4` with uniform steps has `E_π τ_x = 5` and
  `t_mix(1/4) = 1`, so the bound reads `1 ≤ 11`.
* The exchange chain on two states is reversible but not lazy. It has `E_π τ_x = 1/2`, so the bound
  would be `2`, while `t_mix(1/4) = ⊤`.
* The lazy rotation of the cycle of length `20`, which stays put with probability `1/2` and
  otherwise steps clockwise, is not reversible. It has `E_π τ_x = 19`, so the bound would be `39`,
  while `t_mix(1/4) > 39`, because its transition matrix has the eigenvalue
  `cos (π / 20) * exp (π i / 20)`, whose `39`-th power has modulus greater than `1/2`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 10.7.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix

namespace TauCeti.Examples.HittingTimeMixing

/-! ### The lazy walk on the cycle of length four -/

section Square

variable {p : unitInterval} (hp : (p : ℝ) = 1 / 2)

include hp

/-- From the uniform law, the lazy walk on the cycle of length `4` with uniform steps has mean
hitting time `5` to every state. -/
theorem meanHittingTime_uniformOn_cycleWalk_four (y : ZMod 4) :
    (cycleWalk 4 p).meanHittingTime (uniformOn Set.univ) {y} = 5 := by
  rw [meanHittingTime_uniformOn_cycleWalk hp]
  norm_num

/-- The lazy walk on the cycle of length `4` with uniform steps has `t_mix(1/4) = 1`. -/
theorem mixingTime_cycleWalk_four :
    (cycleWalk 4 p).mixingTime (uniformOn Set.univ) (1 / 4) = 1 := by
  have hmass (x : ZMod 4) : (uniformOn (Set.univ : Set (ZMod 4))).real {x} = 1 / 4 := by
    simp [uniformOn_univ, measureReal_def]
  refine le_antisymm ?_ (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 fun h => ?_))
  · refine Kernel.mixingTime_le_of_tvToStationary_le (t := 1)
      (Kernel.tvToStationary_le_iff.2 fun x => ?_)
    have hrow (y : ZMod 4) : (cycleWalk 4 p x).real {y} =
        (if x = y then 1 / 2 else 0) + (if x + 1 = y then 1 / 4 else 0) +
          (if x - 1 = y then 1 / 4 else 0) := by
      rw [measureReal_def, cycleWalk_apply_singleton,
        ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      congr 1
      · congr 1 <;> split_ifs <;> norm_num [hp]
      · split_ifs <;> norm_num [hp]
    rw [pow_one, tvDist_eq_tsum_abs_singleton, tsum_fintype]
    simp only [hrow, hmass]
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    simp only [Equiv.coe_addLeft, left_eq_add, add_right_inj, sub_eq_add_neg]
    -- At `x + k` for `k = 0, 1, 2, 3` the summand is `1/4`, `0`, `1/4`, `0`.
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
    norm_num +decide [Finset.sum_insert]
  · have h0 : (cycleWalk 4 p).mixingTime (uniformOn Set.univ) (1 / 4) ≤ (0 : ℕ) := by
      rw [h, Nat.cast_zero]
    rw [Kernel.mixingTime_le_iff, Kernel.tvToStationary_zero] at h0
    simp only [hmass, ciInf_const] at h0
    norm_num at h0

end Square

/-! ### Laziness is needed: the exchange chain -/

/-- **Laziness is needed.** The exchange chain on two states is reversible with respect to the
uniform law and has `E_π τ_x = 1/2` for both states, but it does not mix, so
`t_mix(1/4) ≤ 2 max_x E_π τ_x + 1` fails. -/
theorem exchange_isReversible_and_lt_mixingTime :
    (cycleKernel 2).IsReversible (uniformOn Set.univ) ∧
      2 * (⨆ x, (cycleKernel 2).meanHittingTime (uniformOn Set.univ) {x}) + 1 <
        ((cycleKernel 2).mixingTime (uniformOn Set.univ) (1 / 4) : ℝ≥0∞) := by
  refine ⟨(cycleKernel_isReversible_iff_invariant 2 le_rfl _).2 (cycleKernel_invariant_uniformOn 2),
    ?_⟩
  have htop : (cycleKernel 2).mixingTime (uniformOn Set.univ) (1 / 4) = ⊤ := by
    rw [Kernel.mixingTime_eq_top_iff]
    intro t
    rw [ExchangeChain.tvToStationary_eq_half]
    norm_num
  simp only [meanHittingTime_uniformOn_cycleKernel, ciSup_const, htop, ENat.toENNReal_top]
  finiteness

/-! ### Reversibility is needed: the lazy rotation of the cycle of length twenty -/

/-- The transition matrix of the lazy rotation of the cycle of length `20` has a complex eigenvalue
`z ≠ 1` with `1 / 2 < ‖z‖ ^ 39`. The proof takes `z = cos (π / 20) * exp (π i / 20)`, which is
`(1 + exp (2 π i / 20)) / 2`. -/
theorem exists_mem_spectrum_lazyRotation :
    ∃ z ∈ spectrum ℂ ((cycleKernel 20).lazyKernel.transitionMatrix.map (algebraMap ℝ ℂ)),
      z ≠ 1 ∧ 1 / 2 < ‖z‖ ^ 39 := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.pi / 20 := ⟨_, rfl⟩
  have hcos : 79 / 80 ≤ Real.cos θ := by
    rw [hθ]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi / 20), Real.pi_lt_d2, Real.pi_pos]
  have hlt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos])
      (by rw [hθ]; positivity)
  -- `1 + exp (2 i θ) = 2 cos θ exp (i θ)`
  have hexp : Complex.exp (θ * Complex.I) ^ 2 + 1 =
      2 * (Real.cos θ : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.two_cos, add_mul, ← sq, ← Complex.exp_add, ← add_mul,
      neg_add_cancel, zero_mul, Complex.exp_zero]
  have hpow : (Complex.exp (θ * Complex.I) ^ 2) ^ (cycleKernel 20).period 0 = 1 := by
    rw [cycleKernel_period, ← pow_mul, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff, hθ]
    exact ⟨1, by push_cast; ring⟩
  obtain ⟨v, hv, hzv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1
    (Kernel.mem_spectrum_of_pow_period_eq_one 0 hpow)
  have hnorm : ‖(Real.cos θ : ℂ) * Complex.exp (θ * Complex.I)‖ = Real.cos θ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  refine ⟨Real.cos θ * Complex.exp (θ * Complex.I),
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨v, hv, ?_⟩,
    fun h => hlt.ne (by rw [← hnorm, h, norm_one]), ?_⟩
  · have hmap : (cycleKernel 20).lazyKernel.transitionMatrix.map (algebraMap ℝ ℂ) =
        (2⁻¹ : ℂ) • (1 + (cycleKernel 20).transitionMatrix.map (algebraMap ℝ ℂ)) := by
      ext i j
      simp [Matrix.one_apply, apply_ite, mul_add]
    rw [hmap, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hzv,
      show (Real.cos θ : ℂ) * Complex.exp (θ * Complex.I) =
        2⁻¹ * (1 + Complex.exp (θ * Complex.I) ^ 2) by linear_combination (-2⁻¹ : ℂ) * hexp,
      mul_smul, add_smul, one_smul]
  · rw [hnorm]
    calc (1 / 2 : ℝ) < (79 / 80) ^ 39 := by norm_num
      _ ≤ Real.cos θ ^ 39 := pow_le_pow_left₀ (by norm_num) hcos 39

/-- **Reversibility is needed.** The lazy rotation of the cycle of length `20` stays at every state
with probability `1/2` and leaves the uniform law invariant, but
`t_mix(1/4) ≤ 2 max_x E_π τ_x + 1 = 39` fails. -/
theorem lazyRotation_invariant_and_lt_mixingTime :
    (∀ x, 2⁻¹ ≤ (cycleKernel 20).lazyKernel x {x}) ∧
      (cycleKernel 20).lazyKernel.Invariant (uniformOn Set.univ) ∧
      2 * (⨆ x, (cycleKernel 20).lazyKernel.meanHittingTime (uniformOn Set.univ) {x}) + 1 <
        ((cycleKernel 20).lazyKernel.mixingTime (uniformOn Set.univ) (1 / 4) : ℝ≥0∞) := by
  have hinv : (cycleKernel 20).lazyKernel.Invariant (uniformOn Set.univ) :=
    Kernel.invariant_lazyKernel_iff.2 (cycleKernel_invariant_uniformOn 20)
  refine ⟨fun x => Kernel.inv_two_le_lazyKernel_apply_of_mem _ rfl, hinv, ?_⟩
  obtain ⟨z, hz, hz1, hlt⟩ := exists_mem_spectrum_lazyRotation
  have hmix : ((39 : ℕ) : ℕ∞) <
      (cycleKernel 20).lazyKernel.mixingTime (uniformOn Set.univ) (1 / 4) := by
    rw [← not_le, Kernel.mixingTime_le_iff, not_le]
    linarith [hinv.norm_pow_le_two_mul_tvToStationary hz hz1 39]
  have hval (x : Fin 20) :
      (cycleKernel 20).lazyKernel.meanHittingTime (uniformOn Set.univ) {x} = 19 := by
    rw [Kernel.meanHittingTime_lazyKernel _ (measurableSet_singleton x),
      meanHittingTime_uniformOn_cycleKernel, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_ofNat 19]
    norm_num
  simp only [hval, ciSup_const]
  refine lt_of_eq_of_lt ?_ (ENat.toENNReal_lt.2 hmix)
  rw [ENat.toENNReal_coe]
  norm_num

end TauCeti.Examples.HittingTimeMixing
