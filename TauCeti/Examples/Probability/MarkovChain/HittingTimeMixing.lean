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
import TauCeti.Probability.Distributions.Bernoulli.Basic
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
  `(1 + exp (2 π i / 20)) / 2`, whose `39`-th power has modulus greater than `1/2`.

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

/-- The mean hitting time from `x` to `y` of the walk on the cycle of length `4` with uniform steps
is `k (4 - k)`, where `k` is the residue of `x - y`. -/
theorem meanHittingTime_dirac_cycleStep_four (x y : ZMod 4) :
    (cycleStep 4 p).meanHittingTime (Measure.dirac x) {y} =
      ((x - y).val * (4 - (x - y).val) : ℕ) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hreach (z w : ZMod 4) : (cycleStep 4 p).Reaches z w := by
    have h (k : ℕ) : (cycleStep 4 p).Reaches z (z + k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, ← add_assoc]
        refine ih.trans (Kernel.reaches_of_pos (pos_iff_ne_zero.2 ?_))
        rw [cycleStep_apply]
        exact bernoulliMeasure_singleton_left_ne_zero (unitInterval.pos_iff_ne_zero.2 hp0)
    simpa using h (w - z).val
  have hA (z : ZMod 4) : ∃ k : ℕ, 0 < (cycleStep 4 p ^ k) z {y} :=
    (Kernel.reaches_def z y).1 (hreach z y)
  have hsum (h : ZMod 4 → ℝ) (z : ZMod 4) :
      ∑ w, (cycleStep 4 p z).real {w} * h w = 1 / 2 * h (z + 1) + 1 / 2 * h (z - 1) := by
    have hi := integral_bernoulliMeasure (z + 1) (z - 1) p h
    rw [← cycleStep_apply, integral_fintype Integrable.of_finite] at hi
    simpa [hp, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using hi
  have hsol := congrFun ((Kernel.eq_toReal_meanHittingTime_iff hA
    (h := fun z => (((z - y).val * (4 - (z - y).val) : ℕ) : ℝ))).2
      ⟨by simp, fun z hz => ?_⟩) x
  · rw [← ENNReal.ofReal_toReal (Kernel.meanHittingTime_dirac_ne_top hA x), ← hsol,
      ENNReal.ofReal_natCast]
  · -- The first-step equation is an identity between natural numbers, checked for each residue.
    have key : ∀ w : ZMod 4, w ≠ 0 → 2 * (w.val * (4 - w.val)) =
        2 + (w + 1).val * (4 - (w + 1).val) + (w - 1).val * (4 - (w - 1).val) := by decide
    have hkey := congrArg (Nat.cast (R := ℝ)) (key (z - y) (sub_ne_zero.2 hz))
    rw [hsum, add_sub_right_comm, sub_right_comm z 1 y]
    push_cast only [Nat.cast_add, Nat.cast_mul 2, Nat.cast_ofNat] at hkey ⊢
    linarith

/-- From the uniform law, the lazy walk on the cycle of length `4` with uniform steps has mean
hitting time `5` to every state. -/
theorem meanHittingTime_uniformOn_cycleWalk_four (y : ZMod 4) :
    (cycleWalk 4 p).meanHittingTime (uniformOn Set.univ) {y} = 5 := by
  have hsum : ∑ x : ZMod 4, (x - y).val * (4 - (x - y).val) = 10 := by
    revert y
    decide
  have hmass (x : ZMod 4) : uniformOn (Set.univ : Set (ZMod 4)) {x} = 4⁻¹ := by
    simp [uniformOn_univ]
  simp only [cycleWalk_eq_lazyKernel]
  rw [Kernel.meanHittingTime_lazyKernel _ (measurableSet_singleton y),
    Kernel.meanHittingTime_eq_sum]
  simp_rw [meanHittingTime_dirac_cycleStep_four hp, hmass]
  rw [← Finset.mul_sum, ← Nat.cast_sum, hsum, ← ENNReal.toReal_eq_toReal_iff' (by finiteness)
    (by finiteness)]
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
    simp only [Equiv.coe_addLeft, left_eq_add, add_right_inj, sub_eq_add_neg,
      show (-1 : ZMod 4) = 3 from rfl]
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    norm_num [show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide,
      show (1 : ZMod 4) ≠ 3 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]
  · have h0 : (cycleWalk 4 p).mixingTime (uniformOn Set.univ) (1 / 4) ≤ (0 : ℕ) := by
      rw [h, Nat.cast_zero]
    rw [Kernel.mixingTime_le_iff, Kernel.tvToStationary_zero] at h0
    simp only [hmass, ciInf_const] at h0
    norm_num at h0

end Square

/-! ### Laziness is needed: the exchange chain -/

section Cycle

variable (n : ℕ) [NeZero n]

/-- The rotation of the cycle of length `n` hits `y` from `x` after exactly `y - x` steps. -/
theorem meanHittingTime_dirac_cycleKernel (x y : Fin n) :
    (cycleKernel n).meanHittingTime (Measure.dirac x) {y} = (y - x).val := by
  rw [Kernel.meanHittingTime_def, lintegral_congr_ae
    ((ae_hittingAfter_zero_cycleKernel n x y).mono fun ω h => congrArg ENat.toENNReal h)]
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENat.toENNReal_coe _

/-- From the uniform law, the rotation of the cycle of length `n` has mean hitting time
`(n - 1) / 2` to every state. -/
theorem meanHittingTime_uniformOn_cycleKernel (y : Fin n) :
    (cycleKernel n).meanHittingTime (uniformOn Set.univ) {y} = ENNReal.ofReal ((n - 1) / 2) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hsum : ∑ x : Fin n, (((y - x).val : ℕ) : ℝ) = n * (n - 1) / 2 := by
    rw [show ∑ x : Fin n, (((y - x).val : ℕ) : ℝ) = ∑ k : Fin n, ((k.val : ℕ) : ℝ) from
      (Equiv.subLeft y).sum_comp fun k : Fin n => ((k.val : ℕ) : ℝ),
      Fin.sum_univ_eq_sum_range fun k => (k : ℝ), ← Nat.cast_sum, Finset.sum_range_id,
      Nat.cast_div (Nat.even_mul_pred_self n).two_dvd two_ne_zero, Nat.cast_mul,
      Nat.cast_pred (NeZero.pos n), Nat.cast_ofNat]
  have hterm (x : Fin n) : (uniformOn Set.univ) {x} *
      (cycleKernel n).meanHittingTime (Measure.dirac x) {y} =
        ENNReal.ofReal ((n : ℝ)⁻¹ * ((y - x).val : ℕ)) := by
    rw [meanHittingTime_dirac_cycleKernel, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast]
    simp [uniformOn_univ]
  rw [Kernel.meanHittingTime_eq_sum, Finset.sum_congr rfl fun x _ => hterm x,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← Finset.mul_sum, hsum]
  congr 1
  field_simp

end Cycle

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

/-- The transition matrix of the lazy rotation of the cycle of length `20` has the complex
eigenvalue `(1 + exp (2 π i / 20)) / 2`, whose `39`-th power has modulus greater than `1/2`. -/
theorem exists_mem_spectrum_lazyRotation :
    ∃ z ∈ spectrum ℂ ((cycleKernel 20).lazyKernel.transitionMatrix.map (algebraMap ℝ ℂ)),
      z ≠ 1 ∧ 1 / 2 < ‖z‖ ^ 39 := by
  set ζ : ℂ := Complex.exp ((Real.pi / 10 : ℝ) * Complex.I) with hζ
  have hnorm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hre : ζ.re = Real.cos (Real.pi / 10) := Complex.exp_ofReal_mul_I_re _
  have hcos : 1 - 1 / 20 ≤ ζ.re := by
    rw [hre]
    have := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 10)
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hlt : ζ.re < 1 := by
    rw [hre, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos])
      (by positivity)
  have hpow : ζ ^ (cycleKernel 20).period 0 = 1 := by
    rw [cycleKernel_period, hζ, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; ring⟩
  obtain ⟨v, hv, hzv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1
    (Kernel.mem_spectrum_of_pow_period_eq_one 0 hpow)
  refine ⟨2⁻¹ * (1 + ζ), Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨v, hv, ?_⟩, ?_, ?_⟩
  · have hmap : (cycleKernel 20).lazyKernel.transitionMatrix.map (algebraMap ℝ ℂ) =
        (2⁻¹ : ℂ) • (1 + (cycleKernel 20).transitionMatrix.map (algebraMap ℝ ℂ)) := by
      ext i j
      simp [Matrix.one_apply, apply_ite, mul_add]
    rw [hmap, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hzv, mul_smul, add_smul,
      one_smul]
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · have hsq : ‖2⁻¹ * (1 + ζ)‖ ^ 2 = (1 + ζ.re) / 2 := by
      have h1 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      linear_combination h1 / 4
    have hle : ‖2⁻¹ * (1 + ζ)‖ ≤ 1 := by
      refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
      rw [hsq]; linarith
    calc (1 / 2 : ℝ) < (39 / 40) ^ 20 := by norm_num
      _ ≤ (‖2⁻¹ * (1 + ζ)‖ ^ 2) ^ 20 := by
        rw [hsq]
        exact pow_le_pow_left₀ (by norm_num) (by linarith) 20
      _ = ‖2⁻¹ * (1 + ζ)‖ ^ 40 := by rw [← pow_mul]
      _ ≤ ‖2⁻¹ * (1 + ζ)‖ ^ 39 := pow_le_pow_of_le_one (norm_nonneg _) hle (by norm_num)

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
