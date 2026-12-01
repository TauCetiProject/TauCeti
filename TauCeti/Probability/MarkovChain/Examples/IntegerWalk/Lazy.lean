/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Convergence
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Invariant
import TauCeti.Probability.Kernel.Invariance

/-!
# The lazy symmetric walk on the integers

`lazyIntegerWalk` stays at its current state with probability `1 / 2` and moves to each of the
two neighbouring integers with probability `1 / 4`. Equivalently, it holds with probability
`1 / 2` and otherwise takes a step of the symmetric nearest-neighbour walk
`integerWalk p`, `p = 1 / 2` (`TauCeti.Probability.lazyIntegerWalk_apply_eq_add`).

One step adds `B - 1` for a binomial variable `B` with two fair trials, so `n` steps add `B - n`
for a binomial variable `B` with `2 * n` fair trials
(`TauCeti.Probability.lazyIntegerWalk_pow_apply`): the mass of `x + k - n` after `n` steps from
`x` is `(2n choose k) / 4 ^ n` (`TauCeti.Probability.lazyIntegerWalk_pow_apply_singleton`), and
every other state has mass zero (`TauCeti.Probability.lazyIntegerWalk_pow_apply_singleton_eq_zero`).

The walk is irreducible, and the holding probability makes it aperiodic. Holding does not change
the finite invariant measures
(`ProbabilityTheory.Kernel.invariant_iff_of_apply_eq_smul_dirac_add_smul`), so like the symmetric
walk it has no invariant probability: every finite invariant measure is zero, and every state
has infinite mean return time. By the convergence theorem for irreducible aperiodic chains,
`ProbabilityTheory.Kernel.tendsto_pow_comp_real_singleton_of_isAperiodic`, the mass of every state
therefore tends to zero from every initial probability
(`TauCeti.Probability.tendsto_lazyIntegerWalk_pow_comp_real_singleton`). Since the law at each
time is a probability measure, it nevertheless stays at total variation distance one from the
zero measure: the pointwise limit is not a limit in total variation.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §§1.6–1.8.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, American
  Mathematical Society (2017), §1.3, for lazy chains.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace TauCeti.Probability

/-- The lazy symmetric walk on `ℤ`: from `x` it stays at `x` with probability `1 / 2` and moves
to `x - 1` and to `x + 1` with probability `1 / 4` each. -/
def lazyIntegerWalk : Kernel ℤ ℤ :=
  Kernel.ofFunOfCountable fun x =>
    (4 : ℝ≥0∞)⁻¹ • Measure.dirac (x - 1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac (x + 1)

/-- A row of the lazy walk gives mass `1 / 2` to the current state and `1 / 4` to each
neighbour. -/
theorem lazyIntegerWalk_apply (x : ℤ) :
    lazyIntegerWalk x =
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac (x - 1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x +
        (4 : ℝ≥0∞)⁻¹ • Measure.dirac (x + 1) := (rfl)

/-- The lazy walk holds with probability `1 / 2`. -/
@[simp]
theorem lazyIntegerWalk_apply_self (x : ℤ) : lazyIntegerWalk x {x} = 2⁻¹ := by
  simp [lazyIntegerWalk_apply]

/-- The lazy walk moves right with probability `1 / 4`. -/
@[simp]
theorem lazyIntegerWalk_apply_add_one (x : ℤ) : lazyIntegerWalk x {x + 1} = 4⁻¹ := by
  have hx : x - 1 ≠ x + 1 := by omega
  simp [lazyIntegerWalk_apply, hx]

/-- The lazy walk moves left with probability `1 / 4`. -/
@[simp]
theorem lazyIntegerWalk_apply_sub_one (x : ℤ) : lazyIntegerWalk x {x - 1} = 4⁻¹ := by
  have hx : x + 1 ≠ x - 1 := by omega
  simp [lazyIntegerWalk_apply, hx]

/-- In one step the lazy walk gives no mass to a state other than `x - 1`, `x` and `x + 1`. -/
theorem lazyIntegerWalk_apply_singleton_eq_zero {x y : ℤ} (hl : y ≠ x - 1) (hx : y ≠ x)
    (hr : y ≠ x + 1) : lazyIntegerWalk x {y} = 0 := by
  simp [lazyIntegerWalk_apply, hl.symm, hx.symm, hr.symm]

/-- The lazy walk holds with probability `1 / 2` and otherwise takes a step of the symmetric
nearest-neighbour walk. -/
theorem lazyIntegerWalk_apply_eq_add {p : unitInterval} (hp : (p : ℝ) = 1 / 2) (x : ℤ) :
    lazyIntegerWalk x = (2 : ℝ≥0∞)⁻¹ • Measure.dirac x + (2 : ℝ≥0∞)⁻¹ • integerWalk p x := by
  have hp' : unitInterval.toNNReal p = 2⁻¹ := by
    ext
    simp [hp]
  have hσ : unitInterval.toNNReal (unitInterval.symm p) = 2⁻¹ := by
    ext
    simp [hp]
    norm_num
  have h4 : (2 : ℝ≥0∞)⁻¹ * ((2⁻¹ : NNReal) : ℝ≥0∞) = 4⁻¹ := by
    rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  simp only [lazyIntegerWalk_apply, integerWalk_apply, bernoulliMeasure_def, hp', hσ,
    ENNReal.smul_def, smul_add, smul_smul, h4]
  abel

/-- The fair coin, the parameter of the symmetric nearest-neighbour walk. -/
private def fairCoin : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem coe_fairCoin : (fairCoin : ℝ) = 1 / 2 := rfl

instance : IsMarkovKernel lazyIntegerWalk := by
  refine ⟨fun x => ⟨?_⟩⟩
  simp [lazyIntegerWalk_apply_eq_add coe_fairCoin, ENNReal.inv_two_add_inv_two]

/-- One step of the lazy walk adds `B - 1` for a binomial variable `B` with two fair trials. -/
private theorem lazyIntegerWalk_apply_eq_map_binomial {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    (x : ℤ) : lazyIntegerWalk x = (binomial 2 p).map (fun k : ℕ => x + k - 1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf Measurable.of_discrete, binomial_eq_sum_dirac,
    lintegral_finsetSum_measure]
  have hIic : Finset.Iic 2 = {0, 1, 2} := by decide
  simp only [lazyIntegerWalk_apply, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac, hp, hIic]
  have h4 : ENNReal.ofReal (1 / 4) = 4⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hx : x + 2 - 1 = x + 1 := by ring
  norm_num [h4, h2, hx, add_assoc]

/-- After `n` steps from `x`, the lazy walk is at `x + B - n`, where `B` has the binomial law
with `2 * n` fair trials. -/
theorem lazyIntegerWalk_pow_apply {p : unitInterval} (hp : (p : ℝ) = 1 / 2) (n : ℕ) (x : ℤ) :
    (lazyIntegerWalk ^ n) x = (binomial (2 * n) p).map (fun k : ℕ => x + k - n) := by
  induction n generalizing x with
  | zero => simp [Kernel.one_def, Kernel.id_apply, binomial_zero]
  | succ n ih =>
    -- Chapman–Kolmogorov adds one lazy step, just as convolution adds two binomial trials.
    rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply, ih, Nat.add_comm 1 n]
    apply Measure.ext_of_lintegral
    intro f hf
    rw [Measure.lintegral_bind lazyIntegerWalk.aemeasurable hf.aemeasurable,
      lintegral_map Measurable.of_discrete Measurable.of_discrete,
      mul_add_one 2 n, ← binomial_conv_binomial (2 * n) 2 p,
      lintegral_map hf Measurable.of_discrete,
      Measure.lintegral_conv Measurable.of_discrete]
    refine lintegral_congr fun k => ?_
    rw [lazyIntegerWalk_apply_eq_map_binomial hp, lintegral_map hf Measurable.of_discrete]
    refine lintegral_congr fun j => ?_
    congr 1
    push_cast
    ring

/-- After `n` steps from `x`, the lazy walk is at `x + k - n` with probability
`(2n choose k) / 4 ^ n`. This also covers `k > 2 * n`, when the binomial coefficient vanishes. -/
theorem lazyIntegerWalk_pow_apply_singleton (n k : ℕ) (x : ℤ) :
    (lazyIntegerWalk ^ n) x {x + k - n} = ((2 * n).choose k : ℝ≥0∞) / 4 ^ n := by
  rw [lazyIntegerWalk_pow_apply coe_fairCoin, Measure.map_apply Measurable.of_discrete
    (measurableSet_singleton _)]
  have hpre : (fun j : ℕ => x + (j : ℤ) - n) ⁻¹' {x + (k : ℤ) - n} = {k} := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [hpre, binomial_singleton, coe_fairCoin]
  rcases le_or_gt k (2 * n) with hk | hk
  · -- The `2 * n` fair trials contribute `2⁻¹ ^ (2 * n) = (4 ^ n)⁻¹` whatever `k` is.
    have hpow : (1 / 2 : ℝ) ^ k * (1 - 1 / 2) ^ (2 * n - k) = (4 ^ n)⁻¹ := by
      have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hq, ← pow_add, Nat.add_sub_cancel' hk, pow_mul, one_div, inv_pow, inv_pow]
      norm_num
    rw [mul_assoc, hpow, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, div_eq_mul_inv]
  · simp [Nat.choose_eq_zero_of_lt hk]

/-- A state not of the form `x + k - n`, with `0 ≤ k ≤ 2 * n`, has zero mass after `n` steps
from `x`. -/
theorem lazyIntegerWalk_pow_apply_singleton_eq_zero (n : ℕ) (x y : ℤ)
    (hy : ¬ ∃ k : ℕ, k ≤ 2 * n ∧ y = x + k - n) :
    (lazyIntegerWalk ^ n) x {y} = 0 := by
  rw [lazyIntegerWalk_pow_apply coe_fairCoin, Measure.map_apply Measurable.of_discrete
    (measurableSet_singleton y)]
  apply measure_mono_null (t := {k : ℕ | 2 * n < k})
  · intro k hk
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
    exact lt_of_not_ge fun hkn => hy ⟨k, hkn, hk.symm⟩
  · have h := ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial (2 * n) fairCoin))
    simpa only [ae_iff, Set.compl_ofPred, id_eq, not_le] using h

/-- Every integer reaches every integer under the lazy walk. -/
instance : Kernel.IsIrreducible Measure.count lazyIntegerWalk := by
  refine Kernel.isIrreducible_count_iff_forall_reaches.mpr fun x y => ?_
  -- In `|y - x|` steps the walk can move all the way to `y`.
  obtain ⟨n, k, hk, rfl⟩ : ∃ n k : ℕ, k ≤ 2 * n ∧ y = x + k - n := by
    rcases le_total x y with hxy | hxy
    · have := Int.toNat_of_nonneg (sub_nonneg.mpr hxy)
      exact ⟨(y - x).toNat, 2 * (y - x).toNat, le_rfl, by omega⟩
    · have := Int.toNat_of_nonneg (sub_nonneg.mpr hxy)
      exact ⟨(x - y).toNat, 0, Nat.zero_le _, by omega⟩
  refine (Kernel.reaches_def _ _).mpr ⟨n, ?_⟩
  rw [lazyIntegerWalk_pow_apply_singleton]
  exact ENNReal.div_pos (by exact_mod_cast (Nat.choose_pos hk).ne')
    (ENNReal.pow_ne_top (by norm_num))

/-- The lazy walk is aperiodic: it can stay put in one step. -/
theorem lazyIntegerWalk_isAperiodic : lazyIntegerWalk.IsAperiodic :=
  Kernel.isAperiodic_iff.mpr fun _ => Kernel.period_eq_one_of_pos_apply (by simp)

end TauCeti.Probability

namespace ProbabilityTheory.Kernel.Invariant

open TauCeti.Probability

/-- Every finite invariant measure of the lazy walk is zero. -/
theorem eq_zero_of_lazyIntegerWalk {μ : Measure ℤ} [IsFiniteMeasure μ]
    (hμ : lazyIntegerWalk.Invariant μ) : μ = 0 :=
  -- Half of the mass holds and half moves by the symmetric walk, so a finite `μ` is also
  -- invariant for the symmetric walk.
  eq_zero_of_integerWalk <| (Kernel.invariant_iff_of_apply_eq_smul_dirac_add_smul
    ENNReal.inv_two_add_inv_two (by simp) (lazyIntegerWalk_apply_eq_add coe_fairCoin)).mp hμ

end ProbabilityTheory.Kernel.Invariant

namespace TauCeti.Probability

/-- The lazy walk admits no invariant probability measure. -/
theorem lazyIntegerWalk_not_invariant_of_isProbabilityMeasure (μ : Measure ℤ)
    [IsProbabilityMeasure μ] : ¬ lazyIntegerWalk.Invariant μ :=
  fun hμ => IsProbabilityMeasure.ne_zero μ hμ.eq_zero_of_lazyIntegerWalk

/-- Every state of the lazy walk has infinite extended mean return time. -/
@[simp]
theorem lazyIntegerWalk_meanReturnTime_eq_top (x : ℤ) :
    lazyIntegerWalk.meanReturnTime x = ∞ := by
  by_contra hx
  have hpos : lazyIntegerWalk.IsPositiveRecurrent x :=
    (Kernel.isPositiveRecurrent_iff _ x).mpr (lt_top_iff_ne_top.mpr hx)
  have := hpos.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation
  exact lazyIntegerWalk_not_invariant_of_isProbabilityMeasure _
    hpos.invariant_inv_meanReturnTime_smul_cycleOccupation

/-- **Pointwise decay without an invariant probability.** From every initial probability, the
mass that the lazy walk puts on any fixed state at time `n` tends to zero. -/
theorem tendsto_lazyIntegerWalk_pow_comp_real_singleton (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (y : ℤ) :
    Tendsto (fun n : ℕ => ((lazyIntegerWalk ^ n) ∘ₘ ν).real {y}) atTop (𝓝 0) := by
  simpa using lazyIntegerWalk.tendsto_pow_comp_real_singleton_of_isAperiodic
    lazyIntegerWalk_isAperiodic ν y

end TauCeti.Probability
