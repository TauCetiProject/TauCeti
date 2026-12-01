/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.TransientLaw

/-!
# An absorbing two-state chain

The state `true` is absorbing, while `false` stays put with probability `p` and moves to
`true` with probability `1 - p`. The transition powers are explicit: the chance of still
being at `false` after `n` steps, starting there, is `p ^ n`.

This example also distinguishes entrance at time zero from positive-time return. Starting
at `false`, a missed first return is permanent, so any positive chance of absorption makes
the extended mean return time infinite. Starting at the absorbing state, entrance is at
zero and return is at one.

The return probability of `false` is `p`, so `false` is transient exactly when `p ≠ 1`, while
`true` is positive recurrent with mean return time one. Started at `false`, the number `V` of
positive-time visits to `false` satisfies `ℙ(V ≥ k) = p ^ k` and `𝔼 V = p / (1 - p)`; for
`p ≠ 1` it has the geometric law with success probability `1 - p`. The Green function at `false`
is `∑ n, p ^ n = (1 - p)⁻¹`, the mean number of visits when time zero is counted as well.

See J. R. Norris, *Markov Chains* (1997), §§1.1 and 1.3, for finite-state chains and
absorption, and §1.5 for recurrence, transience and the number of visits.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-- A two-state chain with absorbing state `true` and probability `p` of staying at `false`. -/
def absorbingChain (p : unitInterval) : Kernel Bool Bool :=
  Kernel.ofFunOfCountable fun b => if b then Measure.dirac true else bernoulliMeasure false true p

@[simp] theorem absorbingChain_false (p : unitInterval) :
    absorbingChain p false = bernoulliMeasure false true p := (rfl)

@[simp] theorem absorbingChain_true (p : unitInterval) :
    absorbingChain p true = Measure.dirac true := (rfl)

instance (p : unitInterval) : IsMarkovKernel (absorbingChain p) :=
  ⟨fun b => by cases b <;> simp only [absorbingChain_false, absorbingChain_true] <;> infer_instance⟩

/-- The absorbing state remains there at every time. -/
@[simp] theorem absorbingChain_pow_true (p : unitInterval) (n : ℕ) :
    (absorbingChain p ^ n) true = Measure.dirac true :=
  Kernel.pow_apply_eq_dirac_of_apply_eq_dirac (absorbingChain_true p) n

/-- The probability of remaining at `false` is the geometric survival probability. -/
@[simp] theorem absorbingChain_pow_false_false (p : unitInterval) (n : ℕ) :
    (absorbingChain p ^ n) false {false} = (unitInterval.toNNReal p : ℝ≥0∞) ^ n := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply]; simp
  | succ n ih =>
    rw [Kernel.pow_add_apply_singleton _ n 1]
    simp [ih, pow_succ]

/-- The full law started at `false`, including time zero and both endpoints of `p`. -/
theorem absorbingChain_pow_false (p : unitInterval) (n : ℕ) :
    (absorbingChain p ^ n) false = bernoulliMeasure false true (p ^ n) := by
  have hfalse : (absorbingChain p ^ n) false {false} =
      bernoulliMeasure false true (p ^ n) {false} := by
    simp only [absorbingChain_pow_false_false, MeasurableSpace.measurableSet_top,
      Set.mem_singleton_iff, Bool.true_eq_false, not_false_eq_true,
      bernoulliMeasure_apply_of_mem_of_notMem]
    rw [← ENNReal.coe_pow]
    congr 1
  apply Measure.ext_iff_singleton.mpr
  intro b
  cases b with
  | false => exact hfalse
  | true =>
    have hc : ({false} : Set Bool)ᶜ = {true} := by ext b; cases b <;> simp
    rw [← hc, measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
      measure_compl (measurableSet_singleton _) (measure_ne_top _ _), hfalse,
      measure_univ, measure_univ]

/-- The point mass at the absorbing state is stationary. -/
theorem absorbingChain_invariant_dirac (p : unitInterval) :
    (absorbingChain p).Invariant (Measure.dirac true) := by
  rw [Kernel.Invariant, Measure.dirac_bind (absorbingChain p).measurable, absorbingChain_true]

/-- The time-`n` law of the coordinate process agrees with the elementary survival law. -/
theorem absorbingChain_map_eval (p : unitInterval) (n : ℕ) :
    (markovChainLaw (Measure.dirac false) (absorbingChain p)).map (fun ω => ω n) =
      bernoulliMeasure false true (p ^ n) := by
  rw [Measure.markovChainLaw_map_eval]
  rw [Measure.dirac_bind (absorbingChain p ^ n).measurable, absorbingChain_pow_false]

/-- The mass at `false` at time `n` is the initial mass at `false` times the `n`-step
survival probability. -/
theorem absorbingChain_measure_setOf_apply_eq_false (p : unitInterval) (ν : Measure Bool) (n : ℕ) :
    markovChainLaw ν (absorbingChain p) {ω | ω n = false} =
      ν {false} * (unitInterval.toNNReal p : ℝ≥0∞) ^ n := by
  have hkernel : (fun b => (absorbingChain p ^ n) b {false}) =
      ({false} : Set Bool).indicator (fun _ => (unitInterval.toNNReal p : ℝ≥0∞) ^ n) := by
    funext b
    cases b <;> simp [Set.indicator]
  rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.bind_apply
    (measurableSet_singleton _) (absorbingChain p ^ n).aemeasurable, hkernel,
    lintegral_indicator_const (measurableSet_singleton _), mul_comm]

/-- Almost every path is nondecreasing: once absorbed, the chain never leaves `true`. -/
theorem ae_monotone_absorbingChain (p : unitInterval) (ν : Measure Bool) :
    ∀ᵐ ω ∂markovChainLaw ν (absorbingChain p), Monotone ω := by
  have hstep : ∀ n, ∀ᵐ ω ∂markovChainLaw ν (absorbingChain p), ω n ≤ ω (n + 1) := by
    intro n
    have hpair : Measurable (fun ω : ℕ → Bool => (ω n, ω (n + 1))) := by fun_prop
    have hs : MeasurableSet {b : Bool × Bool | b.1 ≤ b.2} := (Set.toFinite _).measurableSet
    rw [Measure.markovChainLaw_eq_comp]
    refine Measure.ae_comp_of_ae_ae (hs.preimage hpair) ?_
    apply ae_of_all
    intro b
    rw [Kernel.markovChainKernel_apply, ← ae_map_iff hpair.aemeasurable hs,
      markovChainLaw_map_pair_succ]
    apply (Measure.ae_compProd_iff hs).2
    apply ae_of_all
    intro x
    cases x <;> simp
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  exact monotone_nat_of_le_succ hω

/-- A return to `false` is either immediate or never occurs. -/
theorem ae_hittingAfter_false_absorbingChain (p : unitInterval) (ν : Measure Bool) :
    ∀ᵐ ω ∂markovChainLaw ν (absorbingChain p),
      hittingAfter (fun n ω => ω n) {false} 1 ω =
        if ω 1 = false then 1 else ⊤ := by
  filter_upwards [ae_monotone_absorbingChain p ν] with ω hω
  split_ifs with h
  · exact le_antisymm (hittingAfter_le_of_mem le_rfl h) (le_hittingAfter ω)
  · rw [hittingAfter_eq_top_iff]
    intro j hj
    have hm := hω hj
    cases h₁ : ω 1 <;> cases hⱼ : ω j <;>
      simp_all only [Set.mem_singleton_iff, Bool.true_eq_false, not_false_eq_true,
        not_true_eq_false]
    exact (by decide : ¬ ((true : Bool) ≤ false)) hm

/-- The probability of returning to `false` is its one-step survival probability.
In contrast, entrance at time zero has probability one. -/
theorem absorbingChain_return_probability (p : unitInterval) :
    markovChainLaw (Measure.dirac false) (absorbingChain p)
      {ω | hittingAfter (fun n ω => ω n) {false} 1 ω ≠ ⊤} = unitInterval.toNNReal p := by
  calc
    _ = markovChainLaw (Measure.dirac false) (absorbingChain p) {ω | ω 1 = false} := by
      apply measure_congr
      filter_upwards [ae_hittingAfter_false_absorbingChain p (Measure.dirac false)] with ω hω
      simp [hω]
    _ = _ := by simp [absorbingChain_measure_setOf_apply_eq_false]

/-- At the absorbing state entrance is at time zero and positive-time return is at time one. -/
theorem ae_hittingAfter_true_absorbingChain (p : unitInterval) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac true) (absorbingChain p),
      hittingAfter (fun n ω => ω n) {true} 0 ω = 0 ∧
      hittingAfter (fun n ω => ω n) {true} 1 ω = 1 := by
  have h : ∀ n, ∀ᵐ ω ∂markovChainLaw (Measure.dirac true) (absorbingChain p), ω n = true := by
    intro n
    have heval : Measurable (fun ω : ℕ → Bool => ω n) := measurable_pi_apply n
    apply (ae_map_iff heval.aemeasurable
      (p := fun b : Bool => b = true) (measurableSet_singleton true)).1
    rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (absorbingChain p ^ n).measurable,
      absorbingChain_pow_true]
    simp
  filter_upwards [h 0, h 1] with ω h₀ h₁
  exact ⟨le_antisymm (hittingAfter_le_of_mem le_rfl h₀) (le_hittingAfter ω),
    le_antisymm (hittingAfter_le_of_mem le_rfl h₁) (le_hittingAfter ω)⟩

/-! ### Recurrence, visits and the Green function -/

/-- The state `false` is recurrent exactly when the chain never leaves it. -/
@[simp] theorem absorbingChain_isRecurrent_false_iff (p : unitInterval) :
    (absorbingChain p).IsRecurrent false ↔ p = 1 := by
  rw [Kernel.isRecurrent_iff, absorbingChain_return_probability, ENNReal.coe_eq_one,
    ← NNReal.coe_eq_one, unitInterval.coe_toNNReal, Set.Icc.coe_eq_one]

/-- The state `false` is transient as soon as absorption has positive probability. -/
@[simp] theorem absorbingChain_isTransient_false_iff (p : unitInterval) :
    (absorbingChain p).IsTransient false ↔ p ≠ 1 := by
  rw [Kernel.isTransient_iff, absorbingChain_isRecurrent_false_iff]

/-- The absorbing state is returned to after exactly one step. -/
@[simp] theorem absorbingChain_meanReturnTime_true (p : unitInterval) :
    (absorbingChain p).meanReturnTime true = 1 :=
  Kernel.meanReturnTime_eq_one_of_apply_singleton_self (by simp)

/-- The absorbing state is positive recurrent. -/
@[simp] theorem absorbingChain_isPositiveRecurrent_true (p : unitInterval) :
    (absorbingChain p).IsPositiveRecurrent true := by
  simp [Kernel.isPositiveRecurrent_iff]

/-- The mean return time to `false` is one when the chain stays there, and infinite as soon as
absorption has positive probability, however small. -/
@[simp] theorem absorbingChain_meanReturnTime_false (p : unitInterval) :
    (absorbingChain p).meanReturnTime false = if p = 1 then 1 else ∞ := by
  split_ifs with hp
  · subst hp
    exact Kernel.meanReturnTime_eq_one_of_apply_singleton_self (by simp)
  · exact ((absorbingChain_isTransient_false_iff p).mpr hp).meanReturnTime_eq_top

/-- The state `false` is positive recurrent exactly when the chain never leaves it. -/
@[simp] theorem absorbingChain_isPositiveRecurrent_false_iff (p : unitInterval) :
    (absorbingChain p).IsPositiveRecurrent false ↔ p = 1 := by
  rw [Kernel.isPositiveRecurrent_iff, absorbingChain_meanReturnTime_false]
  split_ifs with hp <;> simp [hp]

/-- Started at `false`, the chain visits `false` at least `k` times at positive times with
probability `p ^ k`. The visits are counted in `ℕ∞`, so the case `p = 1` is included. -/
theorem absorbingChain_measure_setOf_le_encard_setOf_succ_eq_false (p : unitInterval) (k : ℕ) :
    markovChainLaw (Measure.dirac false) (absorbingChain p)
      {x | (k : ℕ∞) ≤ {n | x (n + 1) = false}.encard} = (unitInterval.toNNReal p : ℝ≥0∞) ^ k := by
  rw [Kernel.markovChainLaw_dirac_setOf_le_encard_setOf_succ_eq,
    absorbingChain_return_probability]

/-- Started at `false`, the mean number of positive-time visits to `false` is `p / (1 - p)`,
infinite when `p = 1`. -/
theorem absorbingChain_lintegral_encard_setOf_succ_eq_false (p : unitInterval) :
    ∫⁻ x, ({n | x (n + 1) = false}.encard : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac false) (absorbingChain p) =
      (unitInterval.toNNReal p : ℝ≥0∞) / (1 - unitInterval.toNNReal p) := by
  rw [Kernel.lintegral_encard_setOf_succ_eq_markovChainLaw_dirac,
    absorbingChain_return_probability]

/-- Started at `false`, the mean number of visits to `false`, counting time zero, is
`(1 - p)⁻¹`. This exceeds the mean number of positive-time visits by one. -/
theorem absorbingChain_lintegral_encard_setOf_eq_false (p : unitInterval) :
    ∫⁻ x, ({n | x n = false}.encard : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac false) (absorbingChain p) =
      (1 - unitInterval.toNNReal p : ℝ≥0∞)⁻¹ := by
  rw [Measure.lintegral_encard_setOf_eq_markovChainLaw,
    Kernel.markovChainLaw_dirac_setOf_hittingAfter_zero_ne_top, one_mul,
    absorbingChain_return_probability]

/-- **The Green function at `false`.** The expected number of visits to `false` of the chain
started there, `∑ n, p ^ n`, is `(1 - p)⁻¹`. -/
theorem absorbingChain_tsum_pow_apply_false_false (p : unitInterval) :
    ∑' n : ℕ, (absorbingChain p ^ n) false {false} = (1 - unitInterval.toNNReal p : ℝ≥0∞)⁻¹ := by
  simp_rw [absorbingChain_pow_false_false, ENNReal.tsum_geometric]

/-- Started at `false`, the number of positive-time visits to `false` has the geometric law with
success probability `1 - p`, the probability of absorption at each step. For `p = 1` the visits
are infinite, so their `Set.ncard` is zero, and `geometricMeasure 0` is the point mass at zero. -/
theorem absorbingChain_hasLaw_ncard_setOf_succ_eq_false (p : unitInterval) :
    HasLaw (fun x : ℕ → Bool => {n | x (n + 1) = false}.ncard)
      (geometricMeasure (unitInterval.symm p))
      (markovChainLaw (Measure.dirac false) (absorbingChain p)) := by
  by_cases hp : p = 1
  · subst hp
    rw [unitInterval.symm_one, geometricMeasure_zero]
    refine hasLaw_dirac_of_ae_eq ?_
    filter_upwards [Kernel.isRecurrent_iff_ae_encard_setOf_succ_eq_eq_top.mp
      ((absorbingChain_isRecurrent_false_iff 1).mpr rfl)] with x hx
    exact (Set.encard_eq_top_iff.mp hx).ncard
  · refine Kernel.hasLaw_ncard_setOf_succ_eq_geometricMeasure _ _
      (unitInterval.symm_eq_zero.not.mpr hp) ?_
    rw [absorbingChain_return_probability, unitInterval.coe_symm_eq, sub_sub_cancel,
      ← unitInterval.coe_toNNReal, ENNReal.ofReal_coe_nnreal]

end TauCeti.Probability
