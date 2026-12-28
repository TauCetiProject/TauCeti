/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.Process.Occupation.Measure
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.Kernel.Invariance

/-!
# Positive recurrence, cycle occupation measures, and Kac's theorem

Let `κ : Kernel α α` be a Markov transition kernel on a space with measurable singletons, write
`ℙ_x = markovChainLaw (dirac x) κ` for the path law of the chain started at `x`, and write
`T_x⁺ = fun ω ↦ Function.hittingAfter ω {x} 1` for the first positive return time to `x`, with
extended expectation `κ.meanReturnTime x` in `ℝ≥0∞`.

* A state `x` is *positive recurrent* (`κ.IsPositiveRecurrent x`) when `κ.meanReturnTime x < ∞`.
  Since transient states have infinite mean return time, every positive recurrent state is
  recurrent (`IsPositiveRecurrent.isRecurrent`).
* The *cycle occupation measure* `κ.cycleOccupation x` sums the laws of `X_n` restricted to the
  events `{n < T_x⁺}` before the first positive return to `x`. It assigns mass `1` to `{x}` and
  total mass `κ.meanReturnTime x` to `Set.univ`, and satisfies the exact one-step balance
  `κ ∘ₘ κ.cycleOccupation x = ℙ_x(T_x⁺ ≠ ⊤) • dirac x + (κ.cycleOccupation x).restrict {x}ᶜ`.
  In particular, `κ.cycleOccupation x` is always superharmonic (`κ ∘ₘ μ ≤ μ`), and is `κ`-invariant
  whenever `x` is recurrent (`IsRecurrent.invariant_cycleOccupation`).
* Conversely, `κ.cycleOccupation x` is the minimal subinvariant measure normalized at `x`: every
  measure `μ` with `κ ∘ₘ μ ≤ μ` satisfies `μ {x} • κ.cycleOccupation x ≤ μ`, hence
  `μ {x} * κ.meanReturnTime x ≤ μ Set.univ`. Consequently any finite `κ`-invariant measure vanishes
  on states that are not positive recurrent, and positive recurrence is inherited along reachability
  (`IsPositiveRecurrent.of_reaches`).
* When singletons are measurable and `κ` is irreducible with respect to counting measure
  (`[IsIrreducible Measure.count κ]`, which forces `α` to be countable), every `κ`-invariant measure
  `μ` equals `μ {x} • κ.cycleOccupation x` at any recurrent state `x`, even if `μ {x} = ∞`. A
  `κ`-invariant probability measure exists if and only if some (equivalently, on a nonempty space,
  every) state is positive recurrent. It is unique, equals
  `(κ.meanReturnTime x)⁻¹ • κ.cycleOccupation x`, and
  satisfies Kac's formula `π {x} = (κ.meanReturnTime x)⁻¹` with no aperiodicity assumption. In
  particular, every finite nonempty irreducible chain is positive recurrent and admits a unique
  invariant probability measure.

As checks on the definitions, for a deterministic kernel `deterministic f hf` positive recurrence
coincides with `x ∈ Function.periodicPts f`, and the cycle occupation measure sums the point
masses `Measure.dirac (f^[k] x)` for `k < Function.minimalPeriod f x` on `Function.periodicPts f`
and over all `k : ℕ` along the forward trajectory (counting multiplicity) off it; for a constant
point-mass kernel `const α (dirac a)` positive recurrence holds precisely at `x = a`.

## Main definitions

* `ProbabilityTheory.Kernel.IsPositiveRecurrent`: finiteness of `κ.meanReturnTime x`.
* `ProbabilityTheory.Kernel.cycleOccupation`: expected occupation measure in one return cycle.
* `ProbabilityTheory.Kernel.cycleStep`: the law of `X_n` on `{n < T_x⁺}`, the `n`-th summand of the
  cycle occupation measure.

## Main statements

* `ProbabilityTheory.Kernel.restrict_map_shift_iterate_eq_markovChainLaw_cycleStep`: the Markov
  property at time `n` on `{n < T_x⁺}`, with its forms
  `ProbabilityTheory.Kernel.setLIntegral_lt_hittingAfter_comp_shift_iterate` and
  `ProbabilityTheory.Kernel.setIntegral_lt_hittingAfter_comp_shift_iterate` for functionals of the
  path seen from time `n`.
* `ProbabilityTheory.Kernel.comp_cycleOccupation_eq` and
  `ProbabilityTheory.Kernel.IsRecurrent.invariant_cycleOccupation`: one-step balance and invariance
  of the cycle occupation measure at a recurrent state.
* `ProbabilityTheory.Kernel.smul_cycleOccupation_le_of_comp_le` and
  `ProbabilityTheory.Kernel.Invariant.smul_cycleOccupation_le`: minimality of `cycleOccupation`
  among subinvariant and invariant measures.
* `ProbabilityTheory.Kernel.IsPositiveRecurrent.of_reaches` and
  `ProbabilityTheory.Kernel.Communicates.isPositiveRecurrent_iff`: positive recurrence propagates
  to reachable states.
* `ProbabilityTheory.Kernel.Invariant.eq_smul_cycleOccupation`: on a counting-measure-irreducible
  chain with measurable singletons and a recurrent state, every invariant measure is a multiple
  of the cycle occupation measure at that state.
* `ProbabilityTheory.Kernel.Invariant.isPositiveRecurrent`: on a counting-measure-irreducible chain
  with a nonzero finite invariant measure, every state is positive recurrent.
* `ProbabilityTheory.Kernel.Invariant.eq_measure_univ_smul`: on a counting-measure-irreducible
  chain with measurable singletons and an invariant probability `π`, every invariant measure
  equals its total mass times `π`.
* `ProbabilityTheory.Kernel.Invariant.apply_singleton_eq_inv_meanReturnTime`: Kac's formula
  `π {x} = (κ.meanReturnTime x)⁻¹`.
* `ProbabilityTheory.Kernel.exists_invariant_probability_iff_forall_isPositiveRecurrent`,
  `ProbabilityTheory.Kernel.exists_invariant_probability_iff_exists_isPositiveRecurrent`, and
  `ProbabilityTheory.Kernel.IsPositiveRecurrent.existsUnique_invariant_probability`: existence and
  uniqueness of invariant probability measures on irreducible chains.
* `ProbabilityTheory.Kernel.isPositiveRecurrent_of_finite` and
  `ProbabilityTheory.Kernel.existsUnique_invariant_probability`: every finite nonempty irreducible
  chain is positive recurrent and has a unique invariant probability measure.
* `ProbabilityTheory.Kernel.isPositiveRecurrent_deterministic`,
  `ProbabilityTheory.Kernel.cycleOccupation_deterministic`, and
  `ProbabilityTheory.Kernel.isPositiveRecurrent_const_dirac`: deterministic and constant-kernel
  evaluations.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.7 (Theorems 1.7.5, 1.7.6, and
  1.7.7).
* Olav Kallenberg, *Foundations of Modern Probability*, 2nd edition, Springer, 2002, Theorem 8.6.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-! ### Positive recurrence -/

/-- A state `x` is **positive recurrent** under `κ` when its mean return time is finite. -/
def IsPositiveRecurrent (κ : Kernel α α) [IsMarkovKernel κ] (x : α) : Prop :=
  κ.meanReturnTime x < ∞

/-- Defining equivalence for `Kernel.IsPositiveRecurrent`. -/
theorem isPositiveRecurrent_iff (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    κ.IsPositiveRecurrent x ↔ κ.meanReturnTime x < ∞ := (Iff.rfl)

/-- Congruence in the kernel argument of `Kernel.IsPositiveRecurrent`. -/
theorem isPositiveRecurrent_congr {κ η : Kernel α α} [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : κ = η) (x : α) :
    κ.IsPositiveRecurrent x ↔ η.IsPositiveRecurrent x := by
  subst h
  rfl

/-- Elimination of `Kernel.IsPositiveRecurrent` to `κ.meanReturnTime x < ∞`. -/
theorem IsPositiveRecurrent.meanReturnTime_lt_top {κ : Kernel α α} [IsMarkovKernel κ] {x : α}
    (hx : κ.IsPositiveRecurrent x) : κ.meanReturnTime x < ∞ :=
  hx

/-- Elimination of `Kernel.IsPositiveRecurrent` to `κ.meanReturnTime x ≠ ∞`. -/
theorem IsPositiveRecurrent.meanReturnTime_ne_top {κ : Kernel α α} [IsMarkovKernel κ] {x : α}
    (hx : κ.IsPositiveRecurrent x) : κ.meanReturnTime x ≠ ∞ :=
  hx.meanReturnTime_lt_top.ne

/-- Every positive recurrent state is recurrent. -/
theorem IsPositiveRecurrent.isRecurrent {κ : Kernel α α} [IsMarkovKernel κ] {x : α}
    (hx : κ.IsPositiveRecurrent x) : κ.IsRecurrent x :=
  isRecurrent_of_meanReturnTime_ne_top hx.meanReturnTime_ne_top

/-- A positive recurrent state is not transient. -/
theorem IsPositiveRecurrent.not_isTransient {κ : Kernel α α} [IsMarkovKernel κ] {x : α}
    (hx : κ.IsPositiveRecurrent x) : ¬ κ.IsTransient x := by
  rw [isTransient_iff, not_not]
  exact hx.isRecurrent

/-- A transient state is not positive recurrent. -/
theorem IsTransient.not_isPositiveRecurrent {κ : Kernel α α} [IsMarkovKernel κ] {x : α}
    (hx : κ.IsTransient x) : ¬ κ.IsPositiveRecurrent x :=
  fun h => h.not_isTransient hx

/-- A positive recurrent state has divergent Green function `∑' n, (κ ^ n) x {x} = ∞`. -/
theorem IsPositiveRecurrent.tsum_pow_apply_singleton_self_eq_top [MeasurableSingletonClass α]
    {κ : Kernel α α} [IsMarkovKernel κ] {x : α} (hx : κ.IsPositiveRecurrent x) :
    ∑' n : ℕ, (κ ^ n) x {x} = ∞ :=
  isRecurrent_iff_tsum_eq_top.mp hx.isRecurrent

/-! ### Expected occupation in one return cycle -/

/-- The time-`n` pre-return occupation measure of the chain started at `x`: the law of `X_n`
restricted to `{n < T_x⁺}`, the `n`-th summand of `Measure.occupationMeasure_def`. -/
noncomputable def cycleStep (κ : Kernel α α) [IsMarkovKernel κ] (x : α) (n : ℕ) :
    Measure α :=
  ((markovChainLaw (Measure.dirac x) κ).restrict
    {w | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}).map fun w => w n

/-- **Expected occupation measure in one return cycle** started at `x`: when `{x}` is measurable,
for a measurable set `s`, `κ.cycleOccupation x s` is the expected number of times `n < T_x⁺` before
the first positive return to `x` at which the chain started at `x` visits `s`. In general it is the
sum of outer measures in `ProbabilityTheory.Kernel.cycleOccupation_apply`. -/
noncomputable def cycleOccupation (κ : Kernel α α) [IsMarkovKernel κ] (x : α) : Measure α :=
  (markovChainLaw (Measure.dirac x) κ).occupationMeasure (fun n w => w n)
    (fun ω : ℕ → α ↦ Function.hittingAfter ω {x} 1)

/-- The cycle occupation measure is the occupation measure, before the first positive return time
to `x`, of the coordinate process of the chain started at `x`. -/
theorem cycleOccupation_eq_occupationMeasure (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    κ.cycleOccupation x =
      (markovChainLaw (Measure.dirac x) κ).occupationMeasure (fun n w => w n)
        (fun ω : ℕ → α ↦ Function.hittingAfter ω {x} 1) := (rfl)

theorem cycleStep_def (κ : Kernel α α) [IsMarkovKernel κ] (x : α) (n : ℕ) :
    κ.cycleStep x n = ((markovChainLaw (Measure.dirac x) κ).restrict
      {w | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}).map fun w => w n :=
  (rfl)

/-- The cycle occupation measure is the sum over the times `n` of the laws of `X_n` restricted to
`{n < T_x⁺}`. -/
theorem cycleOccupation_eq_sum_cycleStep (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    κ.cycleOccupation x = Measure.sum (cycleStep κ x) := by
  rw [cycleOccupation_eq_occupationMeasure, Measure.occupationMeasure_def]
  rfl

/-- The cycle occupation measure at any state of a Markov kernel is s-finite, as a countable sum
of pushforwards of restricted probability laws. -/
instance instSFiniteCycleOccupation (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    SFinite (κ.cycleOccupation x) := by
  rw [cycleOccupation_eq_occupationMeasure]
  infer_instance

/-- Congruence in the kernel argument of `Kernel.cycleOccupation`. -/
theorem cycleOccupation_congr {κ η : Kernel α α} [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : κ = η) (x : α) :
    κ.cycleOccupation x = η.cycleOccupation x := by
  subst h
  rfl

/-- On any measurable set `s`, `κ.cycleOccupation x s` sums the measures `ℙ_x(X_n ∈ s ∧ n < T_x⁺)`
of the pre-return visits. For measurable `{x}` these are the visit probabilities; in general they
are outer measures. -/
theorem cycleOccupation_apply (κ : Kernel α α) [IsMarkovKernel κ] (x : α) {s : Set α}
    (hs : MeasurableSet s) :
    κ.cycleOccupation x s =
      ∑' n : ℕ, markovChainLaw (Measure.dirac x) κ
        {w | w n ∈ s ∧ (n : WithTop ℕ) < Function.hittingAfter w {x} 1} := by
  rw [cycleOccupation_eq_occupationMeasure]
  exact Measure.occupationMeasure_apply (fun n => (measurable_pi_apply n).aemeasurable) hs

/-- Singleton evaluation of `Kernel.cycleOccupation`. -/
theorem cycleOccupation_apply_singleton [MeasurableSingletonClass α] (κ : Kernel α α)
    [IsMarkovKernel κ] (x y : α) :
    κ.cycleOccupation x {y} =
      ∑' n : ℕ, markovChainLaw (Measure.dirac x) κ
        {w | w n = y ∧ (n : WithTop ℕ) < Function.hittingAfter w {x} 1} := by
  simpa using κ.cycleOccupation_apply x (measurableSet_singleton y)

/-- Integrating a measurable nonnegative function against `κ.cycleOccupation x` computes its
expected sum over one return cycle `{n < T_x⁺}`. -/
theorem lintegral_cycleOccupation [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    (x : α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂κ.cycleOccupation x =
      ∫⁻ w, ∑' n : ℕ,
        {w | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}.indicator
          (fun w => f (w n)) w
        ∂markovChainLaw (Measure.dirac x) κ := by
  rw [cycleOccupation_eq_occupationMeasure]
  exact Measure.lintegral_occupationMeasure_eq_lintegral_tsum
    (fun n => (measurable_pi_apply n).aemeasurable)
    (fun n => (measurableSet_lt measurable_const
      (measurable_hittingAfter_coord (measurableSet_singleton x) 1)).nullMeasurableSet)
    hf.aemeasurable

/-- The total mass of the cycle occupation measure is the mean return time. -/
@[simp]
theorem cycleOccupation_univ [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    (x : α) :
    κ.cycleOccupation x Set.univ = κ.meanReturnTime x := by
  rw [cycleOccupation_eq_occupationMeasure, meanReturnTime_def]
  exact Measure.occupationMeasure_univ (fun n => (measurable_pi_apply n).aemeasurable)
    fun n => (measurableSet_lt measurable_const
      (measurable_hittingAfter_coord (measurableSet_singleton x) 1)).nullMeasurableSet

/-- The total mass of the cycle occupation measure around `x` is at least `κ.meanReturnTime x`,
even without measurable singletons. -/
theorem meanReturnTime_le_cycleOccupation_univ (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    κ.meanReturnTime x ≤ κ.cycleOccupation x Set.univ := by
  rw [cycleOccupation_eq_occupationMeasure]
  exact meanReturnTime_def.trans_le (Measure.lintegral_le_occupationMeasure_univ
    fun n => (measurable_pi_apply n).aemeasurable)

/-- At any state that is not positive recurrent, the cycle occupation measure has infinite total
mass, even without measurable singletons. -/
theorem cycleOccupation_univ_eq_top_of_not_isPositiveRecurrent {κ : Kernel α α} [IsMarkovKernel κ]
    {x : α} (hx : ¬ κ.IsPositiveRecurrent x) :
    κ.cycleOccupation x Set.univ = ∞ :=
  top_unique ((not_lt_top_iff.mp ((isPositiveRecurrent_iff κ x).not.mp hx)) ▸
    κ.meanReturnTime_le_cycleOccupation_univ x)

/-- At any state that is not positive recurrent, the cycle occupation measure is not finite. -/
theorem not_isFiniteMeasure_cycleOccupation_of_not_isPositiveRecurrent {κ : Kernel α α}
    [IsMarkovKernel κ] {x : α} (hx : ¬ κ.IsPositiveRecurrent x) :
    ¬ IsFiniteMeasure (κ.cycleOccupation x) :=
  fun _ => (measure_lt_top (κ.cycleOccupation x) Set.univ).ne
    (cycleOccupation_univ_eq_top_of_not_isPositiveRecurrent hx)

/-- If `x` does not reach `y`, the cycle occupation measure around `x` assigns mass zero to `{y}`.
No measurability of singletons is needed. -/
theorem cycleOccupation_singleton_eq_zero_of_not_reaches {κ : Kernel α α} [IsMarkovKernel κ]
    {x y : α} (hxy : ¬ κ.Reaches x y) :
    κ.cycleOccupation x {y} = 0 := by
  rw [cycleOccupation_eq_occupationMeasure, Measure.occupationMeasure_def,
    Measure.sum_apply_eq_zero]
  intro n
  have hle : ((markovChainLaw (Measure.dirac x) κ).restrict
      {w | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}).map (fun w => w n) {y} ≤
      (κ ^ n) x {y} := by
    simpa only [Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ n).measurable] using
      Measure.map_restrict_le_map (μ := markovChainLaw (Measure.dirac x) κ)
        (measurable_pi_apply (X := fun _ : ℕ => α) n).aemeasurable _ ({y} : Set α)
  exact nonpos_iff_eq_zero.mp (hle.trans (not_lt.mp fun hn => hxy ((reaches_def x y).mpr ⟨n, hn⟩)))

/-- On a countable state space, almost every state charged by the law of `X_n` on `{n < T_x⁺}` is
reachable from `x`. -/
theorem ae_reaches_cycleStep [Countable α] (κ : Kernel α α) [IsMarkovKernel κ] (x : α) (n : ℕ) :
    ∀ᵐ y ∂κ.cycleStep x n, κ.Reaches x y := by
  refine ae_iff_of_countable.mpr fun y hy => by_contra fun hxy => hy ?_
  refine le_antisymm ?_ zero_le
  rw [← cycleOccupation_singleton_eq_zero_of_not_reaches hxy, cycleOccupation_eq_sum_cycleStep]
  exact Measure.le_sum (cycleStep κ x) n {y}

/-- At time `0` the chain started at `x` is at `x` and has not yet returned, so `cycleStep κ x 0`
is the point mass at `x`. -/
@[simp]
theorem cycleStep_zero (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    cycleStep κ x 0 = Measure.dirac x := by
  have hu : {w : ℕ → α | (0 : WithTop ℕ) < Function.hittingAfter w {x} 1} = Set.univ :=
    Set.eq_univ_of_forall fun w =>
      (by decide : (0 : WithTop ℕ) < 1).trans_le (Function.start_le_hittingAfter _ _ _)
  simp [cycleStep, hu]

/-- After time `0` the law of `X_n` on `{n < T_x⁺}` gives no mass to `x`: a visit to `x` at a
positive time `n` forces `T_x⁺ ≤ n`. -/
theorem cycleStep_succ_singleton_self [MeasurableSingletonClass α] (κ : Kernel α α)
    [IsMarkovKernel κ] (x : α) (n : ℕ) :
    cycleStep κ x (n + 1) {x} = 0 := by
  rw [cycleStep, Measure.map_apply (measurable_pi_apply (n + 1)) (measurableSet_singleton x),
    Measure.restrict_apply ((measurableSet_singleton x).preimage (measurable_pi_apply (n + 1)))]
  refine measure_mono_null (fun w hw => ?_) measure_empty
  have hle : Function.hittingAfter w {x} 1 ≤ ((n + 1 : ℕ) : WithTop ℕ) :=
    Function.hittingAfter_le_of_mem (Nat.le_add_left 1 n) hw.1
  exact False.elim (hw.2.trans_le hle).false

/-- Before its first positive return to `x`, the chain visits `x` once, at time `0`. -/
@[simp]
theorem cycleOccupation_singleton_self [MeasurableSingletonClass α] (κ : Kernel α α)
    [IsMarkovKernel κ] (x : α) :
    κ.cycleOccupation x {x} = 1 := by
  have hsum : κ.cycleOccupation x {x} = ∑' n : ℕ, cycleStep κ x n {x} := by
    rw [cycleOccupation_eq_sum_cycleStep]
    exact Measure.sum_apply _ (measurableSet_singleton x)
  rw [hsum, tsum_eq_zero_add' CompleteLattice.summable, cycleStep_zero]
  simp [cycleStep_succ_singleton_self]

/-- Decomposing `κ.cycleOccupation x` at `{x}` and `{x}ᶜ` splits off the unit mass at `x`. -/
theorem cycleOccupation_eq_dirac_add_restrict_compl [MeasurableSingletonClass α] (κ : Kernel α α)
    [IsMarkovKernel κ] (x : α) :
    κ.cycleOccupation x = Measure.dirac x + (κ.cycleOccupation x).restrict {x}ᶜ := by
  conv_lhs => rw [← Measure.restrict_add_restrict_compl (measurableSet_singleton x)
    (μ := κ.cycleOccupation x)]
  rw [Measure.restrict_singleton, cycleOccupation_singleton_self, one_smul]

/-- **The Markov property before the first return.** On the event `{n < T_x⁺}`, which is
determined by the path up to time `n`, the path of the chain started at `x` seen from time `n` is
the chain started from `cycleStep κ x n`, the law of `X_n` on that event. -/
theorem restrict_map_shift_iterate_eq_markovChainLaw_cycleStep [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] (x : α) (n : ℕ) :
    ((markovChainLaw (Measure.dirac x) κ).restrict
        {w | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}).map (shift α)^[n] =
      markovChainLaw (κ.cycleStep x n) κ := by
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α))
      (fun ω : ℕ → α ↦ Function.hittingAfter ω {x} 1) :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton x)
  have hEn := hτ.measurableSet_gt n
  rw [Filtration.piLE_eq_comap_prefix] at hEn
  obtain ⟨A, hA, hAE⟩ := hEn
  have hshift := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ n hA
  rw [hAE] at hshift
  exact hshift

/-- The Markov property at time `n` on `{n < T_x⁺}`, for functionals with values in `[0, ∞]`: the
integral over that event of a functional `G` of the path seen from time `n` is the integral against
`cycleStep κ x n`, the law of `X_n` on the event, of the expectation of `G` for the chain started
at `X_n`. -/
theorem setLIntegral_lt_hittingAfter_comp_shift_iterate [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] (x : α) (n : ℕ) {G : (ℕ → α) → ℝ≥0∞}
    (hG : AEMeasurable G (markovChainLaw (κ.cycleStep x n) κ)) :
    ∫⁻ w in {w | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}, G ((shift α)^[n] w)
        ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, ∫⁻ v, G v ∂markovChainLaw (Measure.dirac y) κ ∂κ.cycleStep x n := by
  have hG' := hG
  rw [← restrict_map_shift_iterate_eq_markovChainLaw_cycleStep] at hG'
  rw [Measure.markovChainLaw_eq_comp] at hG
  rw [← lintegral_map' hG' (measurable_shift_iterate n).aemeasurable,
    restrict_map_shift_iterate_eq_markovChainLaw_cycleStep, Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind (Kernel.aemeasurable _) hG]
  simp only [Kernel.markovChainKernel_apply]

/-- The Markov property at time `n` on `{n < T_x⁺}`, for functionals `G` with values in a normed
space that are integrable for the chain started from `cycleStep κ x n`, the law of `X_n` on that
event. -/
theorem setIntegral_lt_hittingAfter_comp_shift_iterate [MeasurableSingletonClass α]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : Kernel α α) [IsMarkovKernel κ] (x : α) (n : ℕ) {G : (ℕ → α) → E}
    (hG : Integrable G (markovChainLaw (κ.cycleStep x n) κ)) :
    ∫ w in {w | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}, G ((shift α)^[n] w)
        ∂markovChainLaw (Measure.dirac x) κ =
      ∫ y, ∫ v, G v ∂markovChainLaw (Measure.dirac y) κ ∂κ.cycleStep x n := by
  have hG' := hG
  rw [← restrict_map_shift_iterate_eq_markovChainLaw_cycleStep] at hG'
  rw [← MeasureTheory.integral_map (measurable_shift_iterate n).aemeasurable hG'.1,
    restrict_map_shift_iterate_eq_markovChainLaw_cycleStep, Measure.markovChainLaw_eq_comp,
    Measure.integral_bind (Kernel.aemeasurable _) (by rwa [← Measure.markovChainLaw_eq_comp])]
  simp only [Kernel.markovChainKernel_apply]

/-- Pushing `cycleStep κ x n` forward by one `κ`-step yields the law of `X_{n + 1}` on `{n < T_x⁺}`,
by the Markov property at the fixed time `n`. -/
private theorem comp_cycleStep [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    (x : α) (n : ℕ) :
    κ ∘ₘ cycleStep κ x n =
      ((markovChainLaw (Measure.dirac x) κ).restrict
        {w | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}).map fun w => w (n + 1) := by
  have heval := congrArg (fun μ : Measure (ℕ → α) => μ.map fun u => u 1)
    (restrict_map_shift_iterate_eq_markovChainLaw_cycleStep κ x n)
  rw [Measure.map_map (measurable_pi_apply 1) (measurable_shift_iterate n),
    Measure.markovChainLaw_map_eval, pow_one] at heval
  simpa [cycleStep, Function.comp_def, shift_iterate_apply, Nat.add_comm 1 n] using heval.symm

/-- Splitting `{n < T_x⁺}` into `{n + 1 < T_x⁺}` and `{T_x⁺ = n + 1}` decomposes one `κ`-step from
`cycleStep κ x n` into `cycleStep κ x (n + 1)` plus the return mass at `x`. -/
theorem comp_cycleStep_eq [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    (x : α) (n : ℕ) :
    κ ∘ₘ cycleStep κ x n =
      cycleStep κ x (n + 1) +
        markovChainLaw (Measure.dirac x) κ
          {w | Function.hittingAfter w {x} 1 = ((n + 1 : ℕ) : WithTop ℕ)} •
            Measure.dirac x := by
  set P := markovChainLaw (Measure.dirac x) κ
  set τ := (fun ω : ℕ → α ↦ Function.hittingAfter ω {x} 1)
  have hτ : Measurable τ := measurable_hittingAfter_coord (measurableSet_singleton x) 1
  set E₁ : Set (ℕ → α) := {w | ((n + 1 : ℕ) : WithTop ℕ) < τ w}
  set F : Set (ℕ → α) := {w | τ w = ((n + 1 : ℕ) : WithTop ℕ)}
  have hF : MeasurableSet F := (measurableSet_singleton _).preimage hτ
  have hdisj : Disjoint E₁ F :=
    Set.disjoint_left.2 fun w (hw₁ : ((n + 1 : ℕ) : WithTop ℕ) < τ w)
      (hw₂ : τ w = ((n + 1 : ℕ) : WithTop ℕ)) => (hw₂ ▸ hw₁).false
  have hunion : {w | (n : WithTop ℕ) < τ w} = E₁ ∪ F := by
    ext w
    simp only [E₁, F, Set.mem_union, Set.mem_ofPred_eq]
    induction τ w using WithTop.recTopCoe with
    | top => exact ⟨fun _ => Or.inl (WithTop.coe_lt_top _), fun _ => WithTop.coe_lt_top _⟩
    | coe m =>
      have hlt₁ : (n : WithTop ℕ) < WithTop.some m ↔ n < m := WithTop.coe_lt_coe
      have hlt₂ : ((n + 1 : ℕ) : WithTop ℕ) < WithTop.some m ↔ n + 1 < m := WithTop.coe_lt_coe
      have heq : WithTop.some m = ((n + 1 : ℕ) : WithTop ℕ) ↔ m = n + 1 := WithTop.coe_inj
      rw [hlt₁, hlt₂, heq]
      omega
  have hFx : ∀ w ∈ F, w (n + 1) = x := fun w (hw : τ w = ((n + 1 : ℕ) : WithTop ℕ)) => by
    have hne : τ w ≠ ⊤ := by
      rw [hw]
      exact WithTop.coe_ne_top
    have hmem : w (τ w).untopA ∈ ({x} : Set α) := Function.hittingAfter_mem_of_ne_top hne
    rw [hw, Set.mem_singleton_iff] at hmem
    exact hmem
  rw [comp_cycleStep, hunion, Measure.restrict_union hdisj hF,
    Measure.map_add _ _ (measurable_pi_apply (n + 1)),
    Measure.map_congr (ae_restrict_of_forall_mem hF hFx), Measure.map_const,
    Measure.restrict_apply_univ]
  rfl

/-- Away from `x`, pushing `cycleStep κ x n` forward by `κ` gives `cycleStep κ x (n + 1)`. -/
private theorem restrict_compl_singleton_comp_cycleStep [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] (x : α) (n : ℕ) :
    (κ ∘ₘ cycleStep κ x n).restrict {x}ᶜ = cycleStep κ x (n + 1) := by
  have hdirac : (Measure.dirac x).restrict ({x}ᶜ : Set α) = 0 :=
    Measure.restrict_eq_zero.2 (by simp)
  have hself : (cycleStep κ x (n + 1)).restrict {x}ᶜ = cycleStep κ x (n + 1) := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    simpa using cycleStep_succ_singleton_self κ x n
  rw [comp_cycleStep_eq, Measure.restrict_add, Measure.restrict_smul, hdirac, smul_zero, add_zero,
    hself]

private theorem sum_cycleStep_succ_eq_restrict_compl [MeasurableSingletonClass α] (κ : Kernel α α)
    [IsMarkovKernel κ] (x : α) :
    Measure.sum (fun n : ℕ => cycleStep κ x (n + 1)) =
      (κ.cycleOccupation x).restrict {x}ᶜ := by
  ext s hs
  have h0 : (cycleStep κ x 0).restrict ({x}ᶜ : Set α) = 0 := by
    rw [cycleStep_zero]
    exact Measure.restrict_eq_zero.2 (by simp)
  have hsucc : ∀ n : ℕ, (cycleStep κ x (n + 1)).restrict {x}ᶜ = cycleStep κ x (n + 1) := fun n => by
    rw [← restrict_compl_singleton_comp_cycleStep,
      Measure.restrict_restrict (measurableSet_singleton x).compl, Set.inter_self]
  have hrestr : (κ.cycleOccupation x).restrict {x}ᶜ =
      Measure.sum fun n : ℕ => (cycleStep κ x n).restrict {x}ᶜ := by
    rw [cycleOccupation_eq_sum_cycleStep]
    exact Measure.restrict_sum_of_countable _ _
  rw [hrestr, Measure.sum_apply _ hs, Measure.sum_apply _ hs, eq_comm,
    tsum_eq_zero_add' CompleteLattice.summable, h0]
  simp [hsucc]

/-- **One-step balance for the cycle occupation measure.** Pushing `κ.cycleOccupation x` forward by
one step of `κ` replaces the initial unit mass at `x` by the return probability `ℙ_x(T_x⁺ ≠ ⊤)` at
`x`, while preserving the occupation measure on `{x}ᶜ`. -/
theorem comp_cycleOccupation_eq [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    (x : α) :
    κ ∘ₘ κ.cycleOccupation x =
      markovChainLaw (Measure.dirac x) κ
        {w | Function.hittingAfter w {x} 1 ≠ ⊤} • Measure.dirac x +
        (κ.cycleOccupation x).restrict {x}ᶜ := by
  set P := markovChainLaw (Measure.dirac x) κ
  set τ := (fun ω : ℕ → α ↦ Function.hittingAfter ω {x} 1)
  have hτ : Measurable τ := measurable_hittingAfter_coord (measurableSet_singleton x) 1
  set F : ℕ → Set (ℕ → α) := fun n => {w | τ w = ((n + 1 : ℕ) : WithTop ℕ)}
  have hFm : ∀ n, MeasurableSet (F n) := fun n => (measurableSet_singleton _).preimage hτ
  have hdisj : Pairwise (Function.onFun Disjoint F) := fun m n hmn =>
    Set.disjoint_left.2 fun w (hm : τ w = ((m + 1 : ℕ) : WithTop ℕ))
      (hn : τ w = ((n + 1 : ℕ) : WithTop ℕ)) =>
      hmn (Nat.succ.inj (WithTop.coe_injective (hm.symm.trans hn)))
  have hiUnion : {w | τ w ≠ ⊤} = ⋃ n : ℕ, F n := by
    ext w
    simp only [F, Set.mem_ofPred_eq, Set.mem_iUnion]
    have h1 : (1 : WithTop ℕ) ≤ τ w := Function.start_le_hittingAfter _ _ _
    induction h : τ w using WithTop.recTopCoe with
    | top =>
      exact ⟨fun hne => (hne rfl).elim, fun ⟨_, hn⟩ => False.elim (WithTop.coe_ne_top hn.symm)⟩
    | coe k =>
      rw [h, ← Nat.cast_one] at h1
      have hk : 1 ≤ k := WithTop.coe_le_coe.mp h1
      exact ⟨fun _ => ⟨k - 1, congrArg Nat.cast (Nat.sub_add_cancel hk).symm⟩,
        fun _ => WithTop.coe_ne_top⟩
  have hbind : κ ∘ₘ κ.cycleOccupation x = Measure.sum fun n : ℕ => κ ∘ₘ cycleStep κ x n := by
    rw [cycleOccupation_eq_sum_cycleStep]
    exact Measure.bind_sum _ _ κ.aemeasurable
  ext s hs
  rw [hbind, Measure.sum_apply _ hs]
  simp_rw [comp_cycleStep_eq, add_apply, smul_apply, smul_eq_mul]
  rw [tsum_add, ENNReal.tsum_mul_right, ← measure_iUnion hdisj hFm, ← hiUnion,
    ← Measure.sum_apply _ hs, sum_cycleStep_succ_eq_restrict_compl, add_comm]

/-- The cycle occupation measure is superharmonic (`κ ∘ₘ μ ≤ μ`) at every state, recurrent or
transient. -/
theorem comp_cycleOccupation_le [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    (x : α) :
    κ ∘ₘ κ.cycleOccupation x ≤ κ.cycleOccupation x := by
  rw [comp_cycleOccupation_eq]
  conv_rhs => rw [cycleOccupation_eq_dirac_add_restrict_compl κ x]
  refine add_le_add (Measure.le_iff.2 fun s _ => ?_) le_rfl
  simp only [smul_apply, smul_eq_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right prob_le_one zero_le

/-- **Invariance of the cycle occupation measure.** Whenever `x` is recurrent under `κ`,
`κ.cycleOccupation x` is `κ`-invariant. -/
theorem IsRecurrent.invariant_cycleOccupation [MeasurableSingletonClass α]
    {κ : Kernel α α} [IsMarkovKernel κ] {x : α} (hx : κ.IsRecurrent x) :
    κ.Invariant (κ.cycleOccupation x) := by
  rw [Invariant, comp_cycleOccupation_eq, isRecurrent_iff.mp hx, one_smul,
    ← cycleOccupation_eq_dirac_add_restrict_compl]

/-- If `x` is positive recurrent, `κ.cycleOccupation x` is a finite measure. -/
theorem IsPositiveRecurrent.isFiniteMeasure_cycleOccupation [MeasurableSingletonClass α]
    {κ : Kernel α α} [IsMarkovKernel κ] {x : α} (hx : κ.IsPositiveRecurrent x) :
    IsFiniteMeasure (κ.cycleOccupation x) :=
  ⟨by rw [cycleOccupation_univ]; exact hx.meanReturnTime_lt_top⟩

/-- If `x` is positive recurrent, `κ.cycleOccupation x` is `κ`-invariant. -/
theorem IsPositiveRecurrent.invariant_cycleOccupation [MeasurableSingletonClass α]
    {κ : Kernel α α} [IsMarkovKernel κ] {x : α} (hx : κ.IsPositiveRecurrent x) :
    κ.Invariant (κ.cycleOccupation x) :=
  hx.isRecurrent.invariant_cycleOccupation

/-- If `x` is positive recurrent, normalizing `κ.cycleOccupation x` by `(κ.meanReturnTime x)⁻¹`
yields a probability measure. -/
theorem IsPositiveRecurrent.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation
    [MeasurableSingletonClass α] {κ : Kernel α α} [IsMarkovKernel κ] {x : α}
    (hx : κ.IsPositiveRecurrent x) :
    IsProbabilityMeasure ((κ.meanReturnTime x)⁻¹ • κ.cycleOccupation x) :=
  ⟨by
    rw [smul_apply, cycleOccupation_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (κ.meanReturnTime_ne_zero x) hx.meanReturnTime_ne_top]⟩

/-- If `x` is positive recurrent, `(κ.meanReturnTime x)⁻¹ • κ.cycleOccupation x` is
`κ`-invariant. -/
theorem IsPositiveRecurrent.invariant_inv_meanReturnTime_smul_cycleOccupation
    [MeasurableSingletonClass α] {κ : Kernel α α} [IsMarkovKernel κ] {x : α}
    (hx : κ.IsPositiveRecurrent x) :
    κ.Invariant ((κ.meanReturnTime x)⁻¹ • κ.cycleOccupation x) :=
  hx.invariant_cycleOccupation.smul _

/-- If `x` is recurrent and reaches `y`, the cycle occupation measure at `x` gives positive mass
to `{y}`. -/
theorem IsRecurrent.cycleOccupation_singleton_pos_of_reaches [MeasurableSingletonClass α]
    {κ : Kernel α α} [IsMarkovKernel κ] {x y : α} (hx : κ.IsRecurrent x) (hxy : κ.Reaches x y) :
    0 < κ.cycleOccupation x {y} :=
  hx.invariant_cycleOccupation.apply_singleton_pos_of_reaches (by simp) hxy

/-- If `x` is recurrent and is reachable from `y`, the cycle occupation measure at `x` assigns
finite mass to `{y}`. -/
theorem IsRecurrent.cycleOccupation_singleton_lt_top_of_reaches [MeasurableSingletonClass α]
    {κ : Kernel α α} [IsMarkovKernel κ] {x y : α} (hx : κ.IsRecurrent x) (hyx : κ.Reaches y x) :
    κ.cycleOccupation x {y} < ∞ := by
  obtain ⟨n, hn⟩ := (reaches_def y x).mp hyx
  have hinv := hx.invariant_cycleOccupation.pow_comp n
  have hle := Measure.singleton_mul_apply_le_bind_apply (κ.cycleOccupation x) (κ ^ n).aemeasurable y
    (s := {x})
  rw [hinv, cycleOccupation_singleton_self] at hle
  refine lt_top_iff_ne_top.mpr fun htop => ?_
  rw [htop, ENNReal.top_mul hn.ne'] at hle
  exact not_top_lt (hle.trans_lt ENNReal.one_lt_top)

/-! ### Minimality of `cycleOccupation` and propagation of positive recurrence -/

/-- **Minimality of the cycle occupation measure.** Every subinvariant measure `μ` (`κ ∘ₘ μ ≤ μ`)
dominates `μ {x} • κ.cycleOccupation x`. -/
theorem smul_cycleOccupation_le_of_comp_le [MeasurableSingletonClass α] {κ : Kernel α α}
    [IsMarkovKernel κ] {μ : Measure α} (hμ : κ ∘ₘ μ ≤ μ) (x : α) :
    μ {x} • κ.cycleOccupation x ≤ μ := by
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, μ {x} • cycleStep κ x n ≤ μ := fun N => by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Measure.le_iff.2 fun _ _ => zero_le
    | succ N ih =>
      have hbind : ∑ n ∈ Finset.range N, μ {x} • (κ ∘ₘ cycleStep κ x n) ≤ μ := by
        simpa only [Measure.bind_finset_sum _ _ κ.aemeasurable, Measure.comp_smul] using
          (Measure.bind_mono_left κ.aemeasurable ih).trans hμ
      have hcompl : ∑ n ∈ Finset.range N, μ {x} • cycleStep κ x (n + 1) ≤ μ.restrict {x}ᶜ := by
        refine Measure.le_iff.2 fun s hs => ?_
        have hstep := hbind (s ∩ {x}ᶜ)
        simpa [sum_apply, smul_apply, ← restrict_compl_singleton_comp_cycleStep,
          Measure.restrict_apply hs] using hstep
      rw [Finset.sum_range_succ', add_comm, cycleStep_zero, ← Measure.restrict_singleton]
      conv_rhs => rw [← Measure.restrict_add_restrict_compl (measurableSet_singleton x) (μ := μ)]
      exact add_le_add le_rfl hcompl
  refine Measure.le_iff.2 fun s hs => ?_
  have hsum := cycleOccupation_eq_sum_cycleStep κ x
  rw [smul_apply, hsum, Measure.sum_apply _ hs, smul_eq_mul, ← ENNReal.tsum_mul_left,
    ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  have hN := (hpartial N) s
  simp only [sum_apply, smul_apply, smul_eq_mul] at hN
  exact hN

/-- Every `κ`-invariant measure `μ` dominates `μ {x} • κ.cycleOccupation x`. -/
theorem Invariant.smul_cycleOccupation_le [MeasurableSingletonClass α] {κ : Kernel α α}
    [IsMarkovKernel κ] {μ : Measure α} (hμ : κ.Invariant μ) (x : α) :
    μ {x} • κ.cycleOccupation x ≤ μ :=
  smul_cycleOccupation_le_of_comp_le hμ.def.le x

/-- For any `κ`-invariant measure `μ` and state `x`, `μ {x} * κ.meanReturnTime x ≤ μ Set.univ`. -/
theorem Invariant.apply_singleton_mul_meanReturnTime_le [MeasurableSingletonClass α]
    {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure α} (hμ : κ.Invariant μ) (x : α) :
    μ {x} * κ.meanReturnTime x ≤ μ Set.univ := by
  simpa [smul_apply, smul_eq_mul] using (hμ.smul_cycleOccupation_le x) Set.univ

/-- Any finite `κ`-invariant measure assigns mass zero to states that are not positive recurrent. -/
theorem Invariant.apply_singleton_eq_zero_of_not_isPositiveRecurrent [MeasurableSingletonClass α]
    {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure α} [IsFiniteMeasure μ] (hμ : κ.Invariant μ)
    {x : α} (hx : ¬ κ.IsPositiveRecurrent x) :
    μ {x} = 0 := by
  have htop : κ.meanReturnTime x = ∞ := top_unique (not_lt.mp hx)
  by_contra hne
  have hle := hμ.apply_singleton_mul_meanReturnTime_le x
  rw [htop, ENNReal.mul_top hne] at hle
  exact (measure_lt_top μ Set.univ).not_ge hle

/-- On a countable state space with measurable singletons, if no state is positive recurrent under
`κ`, then every finite `κ`-invariant measure vanishes. -/
theorem Invariant.eq_zero_of_forall_not_isPositiveRecurrent [Countable α]
    [MeasurableSingletonClass α] {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure α}
    [IsFiniteMeasure μ] (hμ : κ.Invariant μ) (h : ∀ x, ¬ κ.IsPositiveRecurrent x) :
    μ = 0 :=
  Measure.ext_of_singleton fun x => hμ.apply_singleton_eq_zero_of_not_isPositiveRecurrent (h x)

/-- On a countable state space with measurable singletons, a Markov kernel with no positive
recurrent states admits no invariant probability measure. -/
theorem not_invariant_of_forall_not_isPositiveRecurrent [Countable α] [MeasurableSingletonClass α]
    {κ : Kernel α α} [IsMarkovKernel κ] (h : ∀ x, ¬ κ.IsPositiveRecurrent x)
    (π : Measure α) [IsProbabilityMeasure π] :
    ¬ κ.Invariant π :=
  fun hπ => IsProbabilityMeasure.ne_zero π (hπ.eq_zero_of_forall_not_isPositiveRecurrent h)

/-- If a finite `κ`-invariant measure assigns positive mass to `{x}`, then `x` is positive
recurrent. -/
theorem Invariant.isPositiveRecurrent_of_apply_singleton_pos [MeasurableSingletonClass α]
    {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure α} [IsFiniteMeasure μ] (hμ : κ.Invariant μ)
    {x : α} (hx : 0 < μ {x}) :
    κ.IsPositiveRecurrent x :=
  by_contra fun hnot => hx.ne' (hμ.apply_singleton_eq_zero_of_not_isPositiveRecurrent hnot)

/-- **Positive recurrence is inherited by reachable states.** If `x` is positive recurrent and
reaches `y`, then `y` is positive recurrent. -/
theorem IsPositiveRecurrent.of_reaches [MeasurableSingletonClass α] {κ : Kernel α α}
    [IsMarkovKernel κ] {x y : α} (hx : κ.IsPositiveRecurrent x) (hxy : κ.Reaches x y) :
    κ.IsPositiveRecurrent y := by
  have := hx.isFiniteMeasure_cycleOccupation
  exact hx.invariant_cycleOccupation.isPositiveRecurrent_of_apply_singleton_pos
    (hx.isRecurrent.cycleOccupation_singleton_pos_of_reaches hxy)

/-- Communicating states are simultaneously positive recurrent or not. -/
theorem Communicates.isPositiveRecurrent_iff [MeasurableSingletonClass α] {κ : Kernel α α}
    [IsMarkovKernel κ] {x y : α} (hxy : κ.Communicates x y) :
    κ.IsPositiveRecurrent x ↔ κ.IsPositiveRecurrent y :=
  ⟨fun hx => hx.of_reaches ((communicates_def x y).mp hxy).1,
    fun hy => hy.of_reaches ((communicates_def x y).mp hxy).2⟩

/-! ### Uniqueness, Kac's formula, and equilibrium on irreducible chains -/

section Irreducible

variable [MeasurableSingletonClass α]

/-- **Uniqueness of invariant measures up to scaling.** On a counting-measure-irreducible chain
with measurable singletons, every invariant measure `μ` equals `μ {x} • κ.cycleOccupation x` for
any recurrent state `x`, even when `μ {x} = ∞`. -/
theorem Invariant.eq_smul_cycleOccupation {κ : Kernel α α} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {μ : Measure α} (hμ : κ.Invariant μ) {x : α}
    (hx : κ.IsRecurrent x) : μ = μ {x} • κ.cycleOccupation x := by
  have := countable_of_isIrreducible_count (κ := κ)
  rcases eq_or_ne (μ {x}) ∞ with hμx | hμx
  · refine Measure.ext_of_singleton fun y => ?_
    have hxy := isIrreducible_count_iff_forall_reaches.mp ‹_› x y
    rw [hμ.apply_singleton_eq_top_of_reaches hμx hxy, smul_apply, smul_eq_mul, hμx,
      ENNReal.top_mul (hx.cycleOccupation_singleton_pos_of_reaches hxy).ne']
  set ν := μ {x} • κ.cycleOccupation x
  have hle : ν ≤ μ := hμ.smul_cycleOccupation_le x
  have hν : κ.Invariant ν := hx.invariant_cycleOccupation.smul (μ {x})
  have hνx : ν {x} = μ {x} := by simp [ν]
  refine Measure.ext_of_singleton fun y => le_antisymm ?_ (hle {y})
  by_contra hnot
  classical
  have hlt : ν {y} < μ {y} := not_le.mp hnot
  obtain ⟨n, hn⟩ := (reaches_def y x).mp ((isIrreducible_count_iff_forall_reaches.mp ‹_›) y x)
  have hntop : (κ ^ n) y {x} ≠ ∞ := measure_ne_top _ _
  -- `Invariant κ μ` is by definition `μ.bind κ = μ`, and `∘ₘ` is notation for `bind`
  have hνn : (κ ^ n).Invariant ν := hν.pow_comp n
  have hμn : (κ ^ n).Invariant μ := hμ.pow_comp n
  have hν_eq : ν {x} =
      ν {y} * (κ ^ n) y {x} + ∑' z : α, if z = y then 0 else ν {z} * (κ ^ n) z {x} :=
    (invariant_iff_singleton.mp hνn x).symm.trans (tsum_eq_add_tsum_ite y)
  have hμ_eq : μ {x} =
      μ {y} * (κ ^ n) y {x} + ∑' z : α, if z = y then 0 else μ {z} * (κ ^ n) z {x} :=
    (invariant_iff_singleton.mp hμn x).symm.trans (tsum_eq_add_tsum_ite y)
  have hrest_ne_top : (∑' z : α, if z = y then 0 else ν {z} * (κ ^ n) z {x}) ≠ ∞ :=
    ne_top_of_le_ne_top (hνx ▸ hμx) (hν_eq ▸ le_add_self)
  have hrest_le : (∑' z : α, if z = y then 0 else ν {z} * (κ ^ n) z {x}) ≤
      ∑' z : α, if z = y then 0 else μ {z} * (κ ^ n) z {x} := by
    refine tsum_le_tsum fun z => ?_
    split_ifs with hz
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right (hle {z}) zero_le
  have hmul_lt : ν {y} * (κ ^ n) y {x} < μ {y} * (κ ^ n) y {x} := by
    simpa only [mul_comm] using ENNReal.mul_lt_mul_right hn.ne' hntop hlt
  have hstrict : ν {x} < μ {x} := by
    rw [hν_eq, hμ_eq]
    exact (ENNReal.add_lt_add_right hrest_ne_top hmul_lt).trans_le (add_le_add le_rfl hrest_le)
  exact hstrict.ne hνx

/-- If a counting-measure-irreducible chain admits a nonzero finite invariant measure, for instance
an invariant probability, then every state is positive recurrent. -/
theorem Invariant.isPositiveRecurrent {κ : Kernel α α} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    (hμ : κ.Invariant μ) (x : α) :
    κ.IsPositiveRecurrent x :=
  hμ.isPositiveRecurrent_of_apply_singleton_pos
    (hμ.apply_singleton_pos_of_ne_zero (NeZero.ne μ) x)

/-- **Kac's formula.** For any invariant probability measure `π` of a counting-measure-irreducible
Markov chain and any state `x`, `π {x} = (κ.meanReturnTime x)⁻¹`. No aperiodicity hypothesis is
needed. -/
theorem Invariant.apply_singleton_eq_inv_meanReturnTime {κ : Kernel α α} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (x : α) :
    π {x} = (κ.meanReturnTime x)⁻¹ := by
  have hx : κ.IsPositiveRecurrent x := hπ.isPositiveRecurrent x
  have hπ_eq := hπ.eq_smul_cycleOccupation hx.isRecurrent
  have huniv : π Set.univ = π {x} * κ.meanReturnTime x := by
    simpa [smul_apply, smul_eq_mul] using congrArg (fun ν : Measure α => ν Set.univ) hπ_eq
  rw [measure_univ] at huniv
  exact ENNReal.eq_inv_of_mul_eq_one_left huniv.symm

/-- Every invariant probability measure of a counting-measure-irreducible chain equals the
normalized cycle occupation measure `(κ.meanReturnTime x)⁻¹ • κ.cycleOccupation x` around any
state `x`. -/
theorem Invariant.eq_inv_meanReturnTime_smul_cycleOccupation {κ : Kernel α α} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (x : α) :
    π = (κ.meanReturnTime x)⁻¹ • κ.cycleOccupation x := by
  have hx : κ.IsPositiveRecurrent x := hπ.isPositiveRecurrent x
  rw [← hπ.apply_singleton_eq_inv_meanReturnTime x]
  exact hπ.eq_smul_cycleOccupation hx.isRecurrent

/-- On a counting-measure-irreducible chain with measurable singletons and invariant probability
`π`, every invariant measure is its total mass times `π`, even for infinite total mass. -/
theorem Invariant.eq_measure_univ_smul {κ : Kernel α α} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {μ : Measure α} (hμ : κ.Invariant μ) {π : Measure α}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) : μ = μ Set.univ • π := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
  have hx := hπ.isPositiveRecurrent x
  rw [hμ.eq_smul_cycleOccupation hx.isRecurrent,
    hπ.eq_inv_meanReturnTime_smul_cycleOccupation x, smul_apply, smul_eq_mul,
    cycleOccupation_univ, smul_smul,
    ENNReal.mul_inv_cancel_right (κ.meanReturnTime_ne_zero x) hx.meanReturnTime_ne_top]

/-- **Uniqueness of the invariant probability measure** on a counting-measure-irreducible chain. -/
theorem invariant_eq_of_isProbabilityMeasure {κ : Kernel α α} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π π' : Measure α} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π'] (hπ : κ.Invariant π) (hπ' : κ.Invariant π') :
    π = π' := by
  simpa only [measure_univ, one_smul] using hπ.eq_measure_univ_smul hπ'

/-- **Existence of an invariant probability measure via a single positive recurrent state.** -/
theorem exists_invariant_probability_iff_exists_isPositiveRecurrent (κ : Kernel α α)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    (∃ π : Measure α, IsProbabilityMeasure π ∧ κ.Invariant π) ↔
      ∃ x : α, κ.IsPositiveRecurrent x := by
  constructor
  · rintro ⟨π, hprob, hinv⟩
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
    exact ⟨x, hinv.isPositiveRecurrent x⟩
  · rintro ⟨x, hx⟩
    exact ⟨(κ.meanReturnTime x)⁻¹ • κ.cycleOccupation x,
      hx.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation,
      hx.invariant_inv_meanReturnTime_smul_cycleOccupation⟩

/-- **Existence of an invariant probability measure via positive recurrence of all states.** For a
nonempty counting-measure-irreducible chain, an invariant probability measure exists if and only if
every state is positive recurrent. -/
theorem exists_invariant_probability_iff_forall_isPositiveRecurrent (κ : Kernel α α)
    [IsMarkovKernel κ] [Nonempty α] [IsIrreducible Measure.count κ] :
    (∃ π : Measure α, IsProbabilityMeasure π ∧ κ.Invariant π) ↔
      ∀ x : α, κ.IsPositiveRecurrent x := by
  rw [exists_invariant_probability_iff_exists_isPositiveRecurrent]
  refine ⟨fun ⟨y, hy⟩ x =>
    hy.of_reaches ((isIrreducible_count_iff_forall_reaches.mp ‹_›) y x), ?_⟩
  intro h
  obtain ⟨x⟩ := ‹Nonempty α›
  exact ⟨x, h x⟩

/-- Positive recurrence of a counting-measure-irreducible chain does not depend on the state. -/
theorem isPositiveRecurrent_iff_isPositiveRecurrent {κ : Kernel α α} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] (x y : α) :
    κ.IsPositiveRecurrent x ↔ κ.IsPositiveRecurrent y :=
  Communicates.isPositiveRecurrent_iff (isIrreducible_count_iff_forall_communicates.mp ‹_› x y)

/-- **Existence and uniqueness of the invariant probability measure** from a positive recurrent
state of a counting-measure-irreducible chain. -/
theorem IsPositiveRecurrent.existsUnique_invariant_probability {κ : Kernel α α} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {x : α} (hx : κ.IsPositiveRecurrent x) :
    ∃! π : Measure α, IsProbabilityMeasure π ∧ κ.Invariant π := by
  refine ⟨(κ.meanReturnTime x)⁻¹ • κ.cycleOccupation x,
    ⟨hx.isProbabilityMeasure_inv_meanReturnTime_smul_cycleOccupation,
      hx.invariant_inv_meanReturnTime_smul_cycleOccupation⟩, ?_⟩
  rintro π ⟨hprob, hinv⟩
  exact hinv.eq_inv_meanReturnTime_smul_cycleOccupation x

end Irreducible

/-! ### Finite irreducible chains -/

section Finite

/-- Every state of a finite irreducible Markov chain is positive recurrent. -/
theorem isPositiveRecurrent_of_finite [Finite α] [MeasurableSingletonClass α] (κ : Kernel α α)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] (x : α) :
    κ.IsPositiveRecurrent x := by
  cases nonempty_fintype α
  have hx : κ.IsRecurrent x := κ.isRecurrent_of_finite x
  rw [isPositiveRecurrent_iff, ← cycleOccupation_univ]
  have huniv : κ.cycleOccupation x Set.univ = ∑ z : α, κ.cycleOccupation x {z} := by
    simp [sum_measure_singleton]
  rw [huniv]
  exact ENNReal.sum_lt_top.mpr fun z _ =>
    hx.cycleOccupation_singleton_lt_top_of_reaches
      ((isIrreducible_count_iff_forall_reaches.mp ‹_›) z x)

/-- **Every finite nonempty irreducible Markov chain admits a unique invariant probability
measure.** -/
theorem existsUnique_invariant_probability [Finite α] [Nonempty α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    ∃! π : Measure α, IsProbabilityMeasure π ∧ κ.Invariant π := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact (κ.isPositiveRecurrent_of_finite x).existsUnique_invariant_probability

end Finite

/-! ### Deterministic and constant-kernel evaluations -/

section Deterministic

variable [MeasurableSingletonClass α]

/-- Under `deterministic f hf`, `x` is positive recurrent if and only if `x` is a periodic point of
`f`. -/
@[simp]
theorem isPositiveRecurrent_deterministic {f : α → α} (hf : Measurable f) (x : α) :
    (deterministic f hf).IsPositiveRecurrent x ↔ x ∈ Function.periodicPts f := by
  classical
  rw [isPositiveRecurrent_iff, meanReturnTime_deterministic]
  split_ifs with hx <;> simp [hx]

open scoped Classical in
/-- Under `deterministic f hf`, the cycle occupation measure at `x` sums the point masses
`Measure.dirac (f^[k] x)` for `k < Function.minimalPeriod f x` along the periodic orbit when `x` is
periodic under `f`, and sums `Measure.dirac (f^[k] x)` over all times `k : ℕ` (counting
multiplicity along the forward trajectory `k ↦ f^[k] x`) otherwise. -/
@[simp]
theorem cycleOccupation_deterministic {f : α → α} (hf : Measurable f) (x : α) :
    (deterministic f hf).cycleOccupation x =
      if x ∈ Function.periodicPts f then
        ∑ k ∈ Finset.range (Function.minimalPeriod f x), Measure.dirac (f^[k] x)
      else
        Measure.sum fun k : ℕ => Measure.dirac (f^[k] x) := by
  classical
  -- Along the orbit the return time is the constant `minimalPeriod f x` or `⊤`.
  have hτ : (fun ω : ℕ → α ↦ Function.hittingAfter ω {x} 1) =ᵐ[Measure.dirac fun n => f^[n] x]
      fun _ => if x ∈ Function.periodicPts f then (Function.minimalPeriod f x : WithTop ℕ) else ⊤ :=
    (ae_eq_dirac _).trans (by rw [hittingAfter_one_iterate]; exact Filter.EventuallyEq.rfl)
  rw [cycleOccupation_eq_occupationMeasure, markovChainLaw_dirac_deterministic,
    Measure.occupationMeasure_congr_ae (fun _ => .rfl) hτ]
  by_cases hx : x ∈ Function.periodicPts f
  · simp only [hx, ↓reduceIte]
    refine (Measure.occupationMeasure_const_natCast _ _ _).trans ?_
    simp [Measure.map_dirac]
  · simp only [hx, ↓reduceIte]
    refine (Measure.occupationMeasure_top _ _).trans ?_
    simp [Measure.map_dirac]

/-- Under `const α (Measure.dirac a)`, `x` is positive recurrent if and only if `x = a`. -/
@[simp]
theorem isPositiveRecurrent_const_dirac (a x : α) :
    (const α (Measure.dirac a)).IsPositiveRecurrent x ↔ x = a := by
  classical
  rw [isPositiveRecurrent_iff, meanReturnTime_const_dirac]
  split_ifs with hxa <;> simp [hxa]

/-- Under `const α (Measure.dirac a)`, `x` is recurrent if and only if `x = a`. -/
@[simp]
theorem isRecurrent_const_dirac (a x : α) :
    (const α (Measure.dirac a)).IsRecurrent x ↔ x = a := by
  rw [isRecurrent_congr (const_dirac_eq_deterministic a), isRecurrent_deterministic,
    ← isPositiveRecurrent_deterministic measurable_const x,
    ← isPositiveRecurrent_congr (const_dirac_eq_deterministic a), isPositiveRecurrent_const_dirac]

/-- Under `const α (Measure.dirac a)`, `x` is transient if and only if `x ≠ a`. -/
@[simp]
theorem isTransient_const_dirac (a x : α) :
    (const α (Measure.dirac a)).IsTransient x ↔ x ≠ a := by
  rw [isTransient_iff, isRecurrent_const_dirac]

end Deterministic

end ProbabilityTheory.Kernel
