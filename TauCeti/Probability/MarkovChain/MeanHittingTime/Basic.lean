/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Lazy
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.Process.HittingTime.Basic
public import TauCeti.Probability.Process.PathLaw.Filtration
public import TauCeti.Probability.Process.PathLaw.Shift
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Mean hitting times of a Markov chain

For a set `A` of states, let `τ_A ω = Function.hittingAfter ω A 0` be the first entrance
time of `A` by a path `ω : ℕ → S`, counting time zero, with value `⊤` when the path never enters
`A`. The *mean hitting time* `κ.meanHittingTime ν A`, written `E_ν τ_A`, is the lower integral of
`τ_A`, read in `ℝ≥0∞` through `ENat.toENNReal`, against the path law `markovChainLaw ν κ` of the
chain with initial law `ν` and Markov kernel `κ`. Means are taken in `[0, ∞]`: a hitting time that
is infinite with positive probability has infinite mean
(`ProbabilityTheory.Kernel.meanHittingTime_eq_top_of_measure_ne_zero`).

The main result is the classical characterization of mean hitting times by first-step analysis:
the function `x ↦ E_x τ_A` of the starting state is the least function `h : S → ℝ≥0∞` with

* `h a = 0` for `a ∈ A`, and
* `h x = 1 + ∫⁻ y, h y ∂κ x` for `x ∉ A`.

Only the measurability of `A` is needed: no irreducibility, and no finiteness or countability of
the state space. That the mean solves these equations is the Markov property at time `1`: for a
path started outside `A`, the hitting time is one more than that of the path shifted by one step,
including the value `⊤`. Minimality
holds even among supersolutions (`ProbabilityTheory.Kernel.meanHittingTime_dirac_le`): an
induction on `m` bounds the means of the truncated times `min τ_A m` by every supersolution, and
monotone convergence lets `m → ∞`. On a countable state space the integral against `κ x` is the
series `∑' y, κ x {y} * h y`, the familiar form of the equations
(`ProbabilityTheory.Kernel.isLeast_meanHittingTime_of_countable`).

## Main definitions

* `ProbabilityTheory.Kernel.meanHittingTime κ ν A`: the mean `E_ν τ_A` of the first entrance time
  of `A`, in `ℝ≥0∞`.

## Main results

* `ProbabilityTheory.Kernel.meanHittingTime_eq_lintegral`: the mean from an initial law is the
  average of the means from fixed states, `E_ν τ_A = ∫⁻ x, E_x τ_A ∂ν`;
  `ProbabilityTheory.Kernel.meanHittingTime_eq_tsum` and
  `ProbabilityTheory.Kernel.meanHittingTime_eq_sum` are its forms on countable and finite state
  spaces;
  `ProbabilityTheory.Kernel.meanHittingTime_uniformOn_univ`: from the uniform law on a finite state
  space it is `(#S)⁻¹ * ∑ x, E_x τ_A`.
* `ProbabilityTheory.Kernel.meanHittingTime_preimage_of_map_apply`: along a map `f` of Markov
  chains, the mean hitting times of `f ⁻¹' B` are those of `B`.
* `ProbabilityTheory.Kernel.meanHittingTime_dirac_of_mem`: `E_x τ_A = 0` for `x ∈ A`;
  `ProbabilityTheory.Kernel.meanHittingTime_empty`: `E_ν τ_∅ = ⊤` for `ν ≠ 0`.
* `TauCeti.Probability.lintegral_markovChainLaw_dirac_hittingAfter_one` and
  `TauCeti.Probability.lintegral_markovChainLaw_dirac_hittingAfter_of_notMem`: first-step analysis
  for any function of the first entrance time after time one, and of the first entrance time from
  a state outside `A`; `TauCeti.Probability.markovChainLaw_dirac_hittingAfter_le_add_one_of_notMem`
  is the form for the probability of entering `A` by a given time.
* `TauCeti.Probability.markovChainLaw_dirac_hittingAfter_ne_top_le`: a function that is at least `1`
  on `A` and superharmonic off `A` dominates the probability of ever entering `A`.
* `ProbabilityTheory.Kernel.add_one_mul_markovChainLaw_lt_hittingAfter_le_meanHittingTime`:
  Markov's inequality, `(m + 1) * ℙ_ν(m < τ_A) ≤ E_ν τ_A`.
* `ProbabilityTheory.Kernel.meanHittingTime_dirac_of_notMem`: first-step analysis,
  `E_x τ_A = 1 + ∫⁻ y, E_y τ_A ∂κ x` for `x ∉ A`;
  `ProbabilityTheory.Kernel.one_le_meanHittingTime_dirac_of_notMem`: hence `1 ≤ E_x τ_A` there;
  `ProbabilityTheory.Kernel.meanHittingTime_dirac_eq_top_of_apply_eq_dirac`: `E_x τ_A = ⊤` at an
  absorbing state `x ∉ A`;
  `ProbabilityTheory.Kernel.meanReturnTime_eq_one_add_lintegral_meanHittingTime`: the mean return
  time is `E_x τ_x⁺ = 1 + ∫⁻ y, E_y τ_x ∂κ x`.
* `ProbabilityTheory.Kernel.meanHittingTime_eq_top_of_forall_pow_comp_eq_zero`: `E_ν τ_A = ⊤` if the
  chain is outside `A` at every fixed time almost surely, in particular
  (`ProbabilityTheory.Kernel.meanHittingTime_dirac_eq_top_of_not_reaches`) `E_x τ_y = ⊤` if `x`
  does not reach `y`.
* `ProbabilityTheory.Kernel.meanHittingTime_lazyKernel`: the mean hitting times of the lazy chain
  are twice those of the chain.
* `ProbabilityTheory.Kernel.meanHittingTime_dirac_le`: every supersolution of the first-step
  equations dominates the mean hitting times.
* `ProbabilityTheory.Kernel.isLeast_meanHittingTime`: the mean hitting times are the least solution
  of the first-step equations; `ProbabilityTheory.Kernel.isLeast_meanHittingTime_of_countable` is
  the series form on a countable state space.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.3, Theorems 1.3.2
  and 1.3.5.
* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, §10.2.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Probability

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {A : Set S}

/-- **Hitting after time one, for functionals of the hitting time.** The first entrance time of
`A` after time one is one more than the first entrance time of `A` by the path seen from time one,
including the value `⊤`. So for the chain started at `x`, the mean of any function `F` of the first
entrance time of `A` after time one is the mean of `F (τ_A + 1)` for the chain started at the first
step, averaged over the first step. -/
theorem lintegral_markovChainLaw_dirac_hittingAfter_one (hA : MeasurableSet A) (x : S)
    (F : WithTop ℕ → ℝ≥0∞) :
    ∫⁻ ω, F (Function.hittingAfter ω A 1) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, ∫⁻ ω, F (Function.hittingAfter ω A 0 + 1)
        ∂markovChainLaw (Measure.dirac y) κ ∂κ x := by
  have hF : Measurable fun ω : ℕ → S => F (Function.hittingAfter ω A 0 + 1) :=
    (measurable_of_countable fun t : WithTop ℕ => F (t + 1)).comp
      (measurable_hittingAfter_coord hA 0)
  simp_rw [hittingAfter_coord_succ A 0]
  rw [← Function.iterate_one (shift S), lintegral_markovChainLaw_dirac_comp_shift_iterate κ 1 hF,
    pow_one]

/-- **First-step analysis for functionals of a hitting time.** Started at a state `x ∉ A`, the
chain enters `A` at the same time as it does after time one. So the mean of any function `F` of
the first entrance time of `A` from `x` is the mean of `F (τ_A + 1)` for the chain started at the
first step, averaged over the first step. -/
theorem lintegral_markovChainLaw_dirac_hittingAfter_of_notMem (hA : MeasurableSet A) {x : S}
    (hxA : x ∉ A) (F : WithTop ℕ → ℝ≥0∞) :
    ∫⁻ ω, F (Function.hittingAfter ω A 0) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, ∫⁻ ω, F (Function.hittingAfter ω A 0 + 1)
        ∂markovChainLaw (Measure.dirac y) κ ∂κ x := by
  rw [← lintegral_markovChainLaw_dirac_hittingAfter_one hA x F]
  refine lintegral_congr_ae ?_
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω
  rw [hittingAfter_succ_of_notMem (u := fun n (ω : ℕ → S) ↦ ω n) ((not_congr hω).2 hxA)]

/-- **First-step analysis of the law of a hitting time.** For a state `x ∉ A`, the probability that
the chain started at `x` enters `A` by time `m + 1` is the probability of entering `A` by time `m`,
averaged over the first step. -/
theorem markovChainLaw_dirac_hittingAfter_le_add_one_of_notMem (hA : MeasurableSet A) {x : S}
    (hxA : x ∉ A) (m : ℕ) :
    markovChainLaw (Measure.dirac x) κ {ω | Function.hittingAfter ω A 0 ≤ m + 1} =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ {ω | Function.hittingAfter ω A 0 ≤ m} ∂κ x := by
  have h := lintegral_markovChainLaw_dirac_hittingAfter_of_notMem (κ := κ) hA hxA
    ((Set.Iic (m + 1 : WithTop ℕ)).indicator fun _ ↦ 1)
  have hF (t : WithTop ℕ) : (Set.Iic (m + 1 : WithTop ℕ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (t + 1) =
      (Set.Iic (m : WithTop ℕ)).indicator (fun _ ↦ 1) t := by
    simp only [Set.indicator_apply, Set.mem_Iic, WithTop.add_le_add_iff_right WithTop.one_ne_top]
  simpa only [hF, lintegral_indicator_const_comp (measurable_hittingAfter_coord hA 0)
    measurableSet_Iic, one_mul, Set.preimage, Set.mem_Iic] using h

/-- **Hitting probabilities are dominated by supersolutions.** Let `h : S → ℝ≥0∞` be at least `1`
on `A` and satisfy `∫⁻ y, h y ∂κ x ≤ h x` at every state `x ∉ A`. Then the chain started at `x`
ever enters `A` with probability at most `h x`. -/
theorem markovChainLaw_dirac_hittingAfter_ne_top_le (hA : MeasurableSet A) {h : S → ℝ≥0∞}
    (h1 : ∀ a ∈ A, 1 ≤ h a) (hh : ∀ x ∉ A, ∫⁻ y, h y ∂κ x ≤ h x) (x : S) :
    markovChainLaw (Measure.dirac x) κ {ω | Function.hittingAfter ω A 0 ≠ ⊤} ≤ h x := by
  have hmem {x : S} (hx : x ∈ A) (E : Set (ℕ → S)) :
      markovChainLaw (Measure.dirac x) κ E ≤ h x := prob_le_one.trans (h1 x hx)
  have hle (m : ℕ) (x : S) :
      markovChainLaw (Measure.dirac x) κ {ω | Function.hittingAfter ω A 0 ≤ m} ≤ h x := by
    induction m generalizing x with
    | zero =>
      by_cases hx : x ∈ A
      · exact hmem hx _
      · refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans_le zero_le
        filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω hle
        obtain ⟨j, hj, hjA⟩ := Function.hittingAfter_le_iff.1 hle
        obtain rfl : j = 0 := by simpa using hj
        exact hx (hω.1 hjA)
    | succ m ih =>
      by_cases hx : x ∈ A
      · exact hmem hx _
      · rw [Nat.cast_succ, markovChainLaw_dirac_hittingAfter_le_add_one_of_notMem hA hx]
        exact (lintegral_mono fun y => ih y).trans (hh x hx)
  have hUnion : {ω : ℕ → S | Function.hittingAfter ω A 0 ≠ ⊤} =
      ⋃ m : ℕ, {ω | Function.hittingAfter ω A 0 ≤ m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hω => ?_, fun ⟨m, hm⟩ => ne_top_of_le_ne_top (WithTop.natCast_ne_top m) hm⟩
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hω
    exact ⟨m, hm.ge⟩
  have hmono : Monotone fun m : ℕ => {ω : ℕ → S | Function.hittingAfter ω A 0 ≤ m} :=
    fun m k hmk => Set.ofPred_subset_ofPred.2 fun ω hω => hω.trans (Nat.cast_le.2 hmk)
  rw [hUnion, hmono.measure_iUnion]
  exact iSup_le fun m => hle m x

end TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- **The mean hitting time** `E_ν τ_A` of a set `A` of states, for the Markov chain with initial
law `ν` and transition kernel `κ`: the lower integral, against the path law
`markovChainLaw ν κ`, of the first entrance time `(fun ω ↦ Function.hittingAfter ω A 0)` of `A`,
counting time zero and read in `ℝ≥0∞`. It is `⊤` when `A` is missed with positive probability. -/
noncomputable def meanHittingTime (ν : Measure S) (A : Set S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 0) ∂markovChainLaw ν κ

/-- The mean hitting time is the lower integral of the first entrance time. -/
theorem meanHittingTime_def (ν : Measure S) (A : Set S) :
    κ.meanHittingTime ν A =
      ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 0)
        ∂markovChainLaw ν κ :=
  (rfl)

variable {κ} {A : Set S}

/-- The first entrance time of a measurable set, read in `ℝ≥0∞`, is measurable on path space. -/
private theorem measurable_toENNReal_hittingAfter (hA : MeasurableSet A) :
    Measurable fun ω : ℕ → S => ENat.toENNReal (Function.hittingAfter ω A 0) :=
  (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp
    (measurable_hittingAfter_coord hA 0)

/-- The mean hitting time of a measurable set from a fixed state, `y ↦ E_y τ_A`, is measurable. -/
theorem measurable_meanHittingTime_dirac (hA : MeasurableSet A) :
    Measurable fun y => κ.meanHittingTime (Measure.dirac y) A := by
  simpa only [meanHittingTime_def, markovChainKernel_apply] using
    (measurable_toENNReal_hittingAfter hA).lintegral_kernel (κ := κ.markovChainKernel)

/-- **Mixture over the initial law.** The mean hitting time from an initial law `ν` is the average
over `ν` of the mean hitting times from fixed states. -/
theorem meanHittingTime_eq_lintegral (hA : MeasurableSet A) (ν : Measure S) :
    κ.meanHittingTime ν A = ∫⁻ x, κ.meanHittingTime (Measure.dirac x) A ∂ν := by
  simp_rw [meanHittingTime_def]
  rw [Measure.markovChainLaw_eq_comp, Measure.lintegral_bind κ.markovChainKernel.aemeasurable
    (measurable_toENNReal_hittingAfter hA).aemeasurable]
  simp only [markovChainKernel_apply]

/-- On a countable state space, the mean hitting time from an initial law `ν` is
`∑' x, ν {x} * E_x τ_A`. -/
theorem meanHittingTime_eq_tsum [Countable S] [MeasurableSingletonClass S] (ν : Measure S)
    (A : Set S) :
    κ.meanHittingTime ν A = ∑' x, ν {x} * κ.meanHittingTime (Measure.dirac x) A := by
  rw [meanHittingTime_eq_lintegral (Set.to_countable A).measurableSet, lintegral_countable']
  simp_rw [mul_comm]

/-- On a finite state space, the mean hitting time from an initial law `ν` is
`∑ x, ν {x} * E_x τ_A`. -/
theorem meanHittingTime_eq_sum [Fintype S] [MeasurableSingletonClass S] (ν : Measure S)
    (A : Set S) :
    κ.meanHittingTime ν A = ∑ x, ν {x} * κ.meanHittingTime (Measure.dirac x) A := by
  rw [meanHittingTime_eq_tsum, tsum_fintype]

/-- **Hitting from the uniform law.** On a finite state space with measurable singletons, the mean
hitting time of `A` from the uniform law on all states is the average `(#S)⁻¹ * ∑ x, E_x τ_A` of the
mean hitting times from the states. -/
theorem meanHittingTime_uniformOn_univ [Fintype S] [MeasurableSingletonClass S] (A : Set S) :
    κ.meanHittingTime (uniformOn Set.univ) A =
      (Fintype.card S : ℝ≥0∞)⁻¹ * ∑ x, κ.meanHittingTime (Measure.dirac x) A := by
  rw [meanHittingTime_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [uniformOn_univ, Measure.count_singleton, one_div]

/-- **Mean hitting times along a map of Markov chains.** If `f` carries every transition law `κ x`
to `κ' (f x)`, the chain of `κ` enters `f ⁻¹' B` when its image, a chain of `κ'`, enters `B`. So the
mean hitting time of `f ⁻¹' B` for `κ` from `ν` is that of `B` for `κ'` from `ν.map f`. -/
theorem meanHittingTime_preimage_of_map_apply {T : Type*} [MeasurableSpace T] {κ' : Kernel T T}
    [IsMarkovKernel κ'] {f : S → T} (hf : Measurable f) (h : ∀ x, (κ x).map f = κ' (f x))
    {B : Set T} (hB : MeasurableSet B) (ν : Measure S) :
    κ.meanHittingTime ν (f ⁻¹' B) = κ'.meanHittingTime (ν.map f) B := by
  rw [meanHittingTime_def, meanHittingTime_def, ← ν.markovChainLaw_map_comp κ κ' hf h,
    MeasureTheory.lintegral_map (measurable_toENNReal_hittingAfter hB) (by fun_prop)]
  exact lintegral_congr fun ω => congrArg _ (congrFun (hittingAfter_comp (fun n ω => ω n) f B 0) ω)

/-- A hitting time that is infinite with positive probability has infinite mean. -/
theorem meanHittingTime_eq_top_of_measure_ne_zero {ν : Measure S} (hA : MeasurableSet A)
    (h : markovChainLaw ν κ {ω | Function.hittingAfter ω A 0 = ⊤} ≠ 0) :
    κ.meanHittingTime ν A = ⊤ := by
  rw [meanHittingTime_def]
  have hset : {ω | ENat.toENNReal (Function.hittingAfter ω A 0) = ∞} =
      {ω | Function.hittingAfter ω A 0 = ⊤} :=
    Set.ext fun _ => ENat.toENNReal_eq_top
  exact lintegral_eq_top_of_measure_eq_top_ne_zero
    (measurable_toENNReal_hittingAfter hA).aemeasurable (hset ▸ h)

/-- **Markov's inequality for a hitting time.** For every initial measure and every `m ∈ ℕ`, the
mean hitting time of `A` is at least `m + 1` times the mass of the paths that have not entered `A`
by time `m`. -/
theorem add_one_mul_markovChainLaw_lt_hittingAfter_le_meanHittingTime (hA : MeasurableSet A)
    (ν : Measure S) (m : ℕ) :
    (m + 1) * markovChainLaw ν κ {ω | m < Function.hittingAfter ω A 0} ≤
      κ.meanHittingTime ν A := by
  rw [meanHittingTime_def]
  refine le_trans ?_ (mul_meas_ge_le_lintegral (measurable_toENNReal_hittingAfter hA) (m + 1))
  gcongr with ω
  intro h
  exact_mod_cast ENat.toENNReal_mono (Order.add_one_le_of_lt h)

/-- If the chain with initial law `ν ≠ 0` is outside `A` at every fixed time almost surely, then
`E_ν τ_A = ⊤`. The set `A` need not be measurable. -/
theorem meanHittingTime_eq_top_of_forall_pow_comp_eq_zero {ν : Measure S} (hν : ν ≠ 0)
    (h : ∀ n : ℕ, ((κ ^ n) ∘ₘ ν) A = 0) : κ.meanHittingTime ν A = ⊤ := by
  have hn (n : ℕ) : ∀ᵐ ω ∂markovChainLaw ν κ, ω n ∉ A := by
    have hmap : ∀ᵐ x ∂(markovChainLaw ν κ).map (fun ω => ω n), x ∉ A := by
      rw [← measure_eq_zero_iff_ae_notMem, Measure.markovChainLaw_map_eval, h n]
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable hmap
  have hae : ∀ᵐ ω ∂markovChainLaw ν κ, ENat.toENNReal (Function.hittingAfter ω A 0) = ⊤ := by
    filter_upwards [ae_all_iff.2 hn] with ω hω
    rw [Function.hittingAfter_eq_top_iff.2 fun j _ => hω j]
    exact ENat.toENNReal_top
  have h0 : markovChainLaw ν κ ≠ 0 := fun h0 =>
    hν (by rw [← markovChainLaw_map_eval_zero ν κ, h0, Measure.map_zero])
  rw [meanHittingTime_def, lintegral_congr_ae hae, MeasureTheory.lintegral_const,
    ENNReal.top_mul (Measure.measure_univ_ne_zero.2 h0)]

/-- A state that is not reachable from `x` has infinite mean hitting time from `x`. -/
theorem meanHittingTime_dirac_eq_top_of_not_reaches {x y : S} (h : ¬κ.Reaches x y) :
    κ.meanHittingTime (Measure.dirac x) {y} = ⊤ := by
  refine meanHittingTime_eq_top_of_forall_pow_comp_eq_zero Measure.dirac_ne_zero fun n => ?_
  rw [Measure.dirac_bind (κ ^ n).measurable]
  simpa [reaches_def] using not_exists.1 ((reaches_def x y).not.1 h) n

/-- The empty set is never entered: from every nonzero initial measure its mean hitting time is
`⊤`. -/
@[simp]
theorem meanHittingTime_empty {ν : Measure S} (hν : ν ≠ 0) :
    κ.meanHittingTime ν ∅ = ⊤ :=
  meanHittingTime_eq_top_of_forall_pow_comp_eq_zero hν fun _ => measure_empty

/-- Started in `A`, the chain enters `A` at time zero, so the mean hitting time of `A` is `0`. -/
@[simp]
theorem meanHittingTime_dirac_of_mem (hA : MeasurableSet A) {x : S} (hx : x ∈ A) :
    κ.meanHittingTime (Measure.dirac x) A = 0 := by
  rw [meanHittingTime_def]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω
  have h0 : Function.hittingAfter ω A 0 = 0 :=
    nonpos_iff_eq_zero.1 (Function.hittingAfter_le_of_mem le_rfl (hω.2 hx))
  rw [h0]
  exact ENat.toENNReal_zero

/-- Reading `t + 1` in `ℝ≥0∞` adds one. This is `ENat.toENNReal_add` for the values in
`WithTop ℕ` of `hittingAfter`, whose addition is not syntactically that of `ℕ∞`. -/
private theorem toENNReal_add_one (t : WithTop ℕ) :
    ENat.toENNReal (t + 1 : WithTop ℕ) = ENat.toENNReal t + 1 :=
  (ENat.toENNReal_add t 1).trans (by rw [ENat.toENNReal_one])

/-- The mean of `τ_A + 1` from the first step, averaged over the first step, is one more than the
average of the mean hitting times from the first step. -/
private theorem lintegral_lintegral_toENNReal_hittingAfter_add_one (x : S) :
    ∫⁻ y, ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 0 + 1 : WithTop ℕ)
        ∂markovChainLaw (Measure.dirac y) κ ∂κ x =
      1 + ∫⁻ y, κ.meanHittingTime (Measure.dirac y) A ∂κ x := by
  simp only [meanHittingTime_def, toENNReal_add_one, lintegral_add_right, measurable_const,
    lintegral_one, measure_univ]
  rw [add_comm]

/-- **First-step analysis of mean hitting times.** Started outside `A`, the chain needs one step
and then, from the state it moves to, the mean hitting time from there:
`E_x τ_A = 1 + ∫⁻ y, E_y τ_A ∂κ x`. -/
theorem meanHittingTime_dirac_of_notMem (hA : MeasurableSet A) {x : S} (hx : x ∉ A) :
    κ.meanHittingTime (Measure.dirac x) A =
      1 + ∫⁻ y, κ.meanHittingTime (Measure.dirac y) A ∂κ x := by
  have h := lintegral_markovChainLaw_dirac_hittingAfter_of_notMem (κ := κ) hA hx
    fun t => ENat.toENNReal t
  beta_reduce at h
  rw [meanHittingTime_def, h, lintegral_lintegral_toENNReal_hittingAfter_add_one]

/-- Started outside `A`, the chain needs at least one step to reach `A`: `1 ≤ E_x τ_A`. -/
theorem one_le_meanHittingTime_dirac_of_notMem (hA : MeasurableSet A) {x : S} (hx : x ∉ A) :
    1 ≤ κ.meanHittingTime (Measure.dirac x) A := by
  rw [meanHittingTime_dirac_of_notMem hA hx]
  exact le_self_add

/-- At a state `x ∉ A` that the kernel `κ` never leaves, the first-step equation reads
`E_x τ_A = 1 + E_x τ_A`, so `E_x τ_A = ⊤`. -/
theorem meanHittingTime_dirac_eq_top_of_apply_eq_dirac (hA : MeasurableSet A) {x : S}
    (hxA : x ∉ A) (hκx : κ x = Measure.dirac x) :
    κ.meanHittingTime (Measure.dirac x) A = ⊤ := by
  have h := meanHittingTime_dirac_of_notMem (κ := κ) hA hxA
  rw [hκx, lintegral_dirac' _ (measurable_meanHittingTime_dirac hA)] at h
  by_contra hne
  exact one_ne_zero ((ENNReal.add_left_inj hne).1 (h.symm.trans (zero_add _).symm))

/-- **First-step analysis of the mean return time.** The mean return time to a state `x` is one
step plus the mean hitting time of `x` from the state the chain moves to:
`E_x τ_x⁺ = 1 + ∫⁻ y, E_y τ_x ∂κ x`. -/
theorem meanReturnTime_eq_one_add_lintegral_meanHittingTime [MeasurableSingletonClass S]
    (x : S) :
    κ.meanReturnTime x = 1 + ∫⁻ y, κ.meanHittingTime (Measure.dirac y) {x} ∂κ x := by
  have h := lintegral_markovChainLaw_dirac_hittingAfter_one (κ := κ)
    (MeasurableSet.singleton x) x fun t => ENat.toENNReal t
  beta_reduce at h
  rw [meanReturnTime_def, h, lintegral_lintegral_toENNReal_hittingAfter_add_one]

/-- The mean of the hitting time of `A` truncated at time `m`, from a state `x`. -/
private noncomputable def truncatedMean (κ : Kernel S S) [IsMarkovKernel κ] (A : Set S) (m : ℕ)
    (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, min (ENat.toENNReal (Function.hittingAfter ω A 0)) m
    ∂markovChainLaw (Measure.dirac x) κ

/-- First-step analysis of the truncated means. -/
private theorem truncatedMean_succ_of_notMem (hA : MeasurableSet A) {x : S} (hx : x ∉ A)
    (m : ℕ) :
    truncatedMean κ A (m + 1) x = 1 + ∫⁻ y, truncatedMean κ A m y ∂κ x := by
  have hmin (a : ℝ≥0∞) : min (a + 1) ((m + 1 : ℕ) : ℝ≥0∞) = min a m + 1 := by
    rw [Nat.cast_succ]
    exact ((monotone_id.add_const 1).map_min).symm
  have h := lintegral_markovChainLaw_dirac_hittingAfter_of_notMem (κ := κ) hA hx
    fun t => min (ENat.toENNReal t) ((m + 1 : ℕ) : ℝ≥0∞)
  beta_reduce at h
  unfold truncatedMean
  simp only [h, toENNReal_add_one, hmin, lintegral_add_right, measurable_const, lintegral_one,
    measure_univ]
  rw [add_comm]

/-- Every supersolution of the first-step equations dominates the truncated means. -/
private theorem truncatedMean_le (hA : MeasurableSet A) {h : S → ℝ≥0∞}
    (hh : ∀ x ∉ A, 1 + ∫⁻ y, h y ∂κ x ≤ h x) (m : ℕ) (x : S) :
    truncatedMean κ A m x ≤ h x := by
  induction m generalizing x with
  | zero => simp [truncatedMean]
  | succ m ih =>
    by_cases hx : x ∈ A
    · refine ((lintegral_mono fun ω => min_le_left _ _).trans_eq ?_).trans zero_le
      rw [← meanHittingTime_def, meanHittingTime_dirac_of_mem hA hx]
    · rw [truncatedMean_succ_of_notMem hA hx]
      exact (add_le_add le_rfl (lintegral_mono fun y => ih y)).trans (hh x hx)

/-- **Mean hitting times are dominated by every supersolution of the first-step equations.** If a
function `h : S → ℝ≥0∞` satisfies `1 + ∫⁻ y, h y ∂κ x ≤ h x` at every state `x ∉ A`, then
`E_x τ_A ≤ h x` for every state `x`. No condition is imposed on `h` in `A`, and none on the
chain. -/
theorem meanHittingTime_dirac_le (hA : MeasurableSet A) {h : S → ℝ≥0∞}
    (hh : ∀ x ∉ A, 1 + ∫⁻ y, h y ∂κ x ≤ h x) (x : S) :
    κ.meanHittingTime (Measure.dirac x) A ≤ h x := by
  have hlim (a : ℝ≥0∞) : ⨆ m : ℕ, min a (m : ℝ≥0∞) = a := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast]
    exact min_top_right a
  have hmeas (m : ℕ) : Measurable fun ω : ℕ → S =>
      min (ENat.toENNReal (Function.hittingAfter ω A 0)) (m : ℝ≥0∞) :=
    (measurable_of_countable fun t : WithTop ℕ => min (ENat.toENNReal t) (m : ℝ≥0∞)).comp
      (measurable_hittingAfter_coord hA 0)
  have hmono : Monotone fun (m : ℕ) (ω : ℕ → S) =>
      min (ENat.toENNReal (Function.hittingAfter ω A 0)) (m : ℝ≥0∞) :=
    fun m k hmk ω => min_le_min_left _ (Nat.cast_le.2 hmk)
  rw [meanHittingTime_def, lintegral_congr fun ω => (hlim _).symm, lintegral_iSup hmeas hmono]
  exact iSup_le fun m => truncatedMean_le hA hh m x

/-- **The mean hitting times are the least solution of the first-step equations.** For every
Markov kernel and every measurable set `A` of states, the function `x ↦ E_x τ_A` is the least
function `h : S → ℝ≥0∞` with `h a = 0` for `a ∈ A` and `h x = 1 + ∫⁻ y, h y ∂κ x` for `x ∉ A`. -/
theorem isLeast_meanHittingTime (hA : MeasurableSet A) :
    IsLeast {h : S → ℝ≥0∞ | (∀ a ∈ A, h a = 0) ∧ ∀ x ∉ A, h x = 1 + ∫⁻ y, h y ∂κ x}
      fun x => κ.meanHittingTime (Measure.dirac x) A :=
  ⟨⟨fun _ ha => meanHittingTime_dirac_of_mem hA ha,
      fun _ hx => meanHittingTime_dirac_of_notMem hA hx⟩,
    fun _ hh => meanHittingTime_dirac_le hA fun x hx => (hh.2 x hx).ge⟩

/-- **Hitting times of the lazy chain.** Holding with probability `1 / 2` before each step doubles
the mean hitting time of every measurable set, from every initial law. -/
@[simp]
theorem meanHittingTime_lazyKernel (ν : Measure S) (hA : MeasurableSet A) :
    (lazyKernel κ).meanHittingTime ν A = 2 * κ.meanHittingTime ν A := by
  have h2 (a : ℝ≥0∞) : 2⁻¹ * (2 * a) = a :=
    ENNReal.inv_mul_cancel_left two_ne_zero ENNReal.ofNat_ne_top
  have h2' (a : ℝ≥0∞) : 2 * (2⁻¹ * a) = a :=
    ENNReal.mul_inv_cancel_left two_ne_zero ENNReal.ofNat_ne_top
  have hE := measurable_meanHittingTime_dirac (κ := κ) hA
  have hL := measurable_meanHittingTime_dirac (κ := lazyKernel κ) hA
  have key (x : S) : (lazyKernel κ).meanHittingTime (Measure.dirac x) A =
      2 * κ.meanHittingTime (Measure.dirac x) A := by
    refine le_antisymm (meanHittingTime_dirac_le hA
      (h := fun x => 2 * κ.meanHittingTime (Measure.dirac x) A) (fun x hx => ?_) x) ?_
    · rw [lintegral_lazyKernel κ (hE.const_mul 2), lintegral_const_mul _ hE, ← mul_add, h2,
        add_left_comm, ← meanHittingTime_dirac_of_notMem hA hx, two_mul]
    · calc 2 * κ.meanHittingTime (Measure.dirac x) A
          ≤ 2 * (2⁻¹ * (lazyKernel κ).meanHittingTime (Measure.dirac x) A) := by
            gcongr
            refine meanHittingTime_dirac_le hA
              (h := fun x => 2⁻¹ * (lazyKernel κ).meanHittingTime (Measure.dirac x) A)
              (fun x hx => ?_) x
            -- The first-step equation `L = 1 + (L + I) / 2` gives `1 + I / 2 = L / 2`.
            have hstep := meanHittingTime_dirac_of_notMem (κ := lazyKernel κ) hA hx
            rw [lintegral_lazyKernel κ hL] at hstep
            rw [lintegral_const_mul _ hL]
            rcases eq_or_ne ((lazyKernel κ).meanHittingTime (Measure.dirac x) A) ⊤ with htop | htop
            · simp [htop, ENNReal.mul_top]
            · refine (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (by simp) htop :
                2⁻¹ * (lazyKernel κ).meanHittingTime (Measure.dirac x) A ≠ ⊤)).1 ?_
              rw [← two_mul (2⁻¹ * _), h2', add_left_comm, ← mul_add]
              exact hstep.ge
        _ = (lazyKernel κ).meanHittingTime (Measure.dirac x) A := h2' _
  rw [meanHittingTime_eq_lintegral hA, meanHittingTime_eq_lintegral hA, ← lintegral_const_mul _ hE]
  exact lintegral_congr key

/-- **The first-step equations on a countable state space.** The function `x ↦ E_x τ_A` is the
least function `h : S → ℝ≥0∞` with `h a = 0` for `a ∈ A` and
`h x = 1 + ∑' y, κ x {y} * h y` for `x ∉ A`. -/
theorem isLeast_meanHittingTime_of_countable [Countable S] [MeasurableSingletonClass S]
    (A : Set S) :
    IsLeast {h : S → ℝ≥0∞ | (∀ a ∈ A, h a = 0) ∧ ∀ x ∉ A, h x = 1 + ∑' y, κ x {y} * h y}
      fun x => κ.meanHittingTime (Measure.dirac x) A := by
  simpa only [lintegral_countable', mul_comm] using
    isLeast_meanHittingTime (κ := κ) (Set.to_countable A).measurableSet

end ProbabilityTheory.Kernel
