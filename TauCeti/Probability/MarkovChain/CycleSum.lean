/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Invariant
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.Process.Excursion.MarkovChain
import TauCeti.Probability.MarkovChain.Returns

/-!
# Sums over a return cycle and the cycle formula

Write `ℙ_x = markovChainLaw (dirac x) κ` for the path law of a Markov chain started at `x`, and
`T_x⁺(w) = Function.hittingAfter w {x} 1` for the first return time of a path `w` to `x` at a
positive time. The *cycle sum* of a function `h` on the state space along a path `w` is

```text
cycleSum x h w = ∑_{k < T_x⁺(w)} h (w k),
```

the sum of `h` over the states visited in the first return cycle, the starting state included and
the return excluded; where the path never returns it is the empty sum `0`.

The cycle occupation measure `λ_x = κ.cycleOccupation x` is the expected occupation measure of one
return cycle, so integrating against it is taking expectations of cycle sums. This file proves
this **cycle formula** at a recurrent state, both for the lower integral of a function with values
in `[0, ∞]` and for the Bochner integral of a `λ_x`-integrable function with values in a normed
space, whose cycle sum is `ℙ_x`-integrable (at any state):

```text
∫⁻ w, cycleSum x h w ∂ℙ_x = ∫⁻ y, h y ∂λ_x,      ∫ w, cycleSum x h w ∂ℙ_x = ∫ y, h y ∂λ_x.
```

On a counting-measure-irreducible chain with `x` recurrent, every invariant measure `μ` with
`μ {x} ≠ ∞` is `μ {x} • λ_x`, which turns the cycle formula into
`∫ h ∂μ = μ {x} · E_x[cycleSum x h]` for every invariant measure `μ`, finite or not (if
`μ {x} = ∞`, then every state has infinite mass and both sides degenerate). An invariant measure
under which some integrable function has a nonzero integral gives every state a mass in `(0, ∞)`.

These identities are the basic input of the regenerative approach to limit theorems for additive
functionals `∑_{k < n} h (X_k)`. On a countable state space, the sums of `h` over the successive
return cycles of the chain started at a recurrent state `x` are independent copies of
`cycleSum x h`, so by the strong law of large numbers their averages converge almost surely to
`∫ h ∂λ_x`.

## Main definitions

* `TauCeti.Probability.cycleSum`: the sum of a function over the first return cycle of a path.

## Main statements

* `TauCeti.Probability.hasSum_cycleSum`: on a path that returns, the cycle sum is the sum over all
  times `n` of `h (w n)` restricted to `{n < T_x⁺}`.
* `TauCeti.Probability.cycleSum_eq_add_sum_excursion_zero`: on a path started at `x` that returns,
  the cycle sum is `h x` plus the sum of `h` over the first excursion.
* `ProbabilityTheory.Kernel.integrable_cycleSum`,
  `ProbabilityTheory.Kernel.IsRecurrent.lintegral_cycleSum` and
  `ProbabilityTheory.Kernel.IsRecurrent.integral_cycleSum`: the cycle formula against the cycle
  occupation measure.
* `ProbabilityTheory.Kernel.Invariant.lintegral_eq_mul_lintegral_cycleSum`,
  `ProbabilityTheory.Kernel.Invariant.integrable_cycleSum` and
  `ProbabilityTheory.Kernel.Invariant.integral_eq_measureReal_smul_integral_cycleSum`: the cycle
  formula against an invariant measure of an irreducible chain.
* `ProbabilityTheory.Kernel.Invariant.apply_singleton_ne_zero_of_integral_ne_zero` and
  `ProbabilityTheory.Kernel.Invariant.apply_singleton_ne_top_of_integral_ne_zero`: an invariant
  measure of an irreducible chain with an integrable function of nonzero integral gives every
  state a mass in `(0, ∞)`.
* `ProbabilityTheory.Kernel.IsRecurrent.ae_tendsto_inv_mul_sum_excursion`: the strong law of large
  numbers for the sums over successive return cycles.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Theorem 5.5.7 and Exercise 5.6.5.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Theorem 1.7.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti TauCeti.Probability

open scoped ENNReal Topology

namespace TauCeti.Probability

variable {α M : Type*}

section Algebraic

variable [AddCommMonoid M]

/-- The **cycle sum** of `h : α → M` along a path `w : ℕ → α`: the sum of `h (w k)` over the times
`k < T_x⁺(w)` before the first return `T_x⁺(w) = Function.hittingAfter w {x} 1` of `w` to `x` at a
positive time. For a path started at `x` this sums `h` over the first return cycle, the start
included and the return excluded. Where the path never returns to `x`, the cycle sum is the empty
sum `0`. -/
noncomputable def cycleSum (x : α) (h : α → M) (w : ℕ → α) : M :=
  ∑ k ∈ range ((Function.hittingAfter w {x} 1).untopD 0), h (w k)

theorem cycleSum_def (x : α) (h : α → M) (w : ℕ → α) :
    cycleSum x h w = ∑ k ∈ range ((Function.hittingAfter w {x} 1).untopD 0), h (w k) :=
  (rfl)

/-- On a path returning to `x` at time `n`, the cycle sum is the sum of `h` over the times
before `n`. -/
theorem cycleSum_of_hittingAfter_eq {x : α} {w : ℕ → α} {n : ℕ}
    (hn : Function.hittingAfter w {x} 1 = n) (h : α → M) :
    cycleSum x h w = ∑ k ∈ range n, h (w k) := by
  rw [cycleSum_def, hn, ← WithTop.coe_natCast, WithTop.untopD_coe, Nat.cast_id]

/-- On a path that never returns to `x`, the cycle sum is `0`. -/
theorem cycleSum_of_hittingAfter_eq_top {x : α} {w : ℕ → α}
    (hw : Function.hittingAfter w {x} 1 = ⊤) (h : α → M) :
    cycleSum x h w = 0 := by
  rw [cycleSum_def, hw, WithTop.untopD_top, range_zero, sum_empty]

@[simp]
theorem cycleSum_zero (x : α) : cycleSum x (0 : α → M) = 0 := by
  funext w
  simp [cycleSum_def]

theorem cycleSum_add (x : α) (h g : α → M) (w : ℕ → α) :
    cycleSum x (h + g) w = cycleSum x h w + cycleSum x g w := by
  simp [cycleSum_def, sum_add_distrib]

/-- The cycle sum of a constant is the constant times the length of the cycle. -/
theorem cycleSum_const (x : α) (c : M) (w : ℕ → α) :
    cycleSum x (fun _ => c) w = (Function.hittingAfter w {x} 1).untopD 0 • c := by
  simp [cycleSum_def]

theorem cycleSum_sub {G : Type*} [AddCommGroup G] (x : α) (h g : α → G) (w : ℕ → α) :
    cycleSum x (h - g) w = cycleSum x h w - cycleSum x g w := by
  simp [cycleSum_def, sum_sub_distrib]

/-- The extended norm of a cycle sum is at most the cycle sum of the extended norms. -/
theorem eNorm_cycleSum_le {E : Type*} [TopologicalSpace E] [ESeminormedAddCommMonoid E] (x : α)
    (h : α → E) (w : ℕ → α) :
    ‖cycleSum x h w‖ₑ ≤ cycleSum x (fun y => ‖h y‖ₑ) w :=
  eNorm_sum_le _ _

/-- On a path that returns to `x`, the cycle sum is the sum over all times `n` of `h (w n)`
restricted to the event `{n < T_x⁺}`. -/
theorem hasSum_cycleSum [TopologicalSpace M] {x : α} {w : ℕ → α}
    (hw : Function.hittingAfter w {x} 1 ≠ ⊤) (h : α → M) :
    HasSum (fun n : ℕ => {w : ℕ → α | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}.indicator
      (fun w => h (w n)) w) (cycleSum x h w) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hw
  have hsum : cycleSum x h w = ∑ n ∈ range m,
      {w : ℕ → α | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}.indicator
        (fun w => h (w n)) w := by
    rw [cycleSum_of_hittingAfter_eq hm.symm]
    refine sum_congr rfl fun n hn => ?_
    rw [Set.indicator_of_mem]
    simpa [← hm] using mem_range.mp hn
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  rw [Set.indicator_of_notMem]
  simpa [← hm] using hn

/-- On a path started at `x` that returns to `x`, the cycle sum of `h` is `h x` plus the sum of `h`
over the first excursion of the path from `x`. -/
theorem cycleSum_eq_add_sum_excursion_zero {x : α} {w : ℕ → α} (h0 : w 0 = x)
    (hw : Function.hittingAfter w {x} 1 ≠ ⊤) (h : α → M) :
    cycleSum x h w = h x + ((excursion w x 0).map h).sum := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hw
  have hm1 : 1 ≤ m := by
    exact_mod_cast hm.symm ▸ Function.start_le_hittingAfter (f := w) (A := {x}) (t₀ := 1)
  have hmx : w m = x := by
    obtain ⟨s, ⟨hs1, hsm⟩, hsx⟩ := Function.hittingAfter_le_iff.mp hm.symm.le
    rcases hsm.lt_or_eq with hlt | rfl
    · exact absurd hsx (Function.notMem_of_lt_hittingAfter hs1 (by rw [← hm]; exact_mod_cast hlt))
    · exact hsx
  -- The return at time `m` is the first visit after the visit at time `0`.
  have hcount : visitCount w x m = 1 := by
    have hne : ∀ j, 0 < j → j < m → w j ≠ w 0 := fun j hj hjm => h0 ▸
      Function.notMem_of_lt_hittingAfter (A := {x}) (Nat.one_le_iff_ne_zero.mpr hj.ne')
        (by rw [← hm]; exact_mod_cast hjm)
    simpa [h0] using visitCount_eq_succ_of_forall_ne w (by omega) hne
  have hv1 : visitTime w x 1 = m := hcount ▸ visitTime_visitCount hmx
  rw [cycleSum_of_hittingAfter_eq hm.symm, excursion_def, visitTime_zero_of_eq h0, zero_add, hv1]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [sum_range_succ', h0, add_comm, List.Ico, List.range'_eq_map_range, Nat.add_sub_cancel,
    List.map_map, List.map_map, sum_eq_multiset_sum, range_val, ← Multiset.coe_range,
    Multiset.map_coe, Multiset.sum_coe]
  simp [Function.comp_def, add_comm]

end Algebraic

section Measurability

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The cycle sum of a strongly measurable function is a strongly measurable function of the
path. -/
theorem stronglyMeasurable_cycleSum [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M]
    [TopologicalSpace.PseudoMetrizableSpace M] (x : α) {h : α → M} (hh : StronglyMeasurable h) :
    StronglyMeasurable (cycleSum x h) := by
  have hT := measurable_hittingAfter_coord (measurableSet_singleton x) 1
  -- The cycle sum is the sum over `N` of the sum up to `N`, restricted to `{T_x⁺ = N}`.
  refine stronglyMeasurable_of_tendsto (f := fun (L : ℕ) w => ∑ N ∈ range L,
      {w : ℕ → α | Function.hittingAfter w {x} 1 = N}.indicator
        (fun w => ∑ k ∈ range N, h (w k)) w) atTop (fun L => ?_) (tendsto_pi_nhds.mpr fun w => ?_)
  · exact Finset.stronglyMeasurable_fun_sum _ fun N _ =>
      (Finset.stronglyMeasurable_fun_sum _ fun k _ =>
        hh.comp_measurable (measurable_pi_apply k)).indicator
          ((measurableSet_singleton (N : WithTop ℕ)).preimage hT)
  · refine HasSum.tendsto_sum_nat ?_
    cases hw : Function.hittingAfter w {x} 1 with
    | top =>
      rw [cycleSum_of_hittingAfter_eq_top hw]
      convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : M)) 0) with N
      rw [Set.indicator_of_notMem]
      simp [hw]
    | coe m =>
      rw [cycleSum_of_hittingAfter_eq hw]
      convert hasSum_single m fun N hN => ?_ using 1
      · rw [Set.indicator_of_mem]
        simp [hw]
      · rw [Set.indicator_of_notMem]
        simpa [hw] using Ne.symm hN

end Measurability

end TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {α M E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {κ : Kernel α α}
  [IsMarkovKernel κ] {x : α}

/-! ### The cycle formula against the cycle occupation measure -/

/-- A property holding almost everywhere for the cycle occupation measure at `x` holds, almost
surely for the chain started at `x`, at every state visited before the first return to `x`. -/
theorem ae_forall_lt_hittingAfter_of_ae_cycleOccupation {p : α → Prop}
    (hp : ∀ᵐ y ∂κ.cycleOccupation x, p y) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ,
      ∀ n : ℕ, (n : WithTop ℕ) < Function.hittingAfter w {x} 1 → p (w n) := by
  rw [ae_all_iff]
  intro n
  refine (ae_restrict_iff'
    (measurable_hittingAfter_coord (measurableSet_singleton x) 1 measurableSet_Ioi)).mp ?_
  refine ae_of_ae_map (measurable_pi_apply n).aemeasurable ?_
  rw [cycleOccupation_def] at hp
  exact ae_mono (Measure.le_sum _ n) hp

/-- Functions that agree almost everywhere for the cycle occupation measure at `x` have almost
surely equal cycle sums under the chain started at `x`. -/
theorem cycleSum_ae_eq_of_ae_eq [AddCommMonoid M] {h g : α → M}
    (hhg : h =ᵐ[κ.cycleOccupation x] g) :
    cycleSum x h =ᵐ[markovChainLaw (Measure.dirac x) κ] cycleSum x g := by
  filter_upwards [ae_forall_lt_hittingAfter_of_ae_cycleOccupation hhg] with w hw
  cases hT : Function.hittingAfter w {x} 1 with
  | top => rw [cycleSum_of_hittingAfter_eq_top hT, cycleSum_of_hittingAfter_eq_top hT]
  | coe m =>
    rw [cycleSum_of_hittingAfter_eq hT, cycleSum_of_hittingAfter_eq hT]
    exact sum_congr rfl fun k hk => hw k (by simpa [hT] using mem_range.mp hk)

/-- The cycle sum of a function that is almost everywhere strongly measurable for the cycle
occupation measure is almost everywhere strongly measurable for the chain started at `x`. -/
theorem aestronglyMeasurable_cycleSum [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M]
    [TopologicalSpace.PseudoMetrizableSpace M] {h : α → M}
    (hh : AEStronglyMeasurable h (κ.cycleOccupation x)) :
    AEStronglyMeasurable (cycleSum x h) (markovChainLaw (Measure.dirac x) κ) :=
  (stronglyMeasurable_cycleSum x hh.stronglyMeasurable_mk).aestronglyMeasurable.congr
    (cycleSum_ae_eq_of_ae_eq hh.ae_eq_mk).symm

/-- At any state `x`, the expected cycle sum of a function with values in `[0, ∞]` under the chain
started at `x` is at most the integral of the function against the cycle occupation measure; the
paths that never return contribute to the latter but not to the former. -/
theorem lintegral_cycleSum_le {h : α → ℝ≥0∞} (hh : AEMeasurable h (κ.cycleOccupation x)) :
    ∫⁻ w, cycleSum x h w ∂markovChainLaw (Measure.dirac x) κ ≤
      ∫⁻ y, h y ∂κ.cycleOccupation x := by
  rw [lintegral_congr_ae (cycleSum_ae_eq_of_ae_eq hh.ae_eq_mk), lintegral_congr_ae hh.ae_eq_mk,
    lintegral_cycleOccupation κ x hh.measurable_mk]
  refine lintegral_mono fun w => ?_
  by_cases hw : Function.hittingAfter w {x} 1 = ⊤
  · rw [cycleSum_of_hittingAfter_eq_top hw]
    exact bot_le
  · exact (hasSum_cycleSum hw _).tsum_eq.ge

/-- **The cycle formula** for functions with values in `[0, ∞]`: at a recurrent state `x`, the
expected cycle sum of `h` under the chain started at `x` is the integral of `h` against the cycle
occupation measure. -/
theorem IsRecurrent.lintegral_cycleSum (hx : κ.IsRecurrent x) {h : α → ℝ≥0∞}
    (hh : AEMeasurable h (κ.cycleOccupation x)) :
    ∫⁻ w, cycleSum x h w ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, h y ∂κ.cycleOccupation x := by
  rw [lintegral_congr_ae (cycleSum_ae_eq_of_ae_eq hh.ae_eq_mk), lintegral_congr_ae hh.ae_eq_mk,
    lintegral_cycleOccupation κ x hh.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [hx.ae_hittingAfter_one_ne_top] with w hw
  exact (hasSum_cycleSum hw _).tsum_eq.symm

variable [NormedAddCommGroup E]

/-- At any state `x`, the cycle sum of a function integrable for the cycle occupation measure is
integrable for the chain started at `x`. -/
theorem integrable_cycleSum {h : α → E} (hh : Integrable h (κ.cycleOccupation x)) :
    Integrable (cycleSum x h) (markovChainLaw (Measure.dirac x) κ) := by
  refine ⟨aestronglyMeasurable_cycleSum hh.1, ?_⟩
  rw [hasFiniteIntegral_def]
  calc ∫⁻ w, ‖cycleSum x h w‖ₑ ∂markovChainLaw (Measure.dirac x) κ
      ≤ ∫⁻ w, cycleSum x (fun y => ‖h y‖ₑ) w ∂markovChainLaw (Measure.dirac x) κ :=
        lintegral_mono fun w => eNorm_cycleSum_le x h w
    _ ≤ ∫⁻ y, ‖h y‖ₑ ∂κ.cycleOccupation x := lintegral_cycleSum_le hh.1.eNorm
    _ < ∞ := hh.2

variable [NormedSpace ℝ E]

/-- **The cycle formula**: at a recurrent state `x`, for a function `h` integrable for the cycle
occupation measure, the expected cycle sum of `h` under the chain started at `x` is the integral
of `h` against the cycle occupation measure. -/
theorem IsRecurrent.integral_cycleSum (hx : κ.IsRecurrent x) {h : α → E}
    (hh : Integrable h (κ.cycleOccupation x)) :
    ∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac x) κ = ∫ y, h y ∂κ.cycleOccupation x := by
  set P := markovChainLaw (Measure.dirac x) κ
  set A : ℕ → Set (ℕ → α) := fun n => {w | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}
  set ν : ℕ → Measure α := fun n => (P.restrict (A n)).map fun w => w n
  have hcyc : κ.cycleOccupation x = Measure.sum ν := cycleOccupation_def κ x
  have hA : ∀ n, MeasurableSet (A n) := fun n =>
    measurable_hittingAfter_coord (measurableSet_singleton x) 1 measurableSet_Ioi
  have hhν : ∀ n, AEStronglyMeasurable h (ν n) := fun n =>
    hh.1.mono_measure (hcyc ▸ Measure.le_sum ν n)
  have hmeas : ∀ n, AEStronglyMeasurable (fun w => (A n).indicator (fun w => h (w n)) w) P :=
    fun n => (aestronglyMeasurable_indicator_iff (hA n)).mpr
      ((hhν n).comp_aemeasurable (measurable_pi_apply n).aemeasurable)
  have hlin : ∀ n, ∫⁻ w, ‖(A n).indicator (fun w => h (w n)) w‖ₑ ∂P = ∫⁻ y, ‖h y‖ₑ ∂ν n :=
    fun n => by
      simp_rw [eNorm_indicator_eq_indicator_eNorm]
      rw [lintegral_indicator (hA n),
        lintegral_map' (hhν n).eNorm (measurable_pi_apply n).aemeasurable]
  have hsum : ∑' n, ∫⁻ w, ‖(A n).indicator (fun w => h (w n)) w‖ₑ ∂P ≠ ∞ := by
    simp_rw [hlin]
    rw [← lintegral_sum_measure, ← hcyc]
    exact hh.2.ne
  calc ∫ w, cycleSum x h w ∂P = ∫ w, ∑' n, (A n).indicator (fun w => h (w n)) w ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hx.ae_hittingAfter_one_ne_top] with w hw
        exact (hasSum_cycleSum hw h).tsum_eq.symm
    _ = ∑' n, ∫ w, (A n).indicator (fun w => h (w n)) w ∂P := integral_tsum hmeas hsum
    _ = ∑' n, ∫ y, h y ∂ν n := by
        refine tsum_congr fun n => ?_
        rw [integral_indicator (hA n), integral_map (measurable_pi_apply n).aemeasurable (hhν n)]
    _ = ∫ y, h y ∂κ.cycleOccupation x := by
        rw [hcyc, integral_sum_measure (hcyc ▸ hh)]

/-! ### The cycle formula against an invariant measure -/

section Irreducible

variable [IsIrreducible Measure.count κ] {μ : Measure α}

omit [IsMarkovKernel κ] [NormedSpace ℝ E] in
/-- If an invariant measure of an irreducible chain gives some state infinite mass, then it gives
every state infinite mass, and the zero function is the only integrable function. -/
theorem Invariant.eq_zero_of_integrable_of_apply_singleton_eq_top (hμ : κ.Invariant μ)
    (hx : μ {x} = ∞) {g : α → E} (hg : Integrable g μ) :
    g = 0 := by
  funext y
  have hy := hμ.apply_singleton_eq_top_of_reaches hx
    (isIrreducible_count_iff_forall_reaches.mp ‹_› x y)
  have hle : ‖g y‖ₑ * μ {y} ≤ ∫⁻ z, ‖g z‖ₑ ∂μ :=
    (lintegral_singleton (μ := μ) (fun z => ‖g z‖ₑ) y).symm.trans_le
      (setLIntegral_le_lintegral {y} fun z => ‖g z‖ₑ)
  by_contra hne
  rw [hy, ENNReal.mul_top (eNorm_ne_zero.mpr hne)] at hle
  exact hg.2.ne (top_le_iff.mp hle)

omit [MeasurableSingletonClass α] [IsMarkovKernel κ] in
/-- An invariant measure of an irreducible chain under which some function has a nonzero integral
charges every state. -/
theorem Invariant.apply_singleton_ne_zero_of_integral_ne_zero (hμ : κ.Invariant μ) {g : α → E}
    (hg : ∫ y, g y ∂μ ≠ 0) (x : α) :
    μ {x} ≠ 0 :=
  (hμ.apply_singleton_pos_of_ne_zero (by rintro rfl; simp at hg) x).ne'

omit [IsMarkovKernel κ] in
/-- An invariant measure of an irreducible chain under which some integrable function has a
nonzero integral is finite at every state. -/
theorem Invariant.apply_singleton_ne_top_of_integral_ne_zero (hμ : κ.Invariant μ) {g : α → E}
    (hgi : Integrable g μ) (hg : ∫ y, g y ∂μ ≠ 0) (x : α) :
    μ {x} ≠ ∞ := fun hx => by
  simp [hμ.eq_zero_of_integrable_of_apply_singleton_eq_top hx hgi] at hg

/-- **The cycle formula against an invariant measure**, for functions with values in `[0, ∞]`: on
an irreducible chain with `x` recurrent, every invariant measure `μ`, finite or not, integrates `h`
to `μ {x}` times the expected cycle sum of `h` under the chain started at `x`. -/
theorem Invariant.lintegral_eq_mul_lintegral_cycleSum (hμ : κ.Invariant μ) (hx : κ.IsRecurrent x)
    (h : α → ℝ≥0∞) :
    ∫⁻ y, h y ∂μ = μ {x} * ∫⁻ w, cycleSum x h w ∂markovChainLaw (Measure.dirac x) κ := by
  have := countable_of_isIrreducible_count (κ := κ)
  rw [hx.lintegral_cycleSum Measurable.of_discrete.aemeasurable]
  rcases ne_or_eq (μ {x}) ∞ with hμx | hμx
  · rw [← smul_eq_mul, ← lintegral_smul_measure, ← hμ.eq_smul_cycleOccupation hx hμx]
  -- If `μ {x} = ∞`, every state has infinite `μ`-mass and positive cycle occupation, so both
  -- sides are `∞` unless `h` vanishes identically.
  have hreach := isIrreducible_count_iff_forall_reaches.mp ‹_› x
  rcases eq_or_ne h 0 with rfl | hne
  · simp
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ∫⁻ z, h z ∂κ.cycleOccupation x :=
    (ENNReal.mul_pos hy (hx.cycleOccupation_singleton_pos_of_reaches (hreach y)).ne').trans_le
      ((lintegral_singleton h y).symm.trans_le (setLIntegral_le_lintegral {y} h))
  have hle : h y * μ {y} ≤ ∫⁻ z, h z ∂μ :=
    (lintegral_singleton h y).symm.trans_le (setLIntegral_le_lintegral {y} h)
  rw [hμ.apply_singleton_eq_top_of_reaches hμx (hreach y), ENNReal.mul_top hy] at hle
  rw [hμx, ENNReal.top_mul hpos.ne', top_le_iff.mp hle]

omit [NormedSpace ℝ E] in
/-- On an irreducible chain with `x` recurrent, the cycle sum of a function integrable for an
invariant measure `μ` with `μ {x} ≠ 0` is integrable for the chain started at `x`. -/
theorem Invariant.integrable_cycleSum (hμ : κ.Invariant μ) (hx : κ.IsRecurrent x)
    (hμx₀ : μ {x} ≠ 0) {h : α → E} (hh : Integrable h μ) :
    Integrable (cycleSum x h) (markovChainLaw (Measure.dirac x) κ) := by
  rcases eq_or_ne (μ {x}) ∞ with hμx | hμx
  · simp [hμ.eq_zero_of_integrable_of_apply_singleton_eq_top hμx hh]
  refine Kernel.integrable_cycleSum ?_
  have hcyc : κ.cycleOccupation x = (μ {x})⁻¹ • μ := by
    have hμeq := hμ.eq_smul_cycleOccupation hx hμx
    calc κ.cycleOccupation x = ((μ {x})⁻¹ * μ {x}) • κ.cycleOccupation x := by
          rw [ENNReal.inv_mul_cancel hμx₀ hμx, one_smul]
      _ = (μ {x})⁻¹ • μ := by rw [← smul_smul, ← hμeq]
  rw [hcyc]
  exact hh.smul_measure (ENNReal.inv_ne_top.mpr hμx₀)

/-- **The cycle formula against an invariant measure**: on an irreducible chain with `x`
recurrent, every invariant measure `μ` integrates a `μ`-integrable function `h` to `μ {x}` times
the expected cycle sum of `h` under the chain started at `x`. -/
theorem Invariant.integral_eq_measureReal_smul_integral_cycleSum (hμ : κ.Invariant μ)
    (hx : κ.IsRecurrent x) {h : α → E} (hh : Integrable h μ) :
    ∫ y, h y ∂μ = μ.real {x} • ∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac x) κ := by
  rcases eq_or_ne (μ {x}) ∞ with hμx | hμx
  · simp [hμ.eq_zero_of_integrable_of_apply_singleton_eq_top hμx hh]
  have hμeq := hμ.eq_smul_cycleOccupation hx hμx
  rcases eq_or_ne (μ {x}) 0 with hμx₀ | hμx₀
  · rw [hμx₀, zero_smul] at hμeq
    simp [hμeq]
  have hcyc : Integrable h (κ.cycleOccupation x) := by
    refine (integrable_smul_measure (c := μ {x}) hμx₀ hμx).mp ?_
    rwa [← hμeq]
  rw [hx.integral_cycleSum hcyc, measureReal_def, ← integral_smul_measure, ← hμeq]

end Irreducible

/-! ### The strong law for the sums over successive excursions -/

section Excursion

variable [Countable α]

/-- **The strong law for excursion sums.** At a recurrent state `x` of a chain on a countable
state space, let `h` be integrable for the cycle occupation measure. The sums
`h x + ∑_{y ∈ excursion w x j} h y` of `h` over the successive return cycles of the chain started
at `x` are independent copies of the cycle sum of `h`, so their averages converge almost surely to
`∫ h ∂(κ.cycleOccupation x)`. -/
theorem IsRecurrent.ae_tendsto_inv_mul_sum_excursion (hx : κ.IsRecurrent x) {h : α → ℝ}
    (hh : Integrable h (κ.cycleOccupation x)) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ range N, (h x + ((excursion w x j).map h).sum))
        atTop (𝓝 (∫ y, h y ∂κ.cycleOccupation x)) := by
  set P := markovChainLaw (Measure.dirac x) κ
  have hret : ∀ᵐ w ∂P, {n | w n = x}.Infinite :=
    (κ.ae_infinite_setOf_eq_markovChainLaw_dirac_iff x).mpr (isRecurrent_iff.mp hx)
  set G : List α → ℝ := fun l => h x + (l.map h).sum
  set F : ℕ → (ℕ → α) → ℝ := fun j => G ∘ excursionProcess (fun n (w : ℕ → α) => w n) x j
  have hF : ∀ j w, F j w = h x + ((excursion w x j).map h).sum := fun j w => by
    simp [F, G, excursionProcess_apply]
  have hG : Measurable G := Measurable.of_discrete
  have hexc : ∀ j, AEMeasurable (excursionProcess (fun n (w : ℕ → α) => w n) x j) P := fun j =>
    aemeasurable_excursionProcess (fun i => (measurable_pi_apply i).aemeasurable) x
      (measurableSet_singleton x) j
  have hlaw : ∀ j, P.map (excursionProcess (fun n (w : ℕ → α) => w n) x j) = excursionLaw κ x :=
    fun j => map_excursionProcess_eq_excursionLaw j
      (hret.mono fun _ hw => exists_visitCount_of_infinite hw (j + 1))
  have hindep : ProbabilityTheory.iIndepFun F P :=
    (iIndepFun_excursionProcess hret).comp (fun _ => G) fun _ => hG
  have hident : ∀ j, IdentDistrib (F j) (F 0) P P := fun j =>
    (IdentDistrib.mk (hexc j) (hexc 0) ((hlaw j).trans (hlaw 0).symm)).comp hG
  -- The sum over the first cycle is the cycle sum, whose law the cycle formula controls.
  have hF0 : F 0 =ᵐ[P] cycleSum x h := by
    filter_upwards [hx.ae_hittingAfter_one_ne_top, markovChainLaw_dirac_ae_apply_zero κ x]
      with w hw h0
    rw [hF]
    exact (cycleSum_eq_add_sum_excursion_zero h0 hw h).symm
  have hint : Integrable (F 0) P := (integrable_cycleSum hh).congr hF0.symm
  have hmean : ∫ w, F 0 w ∂P = ∫ y, h y ∂κ.cycleOccupation x := by
    rw [integral_congr_ae hF0, hx.integral_cycleSum hh]
  filter_upwards [strong_law_ae F hint (fun i j hij => hindep.indepFun hij) hident] with w hw
  rw [hmean] at hw
  simpa only [smul_eq_mul, hF] using hw

end Excursion

end ProbabilityTheory.Kernel
