/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CycleSum
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.Occupation.Stopped
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.Occupation.Integral

/-!
# Sums before the first entrance to a state

Write `ℙ_y = markovChainLaw (dirac y) κ` for the path law of a Markov chain started at `y`, and
`H_x(w) = Function.hittingAfter w {x} 0` for the first entrance time of a path `w` to `x`, which is
`0` on a path started at `x`. The *entrance sum* of a function `h` on the state space along `w` is

```text
entranceSum x h w = ∑_{k < H_x(w)} h (w k),
```

the empty sum `0` where the path never enters `x`. It is the companion of the cycle sum
`cycleSum x h w`, which runs up to the first return to `x` at a positive time: the two agree on
paths that do not start at `x`, and on a path that returns to `x` the cycle sum is `h (w 0)` plus
the entrance sum of the path seen from time one.

Averaging the last identity over the first step gives the **first-step equation** of the expected
entrance sum `g y = ∫ w, entranceSum x h w ∂ℙ_y`. If `x` is recurrent and `h`, with values in a
Banach space, is integrable for the cycle occupation measure `λ_x` of `x`, then at every state `y`
reachable from `x`

```text
g y - ∫ z, g z ∂(κ y) = h y             for y ≠ x,
g x - ∫ z, g z ∂(κ x) = h x - ∫ h ∂λ_x.
```

So `g` solves the Poisson equation `g - P g = h` as soon as `∫ h ∂λ_x = 0`. Conversely, the expected
entrance sum of `h - P h` from `y` is `h y - h x`: the expected increments of `h` along the path
telescope, up to the entrance to `x`.

All integrability here comes from the integrability of `h` for `λ_x`. That gives a finite expected
cycle sum of `‖h‖` from `x`. If this expectation is finite from `y`, then it is finite from
`κ y`-almost every state, by the first-step inequality, so by induction on the number of steps it is
finite from every state reachable from `x`. Applied to the function that is `∞` on a `λ_x`-null set
and `0` off it, this also shows that cycle sums and entrance sums from such a state depend on `h`
only up to a `λ_x`-null set.

The expected entrance sums also describe the functions whose cycle sums vanish. On a countable
state space, if `h` is a coboundary along the transitions, `h y = u y - u z` whenever
`κ y {z} > 0`, then its cycle sum from `x` vanishes almost surely
(`ProbabilityTheory.Kernel.cycleSum_ae_eq_zero_of_eq_sub`). Conversely, if `x` is recurrent and the
cycle sum of `h` from `x` vanishes almost surely, then `h y = g y - g z` along every transition
`y → z` of positive mass from a state reachable from `x`.
Indeed the cycle sum from every such state `y` is then almost surely the constant `g y`: this holds
at `x`, and it passes along every transition of positive mass, because the cycle sum from `y` is
`h y` plus the entrance sum of the path seen from time one.

## Main definitions

* `TauCeti.Probability.entranceSum`: the sum of a function along a path before its first entrance
  to a state.

## Main statements

* `TauCeti.Probability.cycleSum_eq_add_entranceSum_shift`: on a path that returns to `x`, the cycle
  sum is `h (w 0)` plus the entrance sum of the shifted path.
* `ProbabilityTheory.Kernel.cycleSum_ae_eq_of_reaches` and
  `ProbabilityTheory.Kernel.entranceSum_ae_eq_of_reaches`: functions that agree almost everywhere
  for the cycle occupation measure of `x` have almost surely equal cycle sums and entrance sums from
  every state reachable from `x`.
* `ProbabilityTheory.Kernel.integrable_cycleSum_of_reaches` and
  `ProbabilityTheory.Kernel.integrable_entranceSum_of_reaches`: for `h` integrable for
  the cycle occupation measure of `x`, cycle sums and entrance sums are integrable from every state
  reachable from `x`.
* `ProbabilityTheory.Kernel.integrable_integral_entranceSum_of_reaches`: at such a state `y`, the
  expected entrance sum is integrable for `κ y`.
* `ProbabilityTheory.Kernel.IsRecurrent.integral_entranceSum_sub_integral`: the first-step equation.
* `ProbabilityTheory.Kernel.IsRecurrent.integral_entranceSum_sub_integral_eq_sub`: the expected
  entrance sum of `z ↦ h z - ∫ h ∂(κ z)` from `y` is `h y - h x`.
* `ProbabilityTheory.Kernel.IsRecurrent.eq_integral_entranceSum_sub_of_cycleSum_ae_eq_zero`: at a
  recurrent `x`, if the cycle sum of `h` vanishes almost surely, then `h y = g y - g z` whenever `y`
  is reachable from `x` and `κ y {z} > 0`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.3 and §1.7, for first-step
  analysis and sums over an excursion.
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti TauCeti.Probability

open scoped ENNReal

namespace TauCeti.Probability

variable {α M : Type*}

section Algebraic

variable [AddCommMonoid M]

/-- The **entrance sum** of `h : α → M` along a path `w : ℕ → α`: the sum of `h (w k)` over the
times `k < H_x(w)` before the first entrance `H_x(w) = Function.hittingAfter w {x} 0` of `w` to `x`.
Time zero counts as an entrance, so the entrance sum is `0` on a path started at `x`. Where the
path never enters `x`, it is the empty sum `0`. -/
noncomputable def entranceSum (x : α) (h : α → M) (w : ℕ → α) : M :=
  ∑ k ∈ range ((Function.hittingAfter w {x} 0).untopD 0), h (w k)

theorem entranceSum_def (x : α) (h : α → M) (w : ℕ → α) :
    entranceSum x h w = ∑ k ∈ range ((Function.hittingAfter w {x} 0).untopD 0), h (w k) :=
  (rfl)

/-- On a path entering `x` first at time `n`, the entrance sum is the sum of `h` over the times
before `n`. -/
theorem entranceSum_of_hittingAfter_eq {x : α} {w : ℕ → α} {n : ℕ}
    (hn : Function.hittingAfter w {x} 0 = n) (h : α → M) :
    entranceSum x h w = ∑ k ∈ range n, h (w k) := by
  rw [entranceSum_def, hn]
  norm_cast

/-- On a path that never enters `x`, the entrance sum is `0`. -/
@[simp]
theorem entranceSum_of_hittingAfter_eq_top {x : α} {w : ℕ → α}
    (hw : Function.hittingAfter w {x} 0 = ⊤) (h : α → M) :
    entranceSum x h w = 0 := by
  rw [entranceSum_def, hw, WithTop.untopD_top, range_zero, sum_empty]

/-- On a path started at `x`, the entrance sum is `0`. -/
@[simp]
theorem entranceSum_of_apply_zero_eq {x : α} {w : ℕ → α} (h0 : w 0 = x) (h : α → M) :
    entranceSum x h w = 0 := by
  have hT : Function.hittingAfter w {x} 0 = (0 : ℕ) :=
    (Function.hittingAfter_eq_start (A := {x}) h0).trans (Nat.cast_withTop 0).symm
  rw [entranceSum_of_hittingAfter_eq hT, range_zero, sum_empty]

/-- On a path that does not start at `x`, the first entrance to `x` is the first return, and the
entrance sum is the cycle sum. -/
theorem entranceSum_eq_cycleSum_of_apply_zero_ne {x : α} {w : ℕ → α} (h0 : w 0 ≠ x) (h : α → M) :
    entranceSum x h w = cycleSum x h w := by
  rw [entranceSum_def, cycleSum_def,
    ← hittingAfter_succ_of_notMem (u := fun n (w : ℕ → α) => w n) (s := {x}) (m := 0) h0]

/-- The entrance sum is the cycle sum restricted to the paths that do not start at `x`. -/
theorem entranceSum_eq_indicator_cycleSum (x : α) (h : α → M) :
    entranceSum x h = {w : ℕ → α | w 0 ≠ x}.indicator (cycleSum x h) := by
  funext w
  by_cases h0 : w 0 = x
  · simp [h0]
  · rw [Set.indicator_of_mem (by exact h0), entranceSum_eq_cycleSum_of_apply_zero_ne h0]

@[simp]
theorem entranceSum_zero (x : α) : entranceSum x (0 : α → M) = 0 := by
  funext w
  simp [entranceSum_def]

theorem entranceSum_add (x : α) (h g : α → M) (w : ℕ → α) :
    entranceSum x (h + g) w = entranceSum x h w + entranceSum x g w := by
  simp [entranceSum_def, sum_add_distrib]

/-- The entrance sum of a constant is the constant times the entrance time. -/
theorem entranceSum_const (x : α) (c : M) (w : ℕ → α) :
    entranceSum x (fun _ => c) w = (Function.hittingAfter w {x} 0).untopD 0 • c := by
  simp [entranceSum_def]

theorem entranceSum_sub {G : Type*} [AddCommGroup G] (x : α) (h g : α → G) (w : ℕ → α) :
    entranceSum x (h - g) w = entranceSum x h w - entranceSum x g w := by
  simp [entranceSum_def, sum_sub_distrib]

/-- The extended norm of an entrance sum is at most the entrance sum of the extended norms. -/
theorem eNorm_entranceSum_le {E : Type*} [TopologicalSpace E] [ESeminormedAddCommMonoid E] (x : α)
    (h : α → E) (w : ℕ → α) :
    ‖entranceSum x h w‖ₑ ≤ entranceSum x (fun y => ‖h y‖ₑ) w :=
  eNorm_sum_le _ _

/-- On a path that returns to `x`, the cycle sum of `h` is its value at the start plus its entrance
sum along the path seen from time one. -/
theorem cycleSum_eq_add_entranceSum_shift {x : α} {w : ℕ → α}
    (hw : Function.hittingAfter w {x} 1 ≠ ⊤) (h : α → M) :
    cycleSum x h w = h (w 0) + entranceSum x h (shift α w) := by
  have hT : Function.hittingAfter w {x} 1 = Function.hittingAfter (shift α w) {x} 0 + 1 :=
    hittingAfter_coord_succ {x} 0 w
  have hS : Function.hittingAfter (shift α w) {x} 0 ≠ ⊤ := fun h' =>
    hw (by rw [hT, h', WithTop.top_add])
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hS
  rw [entranceSum_of_hittingAfter_eq hm.symm,
    cycleSum_of_hittingAfter_eq (n := m + 1) (by rw [hT, ← hm]; norm_cast), sum_range_succ',
    add_comm]
  simp only [shift_apply]

/-- The entrance sum of a function with values in `[0, ∞]` along the path seen from time one is at
most its cycle sum. No return to `x` is needed. -/
theorem entranceSum_shift_le_cycleSum (x : α) (h : α → ℝ≥0∞) (w : ℕ → α) :
    entranceSum x h (shift α w) ≤ cycleSum x h w := by
  by_cases hw : Function.hittingAfter w {x} 1 = ⊤
  · have hT : Function.hittingAfter (shift α w) {x} 0 = ⊤ := by
      have := (hittingAfter_coord_succ {x} 0 w).symm.trans hw
      simpa using this
    simp [hT]
  · rw [cycleSum_eq_add_entranceSum_shift hw]
    exact le_add_self

/-- Two functions that agree off a set `N` have equal sums along a path over any set of times at
which the function that is `∞` on `N` and `0` off `N` has a finite sum. -/
private theorem sum_eq_of_sum_indicator_top_lt_top {N : Set α} {h g : α → M}
    (hN : ∀ z ∉ N, h z = g z) {s : Finset ℕ} {w : ℕ → α}
    (hw : ∑ k ∈ s, N.indicator (fun _ => (∞ : ℝ≥0∞)) (w k) < ∞) :
    ∑ k ∈ s, h (w k) = ∑ k ∈ s, g (w k) := by
  refine sum_congr rfl fun k hk => hN _ fun hkN => ?_
  simpa [hkN] using ENNReal.sum_lt_top.mp hw k hk

end Algebraic

/-- The entrance sum of a strongly measurable function is a strongly measurable function of the
path. -/
theorem stronglyMeasurable_entranceSum [MeasurableSpace α] [MeasurableSingletonClass α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M]
    [TopologicalSpace.PseudoMetrizableSpace M] (x : α) {h : α → M} (hh : StronglyMeasurable h) :
    StronglyMeasurable (entranceSum x h) := by
  rw [entranceSum_eq_indicator_cycleSum]
  exact (stronglyMeasurable_cycleSum x hh).indicator
    ((measurableSet_singleton x).compl.preimage (measurable_pi_apply 0))

end TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {α M E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {κ : Kernel α α}
  [IsMarkovKernel κ] {x y : α}

/-- For the chain started at `x`, the entrance sum to `x` is almost surely `0`. -/
theorem entranceSum_ae_eq_zero [AddCommMonoid M] (κ : Kernel α α) [IsMarkovKernel κ] (x : α)
    (h : α → M) : entranceSum x h =ᵐ[markovChainLaw (Measure.dirac x) κ] 0 := by
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with w hw
  simp [hw]

/-- For the chain started at `y ≠ x`, the entrance sum to `x` is almost surely the cycle sum. -/
theorem entranceSum_ae_eq_cycleSum [AddCommMonoid M] (κ : Kernel α α) [IsMarkovKernel κ]
    (hyx : y ≠ x) (h : α → M) :
    entranceSum x h =ᵐ[markovChainLaw (Measure.dirac y) κ] cycleSum x h := by
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ y] with w hw
  exact entranceSum_eq_cycleSum_of_apply_zero_ne (hw.trans_ne hyx) h

/-- **The first-step inequality.** The expected entrance sum of a function with values in `[0, ∞]`,
averaged over the first step from `y`, is at most the expected cycle sum from `y`. -/
theorem lintegral_lintegral_entranceSum_le (κ : Kernel α α) [IsMarkovKernel κ] (x y : α)
    {h : α → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, ∫⁻ w, entranceSum x h w ∂markovChainLaw (Measure.dirac z) κ ∂κ y ≤
      ∫⁻ w, cycleSum x h w ∂markovChainLaw (Measure.dirac y) κ := by
  have hstep := lintegral_markovChainLaw_dirac_comp_shift_iterate κ 1
    (stronglyMeasurable_entranceSum x hh.stronglyMeasurable).measurable y
  rw [pow_one] at hstep
  rw [← hstep]
  exact lintegral_mono fun w => entranceSum_shift_le_cycleSum x h w

/-- The measurable case of `lintegral_cycleSum_lt_top_of_reaches`. -/
private theorem lintegral_cycleSum_lt_top_of_measurable {h : α → ℝ≥0∞} (hh : Measurable h)
    (hfin : ∫⁻ z, h z ∂κ.cycleOccupation x ≠ ∞) (hxy : κ.Reaches x y) :
    ∫⁻ w, cycleSum x h w ∂markovChainLaw (Measure.dirac y) κ < ∞ := by
  set C : α → ℝ≥0∞ := fun z => ∫⁻ w, cycleSum x h w ∂markovChainLaw (Measure.dirac z) κ
  have hC : Measurable C := by
    simpa only [markovChainKernel_apply] using
      (stronglyMeasurable_cycleSum x hh.stronglyMeasurable).measurable.lintegral_kernel
        (κ := κ.markovChainKernel)
  have hCx : C x < ∞ := (lintegral_cycleSum_le hh.aemeasurable).trans_lt hfin.lt_top
  -- Finiteness propagates to almost every state after `n` steps.
  have hae : ∀ n : ℕ, ∀ᵐ z ∂(κ ^ n) x, C z < ∞ := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_def, id_apply, ae_dirac_iff (measurableSet_lt hC measurable_const)]
      exact hCx
    | succ n ih =>
      rw [add_comm, Kernel.pow_add, pow_one]
      refine ae_comp_of_ae_ae (measurableSet_lt hC measurable_const) ?_
      filter_upwards [ih] with z hz
      have hG : Measurable fun u =>
          ∫⁻ w, entranceSum x h w ∂markovChainLaw (Measure.dirac u) κ := by
        simpa only [markovChainKernel_apply] using
          (stronglyMeasurable_entranceSum x hh.stronglyMeasurable).measurable.lintegral_kernel
            (κ := κ.markovChainKernel)
      filter_upwards [ae_lt_top hG
        ((lintegral_lintegral_entranceSum_le κ x z hh).trans_lt hz).ne] with u hu
      rcases eq_or_ne u x with rfl | hux
      · exact hCx
      · exact (lintegral_congr_ae (entranceSum_ae_eq_cycleSum κ hux h)).symm.trans_lt hu
  obtain ⟨n, hn⟩ := (reaches_def x y).mp hxy
  by_contra hy
  exact hn.ne' (measure_mono_null (Set.singleton_subset_iff.mpr hy) (ae_iff.mp (hae n)))

/-- A null set for the cycle occupation measure of `x` is contained in a measurable set `N` such
that, from every state reachable from `x`, the cycle sum of the function that is `∞` on `N` and `0`
off `N` is almost surely finite. -/
private theorem exists_measurableSet_ae_cycleSum_indicator_top_lt_top {p : α → Prop}
    (hp : ∀ᵐ z ∂κ.cycleOccupation x, p z) (hxy : κ.Reaches x y) :
    ∃ N : Set α, MeasurableSet N ∧ (∀ z ∉ N, p z) ∧
      ∀ᵐ w ∂markovChainLaw (Measure.dirac y) κ,
        cycleSum x (N.indicator fun _ => (∞ : ℝ≥0∞)) w < ∞ := by
  obtain ⟨N, hpN, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hm : Measurable (N.indicator fun _ => (∞ : ℝ≥0∞)) := measurable_const.indicator hN
  refine ⟨N, hN, fun z hz => not_not.mp fun hpz => hz (hpN hpz), ?_⟩
  refine ae_lt_top (stronglyMeasurable_cycleSum x hm.stronglyMeasurable).measurable
    (lintegral_cycleSum_lt_top_of_measurable hm ?_ hxy).ne
  simp [lintegral_indicator hN, hN0]

/-- Functions that agree almost everywhere for the cycle occupation measure of `x` have almost
surely equal cycle sums under the chain started at any state reachable from `x`. -/
theorem cycleSum_ae_eq_of_reaches [AddCommMonoid M] {h g : α → M}
    (hhg : h =ᵐ[κ.cycleOccupation x] g) (hxy : κ.Reaches x y) :
    cycleSum x h =ᵐ[markovChainLaw (Measure.dirac y) κ] cycleSum x g := by
  obtain ⟨N, -, hN, hfin⟩ := exists_measurableSet_ae_cycleSum_indicator_top_lt_top hhg hxy
  filter_upwards [hfin] with w hw
  rw [cycleSum_def] at hw
  rw [cycleSum_def, cycleSum_def]
  exact sum_eq_of_sum_indicator_top_lt_top hN hw

/-- Functions that agree almost everywhere for the cycle occupation measure of `x` have almost
surely equal entrance sums under the chain started at any state reachable from `x`. -/
theorem entranceSum_ae_eq_of_reaches [AddCommMonoid M] {h g : α → M}
    (hhg : h =ᵐ[κ.cycleOccupation x] g) (hxy : κ.Reaches x y) :
    entranceSum x h =ᵐ[markovChainLaw (Measure.dirac y) κ] entranceSum x g := by
  filter_upwards [cycleSum_ae_eq_of_reaches hhg hxy] with w hw
  by_cases h0 : w 0 = x
  · simp [h0]
  · simpa only [entranceSum_eq_cycleSum_of_apply_zero_ne h0] using hw

/-- If a function with values in `[0, ∞]` has finite integral for the cycle occupation measure of
`x`, its expected cycle sum is finite from every state reachable from `x`. -/
theorem lintegral_cycleSum_lt_top_of_reaches {h : α → ℝ≥0∞}
    (hh : AEMeasurable h (κ.cycleOccupation x)) (hfin : ∫⁻ z, h z ∂κ.cycleOccupation x ≠ ∞)
    (hxy : κ.Reaches x y) :
    ∫⁻ w, cycleSum x h w ∂markovChainLaw (Measure.dirac y) κ < ∞ := by
  rw [lintegral_congr_ae (cycleSum_ae_eq_of_reaches hh.ae_eq_mk hxy)]
  exact lintegral_cycleSum_lt_top_of_measurable hh.measurable_mk
    (by rwa [← lintegral_congr_ae hh.ae_eq_mk]) hxy

section Integrable

variable [NormedAddCommGroup E] {h : α → E}

/-- For `h` integrable for the cycle occupation measure of `x`, the cycle sum of `h` is integrable
for the chain started at any state reachable from `x`. -/
theorem integrable_cycleSum_of_reaches (hh : Integrable h (κ.cycleOccupation x))
    (hxy : κ.Reaches x y) :
    Integrable (cycleSum x h) (markovChainLaw (Measure.dirac y) κ) :=
  ⟨(stronglyMeasurable_cycleSum x hh.1.stronglyMeasurable_mk).aestronglyMeasurable.congr
      (cycleSum_ae_eq_of_reaches hh.1.ae_eq_mk hxy).symm,
    (lintegral_mono fun w => eNorm_cycleSum_le x h w).trans_lt
      (lintegral_cycleSum_lt_top_of_reaches hh.1.eNorm hh.2.ne hxy)⟩

/-- For `h` integrable for the cycle occupation measure of `x`, the entrance sum of `h` is
integrable for the chain started at any state reachable from `x`. -/
theorem integrable_entranceSum_of_reaches (hh : Integrable h (κ.cycleOccupation x))
    (hxy : κ.Reaches x y) :
    Integrable (entranceSum x h) (markovChainLaw (Measure.dirac y) κ) := by
  rw [entranceSum_eq_indicator_cycleSum]
  exact (integrable_cycleSum_of_reaches hh hxy).indicator
    ((measurableSet_singleton x).compl.preimage (measurable_pi_apply 0))

/-- From any state reachable from `x`, the entrance sum is integrable for the law of the path seen
from time one. -/
private theorem integrable_entranceSum_comp (hh : Integrable h (κ.cycleOccupation x))
    (hxy : κ.Reaches x y) :
    Integrable (entranceSum x h) (κ.markovChainKernel ∘ₘ (κ ^ 1) y) := by
  rw [← markovChainLaw_dirac_map_shift_iterate, Function.iterate_one]
  have hmeas : AEStronglyMeasurable (entranceSum x h)
      ((markovChainLaw (Measure.dirac y) κ).map (shift α)) := by
    refine (stronglyMeasurable_entranceSum x hh.1.stronglyMeasurable_mk).aestronglyMeasurable.congr
      (Filter.EventuallyEq.symm ?_)
    obtain ⟨N, hNm, hN, hfin⟩ :=
      exists_measurableSet_ae_cycleSum_indicator_top_lt_top hh.1.ae_eq_mk hxy
    have hm := (stronglyMeasurable_entranceSum x
      ((stronglyMeasurable_const (b := (∞ : ℝ≥0∞))).indicator hNm)).measurable
    filter_upwards [(ae_map_iff measurable_shift.aemeasurable
      (measurableSet_lt hm measurable_const)).mpr (hfin.mono fun w hw =>
        (entranceSum_shift_le_cycleSum x _ w).trans_lt hw)] with w hw
    rw [entranceSum_def] at hw
    rw [entranceSum_def, entranceSum_def]
    exact sum_eq_of_sum_indicator_top_lt_top hN hw
  refine (integrable_map_measure hmeas measurable_shift.aemeasurable).mpr
    ⟨hmeas.comp_aemeasurable measurable_shift.aemeasurable, ?_⟩
  exact (lintegral_mono fun w => (eNorm_entranceSum_le x h _).trans
    (entranceSum_shift_le_cycleSum x _ w)).trans_lt
      (lintegral_cycleSum_lt_top_of_reaches hh.1.eNorm hh.2.ne hxy)

variable [NormedSpace ℝ E]

/-- For `h` integrable for the cycle occupation measure of `x`, the expected entrance sum of `h`, as
a function of the starting state, is integrable for `κ y` at any state `y` reachable from `x`. -/
theorem integrable_integral_entranceSum_of_reaches (hh : Integrable h (κ.cycleOccupation x))
    (hxy : κ.Reaches x y) :
    Integrable (fun z => ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac z) κ) (κ y) := by
  simpa only [markovChainKernel_apply, pow_one] using
    Measure.integrable_integral_bind κ.markovChainKernel.aemeasurable
      (integrable_entranceSum_comp hh hxy)

/-- **First-step analysis of the cycle sum.** Let `x` be recurrent and `h` integrable for
the cycle occupation measure of `x`. From a state `y` reachable from `x`, the expected cycle sum is
`h y` plus the expected entrance sum averaged over the first step. -/
theorem IsRecurrent.integral_cycleSum_eq_add_integral [CompleteSpace E] (hx : κ.IsRecurrent x)
    (hh : Integrable h (κ.cycleOccupation x)) (hxy : κ.Reaches x y) :
    ∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac y) κ =
      h y + ∫ z, ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac z) κ ∂κ y := by
  have hret := hx.ae_hittingAfter_one_ne_top_of_reaches hxy
  have hcomp := integrable_entranceSum_comp hh hxy
  have hshift : Integrable (fun w => entranceSum x h (shift α w))
      (markovChainLaw (Measure.dirac y) κ) := by
    rw [← markovChainLaw_dirac_map_shift_iterate, Function.iterate_one] at hcomp
    exact hcomp.comp_measurable measurable_shift
  calc ∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac y) κ
      = ∫ w, h y + entranceSum x h (shift α w) ∂markovChainLaw (Measure.dirac y) κ := by
        refine integral_congr_ae ?_
        filter_upwards [hret, markovChainLaw_dirac_ae_apply_zero κ y] with w hw h0
        rw [cycleSum_eq_add_entranceSum_shift hw, h0]
    _ = h y + ∫ w, entranceSum x h (shift α w) ∂markovChainLaw (Measure.dirac y) κ := by
        rw [integral_add (integrable_const _) hshift]
        simp
    _ = _ := by
        have hstep := integral_markovChainLaw_dirac_comp_shift_iterate κ 1 y hcomp
        rw [Function.iterate_one, pow_one] at hstep
        rw [hstep]

/-- **The first-step equation of the expected entrance sum.** Let `x` be recurrent, let `h` be
integrable for the cycle occupation measure `λ_x` of `x`, and let `g y` be the expected entrance sum
of `h` to `x` from `y`. At every state `y` reachable from `x`, `g y - ∫ g ∂(κ y)` is `h y`, except
that at `y = x` it is `h x - ∫ h ∂λ_x`. -/
theorem IsRecurrent.integral_entranceSum_sub_integral [CompleteSpace E] (hx : κ.IsRecurrent x)
    (hh : Integrable h (κ.cycleOccupation x)) (hxy : κ.Reaches x y) :
    ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac y) κ -
        ∫ z, ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac z) κ ∂κ y =
      h y - ({x} : Set α).indicator (fun _ => ∫ z, h z ∂κ.cycleOccupation x) y := by
  have hstep := hx.integral_cycleSum_eq_add_integral hh hxy
  rcases eq_or_ne y x with rfl | hyx
  · rw [hx.integral_cycleSum hh] at hstep
    rw [integral_congr_ae (entranceSum_ae_eq_zero κ y h), Set.indicator_of_mem rfl, hstep]
    simp
  · rw [integral_congr_ae (entranceSum_ae_eq_cycleSum κ hyx h), hstep,
      Set.indicator_of_notMem (by simpa using hyx)]
    simp

end Integrable

/-! ### The expected entrance sum of `h - P h` -/

section Increments

variable (κ x y) in
/-- The occupation measure, before the first entrance to `x`, of the chain started at `y`. -/
private noncomputable abbrev entranceOccupation : Measure α :=
  (markovChainLaw (Measure.dirac y) κ).occupationMeasure (fun n w => w n)
    fun w => Function.hittingAfter w {x} 0

/-- A function with values in `[0, ∞]` with finite integral for the cycle occupation measure of `x`
has finite integral for the occupation measure before the entrance to `x` from any state reachable
from `x`. -/
private theorem IsRecurrent.lintegral_entranceOccupation_lt_top (hx : κ.IsRecurrent x)
    {h : α → ℝ≥0∞} (hh : Measurable h) (hfin : ∫⁻ z, h z ∂κ.cycleOccupation x ≠ ∞)
    (hxy : κ.Reaches x y) : ∫⁻ z, h z ∂κ.entranceOccupation x y < ∞ := by
  rw [Measure.lintegral_occupationMeasure_eq_lintegral_tsum
    (fun n => (measurable_pi_apply n).aemeasurable)
    (fun n => (measurable_hittingAfter_coord (measurableSet_singleton x) 0
      measurableSet_Ioi).nullMeasurableSet) hh.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_)
    (lintegral_cycleSum_lt_top_of_reaches hh.aemeasurable hfin hxy)
  filter_upwards [hx.ae_hittingAfter_ne_top_of_reaches hxy] with w hw
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hw
  rw [(hasSum_indicator_lt_hittingAfter hn.symm fun k w => h (w k)).tsum_eq,
    ← entranceSum_of_hittingAfter_eq hn.symm h, entranceSum_eq_indicator_cycleSum]
  exact Set.indicator_le_self _ _ _

/-- The occupation measure before the entrance to a recurrent state `x`, from any state reachable
from `x`, is absolutely continuous with respect to the cycle occupation measure of `x`. -/
private theorem IsRecurrent.entranceOccupation_absolutelyContinuous (hx : κ.IsRecurrent x)
    (hxy : κ.Reaches x y) : κ.entranceOccupation x y ≪ κ.cycleOccupation x := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  have h := hx.lintegral_entranceOccupation_lt_top (h := N.indicator fun _ => ∞)
    (measurable_const.indicator hN) (by simp [lintegral_indicator hN, hN0]) hxy
  rw [lintegral_indicator_const hN] at h
  by_contra h0
  exact h.ne (ENNReal.top_mul h0)

/-- A function integrable for the cycle occupation measure of a recurrent state `x` is integrable
for the occupation measure before the entrance to `x` from any state reachable from `x`. -/
private theorem IsRecurrent.integrable_entranceOccupation [NormedAddCommGroup E] {h : α → E}
    (hx : κ.IsRecurrent x) (hh : Integrable h (κ.cycleOccupation x)) (hxy : κ.Reaches x y) :
    Integrable h (κ.entranceOccupation x y) := by
  have hac := hx.entranceOccupation_absolutelyContinuous hxy
  refine ⟨hh.1.mono_ac hac, ?_⟩
  have hmk := hh.1.ae_eq_mk
  rw [hasFiniteIntegral_congr (hac.ae_eq hmk)]
  exact hx.lintegral_entranceOccupation_lt_top hh.1.stronglyMeasurable_mk.eNorm
    ((hasFiniteIntegral_congr hmk).1 hh.2).ne hxy

/-- A function integrable for the cycle occupation measure of a recurrent state `x` is also
integrable for the law obtained by one more step from the occupation measure before the entrance to
`x` from any state reachable from `x`. -/
private theorem IsRecurrent.integrable_comp_entranceOccupation [NormedAddCommGroup E] {h : α → E}
    (hx : κ.IsRecurrent x) (hh : Integrable h (κ.cycleOccupation x)) (hxy : κ.Reaches x y) :
    Integrable h (κ ∘ₘ κ.entranceOccupation x y) := by
  have hac := hx.entranceOccupation_absolutelyContinuous hxy
  -- The cycle occupation measure is invariant, so the row integrals of `‖h‖` are integrable for it.
  have hinv : κ ∘ₘ κ.cycleOccupation x = κ.cycleOccupation x := hx.invariant_cycleOccupation
  rw [← hinv] at hh
  obtain ⟨hrow, hnorm⟩ := (Measure.integrable_bind_iff κ.aemeasurable hh.1).1 hh
  exact (Measure.integrable_bind_iff κ.aemeasurable (hh.1.mono_ac (hac.comp_right κ))).2
    ⟨hac.ae_le hrow, hx.integrable_entranceOccupation hnorm hxy⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {h : α → E}

/-- From a state reachable from a recurrent state `x`, the expected entrance sum of `h` to `x` is
the integral of `h` against the occupation measure before the entrance. -/
private theorem IsRecurrent.integral_entranceSum (hx : κ.IsRecurrent x) (hxy : κ.Reaches x y)
    (hh : Integrable h (κ.entranceOccupation x y)) :
    ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac y) κ =
      ∫ z, h z ∂κ.entranceOccupation x y := by
  rw [Measure.integral_occupationMeasure_eq_integral_tsum
    (fun n => (measurable_pi_apply n).aemeasurable)
    (fun n => (measurable_hittingAfter_coord (measurableSet_singleton x) 0
      measurableSet_Ioi).nullMeasurableSet) hh]
  refine integral_congr_ae ?_
  filter_upwards [hx.ae_hittingAfter_ne_top_of_reaches hxy] with w hw
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hw
  rw [(hasSum_indicator_lt_hittingAfter hn.symm fun k w => h (w k)).tsum_eq,
    entranceSum_of_hittingAfter_eq hn.symm]

/-- After one more step from the occupation measure before the entrance to a recurrent state `x`,
the sum of `h` runs over the times `1, …, H_x` in place of `0, …, H_x - 1`. For the chain started at
`y` it loses `h y` and gains `h x`. -/
private theorem IsRecurrent.integral_comp_entranceOccupation (hx : κ.IsRecurrent x)
    (hxy : κ.Reaches x y) (hh : Integrable h (κ ∘ₘ κ.entranceOccupation x y)) :
    ∫ z, h z ∂(κ ∘ₘ κ.entranceOccupation x y) =
      ∫ w, entranceSum x h w - (h y - h x) ∂markovChainLaw (Measure.dirac y) κ := by
  rw [κ.comp_occupationMeasure _
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton x))] at hh ⊢
  rw [Measure.integral_occupationMeasure_eq_integral_tsum
    (fun n => (measurable_pi_apply (n + 1)).aemeasurable)
    (fun n => (measurable_hittingAfter_coord (measurableSet_singleton x) 0
      measurableSet_Ioi).nullMeasurableSet) hh]
  refine integral_congr_ae ?_
  filter_upwards [hx.ae_hittingAfter_ne_top_of_reaches hxy,
    markovChainLaw_dirac_ae_apply_zero κ y] with w hw hw0
  have hwx := Function.hittingAfter_mem_of_ne_top hw
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hw
  rw [← hn, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
    Set.mem_singleton_iff] at hwx
  rw [(hasSum_indicator_lt_hittingAfter hn.symm fun k w => h (w (k + 1))).tsum_eq,
    entranceSum_of_hittingAfter_eq hn.symm, ← hw0, ← hwx, ← sum_range_sub' (fun k => h (w k)),
    ← sum_sub_distrib]
  simp

/-- **The expected entrance sum of `h - P h`.** Let `x` be recurrent, and let `h` be integrable for
the cycle occupation measure of `x`. From a state `y` reachable from `x`, the expected entrance sum
to `x` of `z ↦ h z - ∫ h ∂(κ z)` is `h y - h x`: the expected increments of `h` along the path
telescope. -/
theorem IsRecurrent.integral_entranceSum_sub_integral_eq_sub [CompleteSpace E]
    (hx : κ.IsRecurrent x) (hh : Integrable h (κ.cycleOccupation x)) (hxy : κ.Reaches x y) :
    ∫ w, entranceSum x (fun z => h z - ∫ u, h u ∂κ z) w ∂markovChainLaw (Measure.dirac y) κ =
      h y - h x := by
  have hO := hx.integrable_entranceOccupation hh hxy
  have hκO := hx.integrable_comp_entranceOccupation hh hxy
  have hPO := Measure.integrable_integral_bind κ.aemeasurable hκO
  refine (hx.integral_entranceSum hxy (hO.sub hPO)).trans ?_
  rw [integral_sub' hO hPO, ← Measure.integral_bind κ.aemeasurable hκO,
    hx.integral_comp_entranceOccupation hxy hκO, ← hx.integral_entranceSum hxy hO,
    integral_sub (integrable_entranceSum_of_reaches hh hxy) (integrable_const _)]
  simp

end Increments

/-! ### Cycle sums that vanish almost surely -/

section Coboundary

variable [Countable α] [NormedAddCommGroup E] {h : α → E}

/-- If the chain started at `y` returns to `x` almost surely and its cycle sum of `h` is almost
surely the constant `c`, then after a step `y → z` of positive mass the entrance sum of `h` to `x`
is almost surely `c - h y`. -/
private theorem entranceSum_ae_eq_sub_of_cycleSum_ae_eq
    (hret : ∀ᵐ w ∂markovChainLaw (Measure.dirac y) κ, Function.hittingAfter w {x} 1 ≠ ⊤) {c : E}
    (hc : cycleSum x h =ᵐ[markovChainLaw (Measure.dirac y) κ] fun _ => c) {z : α}
    (hyz : 0 < κ y {z}) :
    entranceSum x h =ᵐ[markovChainLaw (Measure.dirac z) κ] fun _ => c - h y := by
  set S := {v : ℕ → α | entranceSum x h v ≠ c - h y}
  have hS : MeasurableSet S :=
    ((stronglyMeasurable_entranceSum x StronglyMeasurable.of_discrete).measurableSet_eq_fun
      stronglyMeasurable_const).compl
  have hshift :
      ∀ᵐ w ∂markovChainLaw (Measure.dirac y) κ, entranceSum x h (shift α w) = c - h y := by
    filter_upwards [hret, hc, markovChainLaw_dirac_ae_apply_zero κ y] with w hw hcw h0
    rw [← hcw, cycleSum_eq_add_entranceSum_shift hw, h0, add_sub_cancel_left]
  have hstep := markovChainLaw_dirac_preimage_shift_iterate (κ := κ) 1 hS y
  rw [Function.iterate_one, pow_one] at hstep
  have hzero : (fun z => markovChainLaw (Measure.dirac z) κ S) =ᵐ[κ y] 0 :=
    (lintegral_eq_zero_iff Measurable.of_discrete).mp (hstep.symm.trans (ae_iff.mp hshift))
  exact ae_iff.mpr (ae_iff_of_countable.mp hzero z hyz.ne')

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- **Vanishing cycle sums make a coboundary.** Let `x` be a recurrent state of a chain on a
countable state space, and `h` a function with values in a Banach space whose cycle sum from `x`
vanishes almost surely. Write `g y = E_y ∑_{k < H_x} h (X_k)` for the expected entrance sum of `h`
to `x` from `y`. Then `h y = g y - g z` along every transition `y → z` of positive mass from a state
`y` reachable from `x`. No integrability of `h` is assumed: the entrance sums are almost surely
constant. -/
theorem IsRecurrent.eq_integral_entranceSum_sub_of_cycleSum_ae_eq_zero (hx : κ.IsRecurrent x)
    (h0 : cycleSum x h =ᵐ[markovChainLaw (Measure.dirac x) κ] 0) (hxy : κ.Reaches x y) {z : α}
    (hyz : 0 < κ y {z}) :
    h y = ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac y) κ -
      ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac z) κ := by
  set g : α → E := fun y => ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac y) κ
  have hmean : ∀ {y : α} {c : E}, entranceSum x h =ᵐ[markovChainLaw (Measure.dirac y) κ]
      (fun _ => c) → g y = c := fun hc => by
    simp only [g, integral_congr_ae hc, integral_const, probReal_univ, one_smul]
  have hgx : g x = 0 := hmean (entranceSum_ae_eq_zero κ x h)
  -- The set of states `y` reachable from `x` whose cycle sum is almost surely `g y` contains `x`
  -- and is closed, so it contains every state reachable from `x`.
  set s := {y | κ.Reaches x y ∧ cycleSum x h =ᵐ[markovChainLaw (Measure.dirac y) κ] fun _ => g y}
  have hxs : x ∈ s := ⟨Reaches.refl x, by rw [hgx]; exact h0⟩
  have hstep : ∀ y ∈ s, ∀ z, 0 < κ y {z} →
      entranceSum x h =ᵐ[markovChainLaw (Measure.dirac z) κ] fun _ => g y - h y :=
    fun y hy _ hyz => entranceSum_ae_eq_sub_of_cycleSum_ae_eq
      (hx.ae_hittingAfter_one_ne_top_of_reaches hy.1) hy.2 hyz
  have hs : κ.IsClosedSet s := by
    refine (isClosedSet_def κ s).mpr fun y hy => ?_
    refine ae_iff.mp (ae_iff_of_countable.mpr fun z hz => ?_)
    have hyz : 0 < κ y {z} := pos_iff_ne_zero.mpr hz
    rcases eq_or_ne z x with rfl | hzx
    · exact hxs
    refine ⟨hy.1.trans (reaches_of_pos hyz), ?_⟩
    filter_upwards [entranceSum_ae_eq_cycleSum κ hzx h, hstep y hy z hyz] with w hw hw'
    rw [← hw, hw', hmean (hstep y hy z hyz)]
  have hy : y ∈ s := hs.mem_of_reaches (Set.to_countable s).measurableSet hxs hxy
  have hg : ∀ y, ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac y) κ = g y := fun _ => rfl
  rw [hg, hg, hmean (hstep y hy z hyz), sub_sub_cancel]

end Coboundary

end ProbabilityTheory.Kernel
