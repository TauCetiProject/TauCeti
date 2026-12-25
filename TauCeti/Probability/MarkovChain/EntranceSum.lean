/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CycleSum
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Process.HittingTime.Basic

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
entrance sum `g y = ∫ w, entranceSum x h w ∂ℙ_y`. If `x` is recurrent and `h`, strongly measurable
with values in a Banach space, is integrable for the cycle occupation measure `λ_x` of `x`, then at
every state `y` reachable from `x`

```text
g y - ∫ z, g z ∂(κ y) = h y             for y ≠ x,
g x - ∫ z, g z ∂(κ x) = h x - ∫ h ∂λ_x.
```

So `g` solves the Poisson equation `g - P g = h` as soon as `∫ h ∂λ_x = 0`.

All integrability here comes from the integrability of `h` for `λ_x`. That gives a finite expected
cycle sum of `‖h‖` from `x`. If this expectation is finite from `y`, then it is finite from
`κ y`-almost every state, by the first-step inequality, so by induction on the number of steps it is
finite from every state reachable from `x`.

## Main definitions

* `TauCeti.Probability.entranceSum`: the sum of a function along a path before its first entrance
  to a state.

## Main statements

* `TauCeti.Probability.cycleSum_eq_add_entranceSum_shift`: on a path that returns to `x`, the cycle
  sum is `h (w 0)` plus the entrance sum of the shifted path.
* `ProbabilityTheory.Kernel.integrable_cycleSum_of_reaches` and
  `ProbabilityTheory.Kernel.integrable_entranceSum_of_reaches`: for `h` strongly measurable and
  integrable for the cycle occupation measure of `x`, cycle sums and entrance sums are integrable
  from every state reachable from `x`.
* `ProbabilityTheory.Kernel.integrable_integral_entranceSum_of_reaches`: at such a state `y`, the
  expected entrance sum is integrable for `κ y`.
* `ProbabilityTheory.Kernel.IsRecurrent.integral_entranceSum_sub_integral`: the first-step equation.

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
    le_antisymm (Function.hittingAfter_le_iff.mpr ⟨0, by simp, h0⟩)
      (Function.start_le_hittingAfter _ _ _)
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

/-- If a function with values in `[0, ∞]` has finite integral for the cycle occupation measure of
`x`, its expected cycle sum is finite from every state reachable from `x`. -/
theorem lintegral_cycleSum_lt_top_of_reaches {h : α → ℝ≥0∞} (hh : Measurable h)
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

section Integrable

variable [NormedAddCommGroup E] {h : α → E}

/-- For `h` strongly measurable and integrable for the cycle occupation measure of `x`, the cycle
sum of `h` is integrable for the chain started at any state reachable from `x`. -/
theorem integrable_cycleSum_of_reaches (hm : StronglyMeasurable h)
    (hh : Integrable h (κ.cycleOccupation x)) (hxy : κ.Reaches x y) :
    Integrable (cycleSum x h) (markovChainLaw (Measure.dirac y) κ) :=
  ⟨(stronglyMeasurable_cycleSum x hm).aestronglyMeasurable,
    (lintegral_mono fun w => eNorm_cycleSum_le x h w).trans_lt
      (lintegral_cycleSum_lt_top_of_reaches hm.eNorm hh.2.ne hxy)⟩

/-- For `h` strongly measurable and integrable for the cycle occupation measure of `x`, the entrance
sum of `h` is integrable for the chain started at any state reachable from `x`. -/
theorem integrable_entranceSum_of_reaches (hm : StronglyMeasurable h)
    (hh : Integrable h (κ.cycleOccupation x)) (hxy : κ.Reaches x y) :
    Integrable (entranceSum x h) (markovChainLaw (Measure.dirac y) κ) := by
  rw [entranceSum_eq_indicator_cycleSum]
  exact (integrable_cycleSum_of_reaches hm hh hxy).indicator
    ((measurableSet_singleton x).compl.preimage (measurable_pi_apply 0))

/-- The entrance sum along the path seen from time one is integrable from any state reachable
from `x`. -/
private theorem integrable_entranceSum_comp_shift (hm : StronglyMeasurable h)
    (hh : Integrable h (κ.cycleOccupation x)) (hxy : κ.Reaches x y) :
    Integrable (fun w => entranceSum x h (shift α w)) (markovChainLaw (Measure.dirac y) κ) :=
  ⟨((stronglyMeasurable_entranceSum x hm).comp_measurable measurable_shift).aestronglyMeasurable,
    (lintegral_mono fun w => (eNorm_entranceSum_le x h _).trans
      (entranceSum_shift_le_cycleSum x _ w)).trans_lt
        (lintegral_cycleSum_lt_top_of_reaches hm.eNorm hh.2.ne hxy)⟩

omit [MeasurableSingletonClass α] in
/-- The law of the path seen from time one is the path-law kernel composed with the first step. -/
private theorem map_shift_eq_comp (κ : Kernel α α) [IsMarkovKernel κ] (y : α) :
    (markovChainLaw (Measure.dirac y) κ).map (shift α) = (κ.markovChainKernel ∘ₖ κ) y := by
  simpa [Kernel.comp_apply] using markovChainLaw_dirac_map_shift_iterate κ 1 y

private theorem integrable_entranceSum_comp (hm : StronglyMeasurable h)
    (hh : Integrable h (κ.cycleOccupation x)) (hxy : κ.Reaches x y) :
    Integrable (entranceSum x h) ((κ.markovChainKernel ∘ₖ κ) y) := by
  rw [← map_shift_eq_comp, integrable_map_measure
    (stronglyMeasurable_entranceSum x hm).aestronglyMeasurable measurable_shift.aemeasurable]
  exact integrable_entranceSum_comp_shift hm hh hxy

variable [NormedSpace ℝ E]

/-- For `h` strongly measurable and integrable for the cycle occupation measure of `x`, the expected
entrance sum of `h`, as a function of the starting state, is integrable for `κ y` at any state `y`
reachable from `x`. -/
theorem integrable_integral_entranceSum_of_reaches (hm : StronglyMeasurable h)
    (hh : Integrable h (κ.cycleOccupation x)) (hxy : κ.Reaches x y) :
    Integrable (fun z => ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac z) κ) (κ y) := by
  simpa only [markovChainKernel_apply] using (integrable_entranceSum_comp hm hh hxy).integral_comp

/-- **First-step analysis of the cycle sum.** Let `x` be recurrent and `h` strongly measurable
and integrable for the cycle occupation measure of `x`. From a state `y` reachable from `x`, the
expected cycle sum is `h y` plus the expected entrance sum averaged over the first step. -/
theorem IsRecurrent.integral_cycleSum_eq_add_integral [CompleteSpace E] (hx : κ.IsRecurrent x)
    (hm : StronglyMeasurable h) (hh : Integrable h (κ.cycleOccupation x)) (hxy : κ.Reaches x y) :
    ∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac y) κ =
      h y + ∫ z, ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac z) κ ∂κ y := by
  have hret : ∀ᵐ w ∂markovChainLaw (Measure.dirac y) κ, Function.hittingAfter w {x} 1 ≠ ⊤ := by
    rcases eq_or_ne y x with rfl | hyx
    · exact hx.ae_hittingAfter_one_ne_top
    · filter_upwards [hx.ae_hittingAfter_ne_top_of_reaches hxy,
        markovChainLaw_dirac_ae_apply_zero κ y] with w hw h0
      rwa [hittingAfter_succ_of_notMem (u := fun n (w : ℕ → α) => w n) (s := {x}) (m := 0)
        (h0.trans_ne hyx)]
  calc ∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac y) κ
      = ∫ w, h y + entranceSum x h (shift α w) ∂markovChainLaw (Measure.dirac y) κ := by
        refine integral_congr_ae ?_
        filter_upwards [hret, markovChainLaw_dirac_ae_apply_zero κ y] with w hw h0
        rw [cycleSum_eq_add_entranceSum_shift hw, h0]
    _ = h y + ∫ w, entranceSum x h w ∂(κ.markovChainKernel ∘ₖ κ) y := by
        rw [integral_add (integrable_const _) (integrable_entranceSum_comp_shift hm hh hxy),
          ← map_shift_eq_comp, integral_map measurable_shift.aemeasurable
            (stronglyMeasurable_entranceSum x hm).aestronglyMeasurable]
        simp
    _ = _ := by
        rw [Kernel.integral_comp (integrable_entranceSum_comp hm hh hxy)]
        simp only [markovChainKernel_apply]

/-- **The first-step equation of the expected entrance sum.** Let `x` be recurrent, let `h` be
strongly measurable and integrable for the cycle occupation measure `λ_x` of `x`, and let `g y` be
the expected entrance sum of `h` to `x` from `y`. At every state `y` reachable from `x`,
`g y - ∫ g ∂(κ y)` is `h y`, except that at `y = x` it is `h x - ∫ h ∂λ_x`. -/
theorem IsRecurrent.integral_entranceSum_sub_integral [CompleteSpace E] (hx : κ.IsRecurrent x)
    (hm : StronglyMeasurable h) (hh : Integrable h (κ.cycleOccupation x)) (hxy : κ.Reaches x y) :
    ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac y) κ -
        ∫ z, ∫ w, entranceSum x h w ∂markovChainLaw (Measure.dirac z) κ ∂κ y =
      h y - ({x} : Set α).indicator (fun _ => ∫ z, h z ∂κ.cycleOccupation x) y := by
  have hstep := hx.integral_cycleSum_eq_add_integral hm hh hxy
  rcases eq_or_ne y x with rfl | hyx
  · rw [hx.integral_cycleSum hh] at hstep
    rw [integral_congr_ae (entranceSum_ae_eq_zero κ y h), Set.indicator_of_mem rfl, hstep]
    simp
  · rw [integral_congr_ae (entranceSum_ae_eq_cycleSum κ hyx h), hstep,
      Set.indicator_of_notMem (by simpa using hyx)]
    simp

end Integrable

end ProbabilityTheory.Kernel
