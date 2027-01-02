/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Analysis.Normed.Ring.WithTop
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.GeneratingFunction.WithTop

/-!
# Generating functions of the hitting times of a Markov chain

For a Markov kernel `κ`, an initial law `ν` and a measurable set `A` of states, let `τ_A` be the
first time, counting time zero, at which the chain is in `A`. Its generating function is
`E_ν [s ^ τ_A; τ_A < ∞]`, the mean of `s ^ τ_A` over the paths that enter `A`
(`ProbabilityTheory.Kernel.hittingPGF`). The paths that never enter `A` count as `0`, which is the
value of `s ^ ∞` for `|s| < 1`.

Let `|s| ≤ 1`. As a function of the starting state the generating function is `1` on `A`, and off
`A` it is `s` times its average over the first step. For `|s| < 1` it is the only bounded measurable
function with these two properties (`ProbabilityTheory.Kernel.eq_hittingPGF_dirac`): the difference
of two such functions is multiplied by at most `|s|` at every step. So the generating function of a
hitting time is computed by solving a linear system, and no finiteness of `τ_A` has to be known
beforehand.

The generating function determines the law of `τ_A`. If it is that of a probability measure `ρ` on
`ℕ` for `|s| < 1`, then `τ_A` is almost surely finite and has law `ρ`
(`ProbabilityTheory.Kernel.map_hittingAfter_eq_map_natCast_iff`); in that case the two generating
functions agree at every real `s` (`ProbabilityTheory.Kernel.hittingPGF_eq_pgf`).

## Main definitions

* `ProbabilityTheory.Kernel.hittingPGF`: the generating function of a hitting time.

## Main results

* `ProbabilityTheory.Kernel.hittingPGF_eq_integral_map`: the generating function as an integral over
  the law of the hitting time.
* `ProbabilityTheory.Kernel.hittingPGF_one`: its value at `1`, the probability of entering `A`.
* `ProbabilityTheory.Kernel.continuousOn_hittingPGF`: its continuity on `[-1, 1]`.
* `ProbabilityTheory.Kernel.hittingPGF_eq_integral`: for `|s| ≤ 1`, its value for an initial law is
  the mean of its values for the starting states.
* `ProbabilityTheory.Kernel.hittingPGF_dirac_of_mem`,
  `ProbabilityTheory.Kernel.hittingPGF_dirac_of_notMem`: the value on `A` and, for `|s| ≤ 1`, the
  first-step equation off `A`.
* `ProbabilityTheory.Kernel.eq_hittingPGF_dirac`: for `|s| < 1` the bounded solution of these
  equations is unique.
* `ProbabilityTheory.Kernel.hittingPGF_eq_pgf`,
  `ProbabilityTheory.Kernel.map_hittingAfter_eq_map_natCast_iff`: identification of the law of a
  hitting time by its generating function.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.4, Example 1.4.3.
* W. Feller, *An introduction to probability theory and its applications*, vol. 1, third edition,
  Wiley, 1968, Chapter XI.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- **The generating function of a hitting time**: the mean `E_ν [s ^ τ_A; τ_A < ∞]` of `s ^ τ_A`
over the paths that enter `A`, where `τ_A` is the first entrance time of `A`, counting time zero,
for the Markov chain with initial law `ν` and transition kernel `κ`. -/
noncomputable def hittingPGF (ν : Measure S) (A : Set S) (s : ℝ) : ℝ :=
  ∫ ω, ((Function.hittingAfter ω A 0).map (s ^ ·)).untopD 0
    ∂markovChainLaw ν κ

theorem hittingPGF_def (ν : Measure S) (A : Set S) (s : ℝ) :
    κ.hittingPGF ν A s =
      ∫ ω, ((Function.hittingAfter ω A 0).map (s ^ ·)).untopD 0
        ∂markovChainLaw ν κ :=
  (rfl)

variable {κ} {A : Set S} {s : ℝ}

/-- The generating function of a hitting time, as an integral over its law. In particular it
depends only on the law of the hitting time. -/
theorem hittingPGF_eq_integral_map (hA : MeasurableSet A) (ν : Measure S) (s : ℝ) :
    κ.hittingPGF ν A s =
      ∫ t, (t.map (s ^ ·)).untopD 0 ∂(markovChainLaw ν κ).map (Function.hittingAfter · A 0) := by
  rw [hittingPGF_def, integral_map (measurable_hittingAfter_coord hA 0).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]

/-- At `s = 1` the generating function of the hitting time of `A` is the probability that the chain
ever enters `A`. -/
@[simp]
theorem hittingPGF_one (hA : MeasurableSet A) (ν : Measure S) :
    κ.hittingPGF ν A 1 =
      (markovChainLaw ν κ).real {ω | Function.hittingAfter ω A 0 ≠ ⊤} := by
  rw [hittingPGF_def, ← integral_indicator_one (measurableSet_hittingAfter_coord_ne_top hA 0)]
  congr with ω
  cases h : Function.hittingAfter ω A 0 <;> simp [h]

/-- The generating function of a hitting time is at most `1` in absolute value on `[-1, 1]`. -/
theorem abs_hittingPGF_le_one (ν : Measure S) [IsProbabilityMeasure ν] (A : Set S)
    (hs : |s| ≤ 1) : |κ.hittingPGF ν A s| ≤ 1 := by
  rw [← Real.norm_eq_abs] at hs
  simpa [hittingPGF_def] using
    norm_integral_le_of_norm_le_const (μ := markovChainLaw ν κ)
      (.of_forall fun ω ↦ WithTop.norm_untopD_map_pow_le_one hs (Function.hittingAfter ω A 0))

/-- The generating function of a hitting time is continuous on `[-1, 1]`. -/
theorem continuousOn_hittingPGF (hA : MeasurableSet A) (ν : Measure S) [IsFiniteMeasure ν] :
    ContinuousOn (κ.hittingPGF ν A) (Set.Icc (-1) 1) := by
  have h : κ.hittingPGF ν A = fun s ↦ ∫ ω, ((Function.hittingAfter ω A 0).map (s ^ ·)).untopD 0
      ∂markovChainLaw ν κ := funext (hittingPGF_def κ ν A)
  rw [h]
  refine continuousOn_of_dominated (bound := fun _ ↦ 1)
    (fun s _ ↦ (measurable_untopD_map_hittingAfter_coord hA 0 (s ^ ·) 0).aestronglyMeasurable)
    (fun s hs ↦ .of_forall fun ω ↦ WithTop.norm_untopD_map_pow_le_one (abs_le.2 hs) _)
    (integrable_const 1) (.of_forall fun ω ↦ ?_)
  cases Function.hittingAfter ω A 0 with
  | top => simpa using continuousOn_const
  | coe k => simpa only [WithTop.map_coe, WithTop.untopD_coe] using (continuous_pow k).continuousOn

/-- The generating function of a hitting time depends measurably on the starting state. -/
theorem measurable_hittingPGF_dirac (hA : MeasurableSet A) (s : ℝ) :
    Measurable fun x ↦ κ.hittingPGF (Measure.dirac x) A s := by
  simp_rw [hittingPGF_def, ← markovChainKernel_apply]
  exact (measurable_untopD_map_hittingAfter_coord hA 0 (s ^ ·) 0).stronglyMeasurable
    |>.integral_kernel.measurable

/-- For `|s| ≤ 1` the generating function of a hitting time for the initial law `ν` is the mean over
`ν` of its values for the starting states. -/
theorem hittingPGF_eq_integral (hA : MeasurableSet A) (ν : Measure S) [IsFiniteMeasure ν]
    (hs : |s| ≤ 1) :
    κ.hittingPGF ν A s = ∫ x, κ.hittingPGF (Measure.dirac x) A s ∂ν := by
  have h := integrable_untopD_map_pow_hittingAfter_coord hA 0
    (by rwa [Real.norm_eq_abs] : ‖s‖ ≤ 1) (markovChainLaw ν κ)
  simp_rw [hittingPGF_def, ← markovChainKernel_apply]
  rw [Measure.markovChainLaw_eq_comp] at h ⊢
  exact Measure.integral_bind κ.markovChainKernel.aemeasurable h

/-- Started in `A`, the chain enters `A` at time zero, so the generating function is `1`. -/
@[simp]
theorem hittingPGF_dirac_of_mem (hA : MeasurableSet A) {x : S} (hx : x ∈ A) (s : ℝ) :
    κ.hittingPGF (Measure.dirac x) A s = 1 := by
  rw [hittingPGF_def]
  refine integral_eq_const ?_
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω
  rw [Function.hittingAfter_eq_start (hω.2 hx), WithTop.map_coe, WithTop.untopD_coe, pow_zero]

/-- **First-step analysis of the generating function of a hitting time.** Started outside `A`, the
chain enters `A` one step later than from the state it moves to first, so for `|s| ≤ 1` the
generating function is `s` times its average over the first step. -/
theorem hittingPGF_dirac_of_notMem (hA : MeasurableSet A) {x : S} (hx : x ∉ A) (hs : |s| ≤ 1) :
    κ.hittingPGF (Measure.dirac x) A s =
      s * ∫ y, κ.hittingPGF (Measure.dirac y) A s ∂κ x := by
  have hadd (t : WithTop ℕ) : ((t + 1).map (s ^ ·)).untopD 0 =
      s * (t.map (s ^ ·)).untopD 0 := by
    induction t using WithTop.recTopCoe with
    | top => simp
    | coe k =>
      rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.map_coe, WithTop.map_coe,
        WithTop.untopD_coe, WithTop.untopD_coe, pow_succ']
  have hstep := integral_markovChainLaw_dirac_comp_shift_iterate (κ := κ) 1 x
    (integrable_untopD_map_pow_hittingAfter_coord hA 0 (by rwa [Real.norm_eq_abs] : ‖s‖ ≤ 1) _)
  rw [pow_one, Function.iterate_one] at hstep
  simp_rw [hittingPGF_def]
  rw [← hstep, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω
  rw [← hadd, ← hittingAfter_coord_succ A 0,
    ← hittingAfter_succ_of_notMem (u := fun n (ω : ℕ → S) ↦ ω n) ((not_congr hω).2 hx)]

/-- **Uniqueness for the first-step equations.** For `|s| < 1`, a bounded measurable function that
is `1` on `A` and off `A` equals `s` times its average over one step of the chain is the
generating function of the hitting time of `A`, as a function of the starting state. -/
theorem eq_hittingPGF_dirac (hA : MeasurableSet A) (hs : |s| < 1) {f : S → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hfA : ∀ x ∈ A, f x = 1)
    (hstep : ∀ x ∉ A, f x = s * ∫ y, f y ∂κ x) (x : S) :
    f x = κ.hittingPGF (Measure.dirac x) A s := by
  have hg := measurable_hittingPGF_dirac (κ := κ) hA s
  have hg1 (y : S) := abs_hittingPGF_le_one (κ := κ) (Measure.dirac y) A hs.le
  -- The difference of the two functions is multiplied by at most `|s|` at every step.
  have key (n : ℕ) : ∀ x, |f x - κ.hittingPGF (Measure.dirac x) A s| ≤ (C + 1) * |s| ^ n := by
    induction n with
    | zero => exact fun x ↦ by simpa using (abs_sub _ _).trans (add_le_add (hC x) (hg1 x))
    | succ n ih =>
      intro x
      by_cases hx : x ∈ A
      · have := (abs_nonneg _).trans (hC x)
        rw [hfA x hx, hittingPGF_dirac_of_mem hA hx, sub_self, abs_zero]
        positivity
      · rw [hstep x hx, hittingPGF_dirac_of_notMem hA hx hs.le, ← mul_sub,
          ← integral_sub (.of_bound hf.aestronglyMeasurable C (.of_forall hC))
            (.of_bound hg.aestronglyMeasurable 1 (.of_forall hg1)), abs_mul, pow_succ',
          mul_left_comm]
        gcongr
        simpa using norm_integral_le_of_norm_le_const (μ := κ x)
          (f := fun y ↦ f y - κ.hittingPGF (Measure.dirac y) A s) (.of_forall ih)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (C + 1) * |s| ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg s) hs).const_mul (C + 1)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hlim fun n ↦ key n x))

/-- If the hitting time of `A` is almost surely finite with law `ρ`, a measure on `ℕ`, then its
generating function is that of `ρ`, at every real `s`. -/
theorem hittingPGF_eq_pgf (hA : MeasurableSet A) {ν : Measure S} {ρ : Measure ℕ}
    (h : (markovChainLaw ν κ).map (Function.hittingAfter · A 0) =
      ρ.map (Nat.cast : ℕ → WithTop ℕ)) (s : ℝ) :
    κ.hittingPGF ν A s = pgf id ρ s := by
  rw [hittingPGF_eq_integral_map hA, h, integral_untopD_map_pow_map_natCast]

/-- **The law of a hitting time from its generating function.** The hitting time of `A` is almost
surely finite with law `ρ`, a probability measure on `ℕ`, exactly when its generating function is
that of `ρ` on `(-1, 1)`. -/
theorem map_hittingAfter_eq_map_natCast_iff (hA : MeasurableSet A) (ν : Measure S)
    [IsProbabilityMeasure ν] (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    (markovChainLaw ν κ).map (Function.hittingAfter · A 0) =
        ρ.map (Nat.cast : ℕ → WithTop ℕ) ↔
      ∀ s : ℝ, |s| < 1 → κ.hittingPGF ν A s = pgf id ρ s := by
  rw [eq_map_natCast_iff_integral_untopD_map_pow]
  simp_rw [hittingPGF_eq_integral_map hA]

end ProbabilityTheory.Kernel
