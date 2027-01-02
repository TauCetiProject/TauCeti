/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import TauCeti.Probability.Process.StoppedValue.Limit
public import TauCeti.Probability.Process.StopIndicator
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.Convergence.OptionalSampling
import TauCeti.Probability.Martingale.MaximalInequality.Lp
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.Stopping
import TauCeti.Topology.Order.Cadlag

/-!
# Square-integrable martingales

A square-integrable martingale is a martingale with càdlàg paths whose values are bounded in `L²`:
`sup_t ‖X_t‖_{L²} < ∞`. The martingales of this kind with values in a Hilbert space, taken up to
indistinguishability, form the Hilbert space on which the `L²` theory of stochastic integration is
built. This file defines the predicate for a general time index and values in a real normed space,
and proves its basic properties. The paths are required to be càdlàg for every `ω`, not only almost
surely.

## Main declarations

* `TauCeti.IsSquareIntegrable X ℱ μ`: `X` is a martingale for `ℱ` and `μ`, with càdlàg paths and
  bounded in `L²`.
* Algebra: `IsSquareIntegrable.add`, `.sub`, `.neg`, `.const_smul`, subtraction of the initial
  value `IsSquareIntegrable.sub_bot`, the zero process
  `MeasureTheory.Filtration.isSquareIntegrable_zero`, constants
  `MeasureTheory.Filtration.isSquareIntegrable_const` and
  `MeasureTheory.StronglyMeasurable.isSquareIntegrable_const_fun`, and images by continuous linear
  maps `IsSquareIntegrable.continuousLinearMap_comp`.
* Values: `IsSquareIntegrable.memLp_two`, `IsSquareIntegrable.uniformIntegrable`, and the
  submartingale `‖X‖²` (`IsSquareIntegrable.submartingale_sq_norm`).
* For a finite measure and a second-countable linearly ordered time set with its order topology,
  Doob's `L²` inequality `E[sup_t ‖X_t‖²] ≤ 4 sup_t E[‖X_t‖²]`
  (`IsSquareIntegrable.lintegral_iSup_eNorm_sq_le`), whose left side is finite
  (`IsSquareIntegrable.lintegral_iSup_eNorm_sq_lt_top`), so that almost every path is bounded
  (`IsSquareIntegrable.ae_iSup_eNorm_lt_top`). Random variables bounded by this supremum are in `L²`
  (`IsSquareIntegrable.memLp_two_of_eNorm_le`), in particular the value of the martingale at a
  stopping time, on the event that it is finite
  (`IsSquareIntegrable.memLp_two_indicator_stoppedValue`).
* Stopping, under the same assumptions: for a stopping time `τ`, possibly infinite, the stopped
  process `X^τ` is a square-integrable martingale (`IsSquareIntegrable.stoppedProcess`) with
  `‖X^τ_t‖_{L²} ≤ ‖X_t‖_{L²}` (`IsSquareIntegrable.eLpNorm_stoppedProcess_le`). If time has a least
  element, it is enough that the measure is σ-finite on the filtration
  (`IsSquareIntegrable.stoppedProcess_of_sigmaFiniteFiltration`), and then being a square-integrable
  martingale is a stable property (`MeasureTheory.Filtration.isStable_isSquareIntegrable`).
* Terminal value `X_∞ = ℱ.limitProcess X μ`, if moreover the values are in a space with the
  Radon–Nikodým property, such as a Hilbert space: `X_∞` is in `L²` and
  `sup_t ‖X_t‖_{L²} = ‖X_∞‖_{L²}` (`IsSquareIntegrable.memLp_limitProcess`,
  `IsSquareIntegrable.iSup_eLpNorm_eq_eLpNorm_limitProcess`); `X_τ = E[X_∞ | ℱ_τ]` is in `L²` for
  every stopping time `τ`, with `X_τ = X_∞` on `{τ = ⊤}`
  (`IsSquareIntegrable.condExp_limitProcess_ae_eq_stoppedValue'`,
  `IsSquareIntegrable.memLp_two_stoppedValue'`), and it is the terminal value of `X^τ`
  (`IsSquareIntegrable.limitProcess_stoppedProcess`), and that of `1_{τ > ⊥} X^τ` is
  `1_{τ > ⊥} X_τ` (`IsSquareIntegrable.limitProcess_stopIndicator`).
* Constructions: a strongly adapted càdlàg version of `t ↦ E[ξ | ℱ_t]` with `ξ ∈ L²`
  (`MeasureTheory.StronglyAdapted.isSquareIntegrable_of_ae_eq_condExp`), and a càdlàg martingale
  stopped at a fixed time at which its value is in `L²`
  (`MeasureTheory.Martingale.isSquareIntegrable_const_min`), or restricted to its increments on
  `(s, t] × A` for an event `A` known at time `s`
  (`MeasureTheory.Martingale.isSquareIntegrable_indicator_min_sub_min`). When the index has a last
  time, a càdlàg martingale is square integrable exactly when its last value is in `L²`
  (`MeasureTheory.Martingale.isSquareIntegrable_iff_memLp_two_apply_top`).

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§16–17.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

The definition of `IsSquareIntegrable`, and the statements about terminal values and stopping (with
different proofs), are those of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/SquareIntegrable.lean` by Rémy Degenne, with code by Etienne
Marion and Yongxi Lin. The statements of `memLp_two_of_eNorm_le` and
`memLp_two_indicator_stoppedValue` are adapted from file
`BrownianMotion/MartingaleStructure/PredictableJump.lean` by Rémy Degenne, at the same commit.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace TauCeti

variable {ι Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

section Preorder

variable [Preorder ι] [TopologicalSpace ι] {ℱ : Filtration ι mΩ} {X Y : ι → Ω → E}

/-- A square-integrable martingale: a martingale with càdlàg paths (for every `ω`) which is bounded
in `L²`. -/
structure IsSquareIntegrable (X : ι → Ω → E) (ℱ : Filtration ι mΩ) (μ : Measure Ω) : Prop where
  /-- The process is a martingale. -/
  martingale : Martingale X ℱ μ
  /-- Every path is right-continuous with left limits. -/
  isCadlag : ∀ ω, IsCadlag (X · ω)
  /-- The values are bounded in `L²`. -/
  iSup_eLpNorm_lt_top : ⨆ t, eLpNorm (X t) 2 μ < ∞

/-- A martingale with càdlàg paths whose `L²` seminorms are bounded by a finite constant is
square integrable. -/
theorem _root_.MeasureTheory.Martingale.isSquareIntegrable_of_eLpNorm_le (hX : Martingale X ℱ μ)
    (hc : ∀ ω, IsCadlag (X · ω)) {C : ℝ≥0∞} (hC : C ≠ ∞) (hle : ∀ t, eLpNorm (X t) 2 μ ≤ C) :
    IsSquareIntegrable X ℱ μ :=
  ⟨hX, hc, (iSup_le hle).trans_lt hC.lt_top⟩

/-- The zero process is a square-integrable martingale. -/
@[simp]
theorem _root_.MeasureTheory.Filtration.isSquareIntegrable_zero (ℱ : Filtration ι mΩ)
    (μ : Measure Ω) : IsSquareIntegrable (0 : ι → Ω → E) ℱ μ :=
  (martingale_zero E ℱ μ).isSquareIntegrable_of_eLpNorm_le (fun _ ↦ .const) ENNReal.zero_ne_top
    fun _ ↦ by simp

/-- A process constant in time and in `ω` is a square-integrable martingale for a finite measure. -/
@[simp]
theorem _root_.MeasureTheory.Filtration.isSquareIntegrable_const (ℱ : Filtration ι mΩ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (c : E) : IsSquareIntegrable (fun _ _ ↦ c) ℱ μ :=
  (martingale_const ℱ μ c).isSquareIntegrable_of_eLpNorm_le (fun _ ↦ .const)
    (memLp_const c).eLpNorm_ne_top fun _ ↦ le_rfl

/-- For a measure which is σ-finite on the filtration, a process constant in time, equal to an
integrable random variable in `L²` which is strongly measurable for the initial σ-algebra `ℱ ⊥`, is
a square-integrable martingale. For a finite measure, integrability follows from `ξ ∈ L²`. -/
theorem _root_.MeasureTheory.StronglyMeasurable.isSquareIntegrable_const_fun [OrderBot ι]
    [SigmaFiniteFiltration μ ℱ] {ξ : Ω → E} (hξ : StronglyMeasurable[ℱ ⊥] ξ)
    (hξ1 : Integrable ξ μ) (hξ2 : MemLp ξ 2 μ) : IsSquareIntegrable (fun _ : ι ↦ ξ) ℱ μ :=
  (martingale_const_fun ℱ μ hξ hξ1).isSquareIntegrable_of_eLpNorm_le (fun _ ↦ .const)
    hξ2.eLpNorm_ne_top fun _ ↦ le_rfl

/-- A strongly adapted càdlàg version of the martingale `t ↦ E[ξ | ℱ_t]` closed by `ξ ∈ L²` is
square integrable. -/
theorem _root_.MeasureTheory.StronglyAdapted.isSquareIntegrable_of_ae_eq_condExp
    [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, IsCadlag (X · ω)) {ξ : Ω → E} (hξ : MemLp ξ 2 μ)
    (h : ∀ t, X t =ᵐ[μ] μ[ξ | ℱ t]) : IsSquareIntegrable X ℱ μ :=
  ((martingale_condExp ξ ℱ μ).congr hX fun t ↦ (h t).symm).isSquareIntegrable_of_eLpNorm_le hc
    hξ.eLpNorm_ne_top fun t ↦ by
      rw [eLpNorm_congr_ae (h t)]
      exact eLpNorm_condExp_le_eLpNorm ξ one_le_two

namespace IsSquareIntegrable

/-- The values of a square-integrable martingale are in `L²`. -/
theorem memLp_two (hX : IsSquareIntegrable X ℱ μ) (t : ι) : MemLp (X t) 2 μ :=
  memLp_iff_eLpNorm_of_ne_zero two_ne_zero |>.2 <|
    (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) t).trans_lt hX.iSup_eLpNorm_lt_top

/-- For a finite measure, a square-integrable martingale is uniformly integrable. -/
theorem uniformIntegrable [IsFiniteMeasure μ] (hX : IsSquareIntegrable X ℱ μ) :
    UniformIntegrable X 1 μ :=
  uniformIntegrable_of_eLpNorm_le ENNReal.one_lt_two hX.iSup_eLpNorm_lt_top.ne
    (le_iSup fun t ↦ eLpNorm (X t) 2 μ)

/-- A strongly adapted process with càdlàg paths which is a modification of a square-integrable
martingale is a square-integrable martingale. -/
theorem congr [CompleteSpace E] (hX : IsSquareIntegrable X ℱ μ) (hY : StronglyAdapted ℱ Y)
    (hc : ∀ ω, IsCadlag (Y · ω)) (h : ∀ t, X t =ᵐ[μ] Y t) : IsSquareIntegrable Y ℱ μ :=
  (hX.martingale.congr hY h).isSquareIntegrable_of_eLpNorm_le hc hX.iSup_eLpNorm_lt_top.ne
    fun t ↦ (eLpNorm_congr_ae (h t)).symm.trans_le (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) t)

/-- The sum of two square-integrable martingales is a square-integrable martingale. -/
theorem add [CompleteSpace E] (hX : IsSquareIntegrable X ℱ μ) (hY : IsSquareIntegrable Y ℱ μ) :
    IsSquareIntegrable (X + Y) ℱ μ :=
  (hX.martingale.add hY.martingale).isSquareIntegrable_of_eLpNorm_le
    (fun ω ↦ (hX.isCadlag ω).add (hY.isCadlag ω))
    (ENNReal.add_ne_top.2 ⟨hX.iSup_eLpNorm_lt_top.ne, hY.iSup_eLpNorm_lt_top.ne⟩)
    fun t ↦ (eLpNorm_add_le one_le_two).trans <|
      add_le_add (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) t) (le_iSup (fun t ↦ eLpNorm (Y t) 2 μ) t)

/-- A real multiple of a square-integrable martingale is a square-integrable martingale. -/
theorem const_smul [CompleteSpace E] (hX : IsSquareIntegrable X ℱ μ) (c : ℝ) :
    IsSquareIntegrable (c • X) ℱ μ :=
  (hX.martingale.smul c).isSquareIntegrable_of_eLpNorm_le (fun ω ↦ (hX.isCadlag ω).const_smul c)
    (ENNReal.mul_ne_top eNorm_ne_top hX.iSup_eLpNorm_lt_top.ne) fun t ↦
      (eLpNorm_const_smul_le (c := c) (f := X t)).trans <|
        mul_le_mul_right (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) t) _

/-- The opposite of a square-integrable martingale is a square-integrable martingale. -/
theorem neg [CompleteSpace E] (hX : IsSquareIntegrable X ℱ μ) :
    IsSquareIntegrable (-X) ℱ μ := by
  simpa using hX.const_smul (-1)

/-- The difference of two square-integrable martingales is a square-integrable martingale. -/
theorem sub [CompleteSpace E] (hX : IsSquareIntegrable X ℱ μ) (hY : IsSquareIntegrable Y ℱ μ) :
    IsSquareIntegrable (X - Y) ℱ μ := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- A square-integrable martingale minus its initial value is a square-integrable martingale. -/
theorem sub_bot [OrderBot ι] [CompleteSpace E] (hX : IsSquareIntegrable X ℱ μ) :
    IsSquareIntegrable (X - fun _ ↦ X ⊥) ℱ μ :=
  hX.martingale.sub_bot.isSquareIntegrable_of_eLpNorm_le
    (fun ω ↦ (hX.isCadlag ω).sub IsCadlag.const)
    (ENNReal.add_ne_top.2 ⟨hX.iSup_eLpNorm_lt_top.ne, hX.iSup_eLpNorm_lt_top.ne⟩) fun t ↦
      (eLpNorm_sub_le one_le_two).trans <| add_le_add
        (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) t) (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) ⊥)

/-- A continuous linear map between Banach spaces sends square-integrable martingales to
square-integrable martingales. -/
theorem continuousLinearMap_comp [CompleteSpace E] [CompleteSpace F]
    (hX : IsSquareIntegrable X ℱ μ) (L : E →L[ℝ] F) :
    IsSquareIntegrable (fun t ω ↦ L (X t ω)) ℱ μ :=
  (L.martingale_comp hX.martingale).isSquareIntegrable_of_eLpNorm_le
    (fun ω ↦ (hX.isCadlag ω).continuous_comp L.continuous)
    (ENNReal.mul_ne_top eNorm_ne_top hX.iSup_eLpNorm_lt_top.ne) fun t ↦
      L.eLpNorm_comp_le.trans <|
        mul_le_mul_right (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) t) _

/-- A square-integrable martingale multiplied by the indicator of an event known at every time is a
square-integrable martingale. -/
protected theorem indicator [CompleteSpace E] (hX : IsSquareIntegrable X ℱ μ) {A : Set Ω}
    (hA : ∀ t, MeasurableSet[ℱ t] A) : IsSquareIntegrable (fun t ↦ A.indicator (X t)) ℱ μ := by
  refine (hX.martingale.indicator hA).isSquareIntegrable_of_eLpNorm_le (fun ω ↦ ?_)
    hX.iSup_eLpNorm_lt_top.ne fun t ↦ ?_
  · by_cases hω : ω ∈ A
    · simpa only [Set.indicator_of_mem hω] using hX.isCadlag ω
    · simpa only [Set.indicator_of_notMem hω] using IsCadlag.const
  · exact (eLpNorm_indicator_le _ (ℱ.le t _ (hA t)).nullMeasurableSet).trans
      (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) t)

/-- The squared norm of a square-integrable martingale is a submartingale. -/
theorem submartingale_sq_norm [CompleteSpace E] (hX : IsSquareIntegrable X ℱ μ) :
    Submartingale (fun t ω ↦ ‖X t ω‖ ^ 2) ℱ μ := by
  simpa only [Real.rpow_two] using hX.martingale.norm_rpow one_le_two fun t ↦ by
    simpa only [Real.rpow_two] using (hX.memLp_two t).integrable_norm_pow two_ne_zero

end IsSquareIntegrable

/-- When the index has a last time, a martingale with càdlàg paths is square integrable if and only
if its last value is in `L²`. -/
theorem _root_.MeasureTheory.Martingale.isSquareIntegrable_iff_memLp_two_apply_top [OrderTop ι]
    [CompleteSpace E] (hX : Martingale X ℱ μ) (hc : ∀ ω, IsCadlag (X · ω)) :
    IsSquareIntegrable X ℱ μ ↔ MemLp (X ⊤) 2 μ :=
  ⟨fun h ↦ h.memLp_two ⊤, fun h ↦ hX.isSquareIntegrable_of_eLpNorm_le hc h.eLpNorm_ne_top
    fun _ ↦ hX.eLpNorm_monotone one_le_two le_top⟩

end Preorder

section LinearOrder

variable [LinearOrder ι] [TopologicalSpace ι] {ℱ : Filtration ι mΩ} {X : ι → Ω → E}
  {τ : Ω → WithTop ι}

/-- A martingale with càdlàg paths, stopped at a fixed time `T` at which its value is in `L²`, is a
square-integrable martingale. -/
theorem _root_.MeasureTheory.Martingale.isSquareIntegrable_const_min [OrderClosedTopology ι]
    [CompleteSpace E] (hX : Martingale X ℱ μ)
    (hc : ∀ ω, IsCadlag (X · ω)) {T : ι} (hT : MemLp (X T) 2 μ) :
    IsSquareIntegrable (fun t ↦ X (min T t)) ℱ μ :=
  (hX.const_min T).isSquareIntegrable_of_eLpNorm_le
    (fun ω ↦ by simpa only [min_comm] using (hc ω).comp_min_const T) hT.eLpNorm_ne_top
    fun _ ↦ hX.eLpNorm_monotone one_le_two (min_le_left _ _)

/-- For a martingale `X` with càdlàg paths, `s ≤ t` and an event `A` known at time `s` such that
`1_A (X t - X s)` is in `L²`, the process `r ↦ 1_A (X (t ∧ r) - X (s ∧ r))`, which follows the
increments of `X` on `(s, t] × A`, is a square-integrable martingale. The values of `X` need not be
in `L²`. -/
theorem _root_.MeasureTheory.Martingale.isSquareIntegrable_indicator_min_sub_min
    [OrderClosedTopology ι] [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] (hX : Martingale X ℱ μ)
    (hc : ∀ ω, IsCadlag (X · ω)) {s t : ι} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) (hXA : MemLp (A.indicator (X t - X s)) 2 μ) :
    IsSquareIntegrable (fun r ↦ A.indicator (X (min t r) - X (min s r))) ℱ μ := by
  -- The process vanishes until time `s`, from which on `A` is known.
  have h0 {r : ι} (hr : r ≤ s) : A.indicator (X (min t r) - X (min s r)) = 0 := by
    simp [min_eq_right hr, min_eq_right (hr.trans hst)]
  refine StronglyAdapted.isSquareIntegrable_of_ae_eq_condExp (fun r ↦ ?_)
    (fun ω ↦ isCadlag_indicator fun _ ↦ ?_) hXA fun r ↦ ?_
  · rcases le_total r s with hr | hr
    · simpa only [h0 hr] using stronglyMeasurable_zero
    · exact (((hX.const_min t).stronglyMeasurable r).sub
        ((hX.const_min s).stronglyMeasurable r)).indicator (ℱ.mono hr A hA)
  · simpa only [Pi.sub_def, min_comm] using
      ((hc ω).comp_min_const t).sub ((hc ω).comp_min_const s)
  · refine Eq.eventuallyEq ?_ |>.trans (hX.condExp_indicator_sub hst hA r).symm
    rcases le_total r s with hr | hr
    · rw [h0 hr, max_eq_left ((min_le_right t r).trans hr), sub_self, Set.indicator_zero']
    · rw [max_eq_right (le_min hst hr), min_eq_left hr]

namespace IsSquareIntegrable

variable [OrderTopology ι] [SecondCountableTopology ι] [IsFiniteMeasure μ] [CompleteSpace E]

/-- **Doob's `L²` inequality** for a square-integrable martingale:
`E[sup_t ‖X_t‖²] ≤ 4 sup_t E[‖X_t‖²]`, the suprema being over all times. The times form a
second-countable linear order with its order topology, and the measure is finite. -/
theorem lintegral_iSup_eNorm_sq_le (hX : IsSquareIntegrable X ℱ μ) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ 2 ∂μ ≤ 4 * ⨆ t, ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂μ := by
  have hconst : ENNReal.ofReal (2 / (2 - 1)) ^ (2 : ℝ) = 4 := by norm_num
  simpa only [hconst, ENNReal.rpow_two] using hX.martingale.lintegral_iSup_eNorm_rpow_le_iSup
    (ae_of_all _ fun ω ↦ (hX.isCadlag ω).isRightContinuous) one_lt_two

/-- The squared supremum over all times of the norm of a square-integrable martingale has finite
integral, for a finite measure and times in a second-countable linear order with its order
topology. -/
theorem lintegral_iSup_eNorm_sq_lt_top (hX : IsSquareIntegrable X ℱ μ) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ 2 ∂μ < ∞ := by
  refine hX.lintegral_iSup_eNorm_sq_le.trans_lt (ENNReal.mul_lt_top (by simp) ?_)
  refine (iSup_le fun t ↦ ?_).trans_lt (ENNReal.pow_lt_top (n := 2) hX.iSup_eLpNorm_lt_top)
  rw [lintegral_enorm_pow_eq_eLpNorm_pow two_ne_zero (hX.memLp_two t).aestronglyMeasurable]
  exact pow_le_pow_left (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) t) 2

/-- Almost every path of a square-integrable martingale is bounded, for a finite measure and times
in a second-countable linear order with its order topology. -/
theorem ae_iSup_eNorm_lt_top (hX : IsSquareIntegrable X ℱ μ) :
    ∀ᵐ ω ∂μ, ⨆ t, ‖X t ω‖ₑ < ∞ := by
  have hmeas := hX.martingale.aemeasurable_iSup_eNorm_of_isRightContinuous
    (ae_of_all _ fun ω ↦ (hX.isCadlag ω).isRightContinuous)
  filter_upwards [ae_lt_top' (hmeas.pow_const 2) hX.lintegral_iSup_eNorm_sq_lt_top.ne] with ω hω
  exact (ENNReal.pow_lt_top_iff.1 hω).resolve_right two_ne_zero

/-- A random variable bounded by the supremum over all times of the norm of a square-integrable
martingale is in `L²`. -/
theorem memLp_two_of_eNorm_le {G : Type*} [NormedAddCommGroup G] (hX : IsSquareIntegrable X ℱ μ)
    {f : Ω → G} (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ ω ∂μ, ‖f ω‖ₑ ≤ ⨆ t, ‖X t ω‖ₑ) :
    MemLp f 2 μ := by
  refine hf.memLp_two_iff_lintegral_enorm_sq_lt_top.2
    ((lintegral_mono_ae ?_).trans_lt hX.lintegral_iSup_eNorm_sq_lt_top)
  filter_upwards [h] with ω hω using pow_le_pow_left hω 2

/-! ### Stopping -/

omit [IsFiniteMeasure μ] [CompleteSpace E] in
/-- A square-integrable martingale is strongly progressive, since all its paths are
right-continuous. The time set is a second-countable linear order with its order topology. -/
theorem isStronglyProgressive [MeasurableSpace ι] [OpensMeasurableSpace ι]
    (hX : IsSquareIntegrable X ℱ μ) : IsStronglyProgressive ℱ X :=
  hX.martingale.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (hX.isCadlag ω).isRightContinuous

/-- The value of a square-integrable martingale at a stopping time `S`, on `{S < ∞}`, is in `L²`.
The time `S` may be unbounded. -/
theorem memLp_two_indicator_stoppedValue [Nonempty ι] {S : Ω → WithTop ι}
    (hX : IsSquareIntegrable X ℱ μ) (hS : IsStoppingTime ℱ S) :
    MemLp ({ω | S ω < ⊤}.indicator (stoppedValue X S)) 2 μ := by
  borelize ι
  refine hX.memLp_two_of_eNorm_le
    (((hX.isStronglyProgressive.stronglyMeasurable_stoppedValue hS).indicator
      hS.measurableSet_lt_top).mono hS.measurableSpace_le).aestronglyMeasurable
    (.of_forall fun ω ↦ (eNorm_indicator_le_eNorm_self _ _).trans ?_)
  exact le_iSup (fun t ↦ ‖X t ω‖ₑ) _

/-- Stopping a square-integrable martingale does not increase its `L²` seminorm at any time, for a
finite measure and times in a second-countable linear order with its order topology. -/
theorem eLpNorm_stoppedProcess_le [Nonempty ι] (hX : IsSquareIntegrable X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) (t : ι) :
    eLpNorm (stoppedProcess X τ t) 2 μ ≤ eLpNorm (X t) 2 μ :=
  hX.martingale.eLpNorm_stoppedProcess_le
    (ae_of_all _ fun ω ↦ (hX.isCadlag ω).isRightContinuous) hτ one_le_two t

/-- A square-integrable martingale stopped at a stopping time, possibly infinite, is a
square-integrable martingale, for a finite measure and times in a second-countable linear order with
its order topology. -/
protected theorem stoppedProcess [Nonempty ι] (hX : IsSquareIntegrable X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) : IsSquareIntegrable (stoppedProcess X τ) ℱ μ := by
  borelize ι
  exact (hX.martingale.stoppedProcess hX.isStronglyProgressive
    (ae_of_all _ fun ω ↦ (hX.isCadlag ω).isRightContinuous) hτ).isSquareIntegrable_of_eLpNorm_le
      (fun ω ↦ (hX.isCadlag ω).stoppedProcess) hX.iSup_eLpNorm_lt_top.ne
      fun t ↦ (hX.eLpNorm_stoppedProcess_le hτ t).trans (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) t)

omit [IsFiniteMeasure μ] in
/-- A square-integrable martingale stopped at a stopping time, possibly infinite, is a
square-integrable martingale, for a measure which is σ-finite on the filtration and times in a
second-countable linear order with a least element and its order topology. For a finite measure,
`TauCeti.IsSquareIntegrable.stoppedProcess` does not need a least element. -/
theorem stoppedProcess_of_sigmaFiniteFiltration [OrderBot ι] [SigmaFiniteFiltration μ ℱ]
    (hX : IsSquareIntegrable X ℱ μ) (hτ : IsStoppingTime ℱ τ) :
    IsSquareIntegrable (stoppedProcess X τ) ℱ μ := by
  borelize ι
  have hc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω) :=
    ae_of_all _ fun ω ↦ (hX.isCadlag ω).isRightContinuous
  exact (hX.martingale.stoppedProcess_of_sigmaFiniteFiltration hX.isStronglyProgressive hc
    hτ).isSquareIntegrable_of_eLpNorm_le (fun ω ↦ (hX.isCadlag ω).stoppedProcess)
      hX.iSup_eLpNorm_lt_top.ne fun t ↦
        (hX.martingale.eLpNorm_stoppedProcess_le_of_sigmaFiniteFiltration hc hτ one_le_two t).trans
          (le_iSup (fun t ↦ eLpNorm (X t) 2 μ) t)

omit [IsFiniteMeasure μ] in
/-- The process obtained from a square-integrable martingale by stopping it at `τ` and replacing it
by zero where `τ = ⊥` is a square-integrable martingale, for a measure which is σ-finite on the
filtration and times in a second-countable linear order with its order topology. -/
protected theorem stopIndicator [OrderBot ι] [SigmaFiniteFiltration μ ℱ]
    (hX : IsSquareIntegrable X ℱ μ) (hτ : IsStoppingTime ℱ τ) :
    IsSquareIntegrable (stopIndicator τ X) ℱ μ := by
  rw [stopIndicator_eq_indicator']
  exact (hX.stoppedProcess_of_sigmaFiniteFiltration hτ).indicator
    fun t ↦ ℱ.mono bot_le _ (hτ.measurableSet_gt ⊥)

end IsSquareIntegrable

/-- Being a square-integrable martingale is stable under stopping, for a measure which is σ-finite
on the filtration and times in a second-countable linear order with its order topology. -/
theorem _root_.MeasureTheory.Filtration.isStable_isSquareIntegrable [OrderBot ι] [OrderTopology ι]
    [SecondCountableTopology ι] [CompleteSpace E] (ℱ : Filtration ι mΩ) (μ : Measure Ω)
    [SigmaFiniteFiltration μ ℱ] : IsStable ℱ fun X : ι → Ω → E ↦ IsSquareIntegrable X ℱ μ :=
  isStable_iff_stopIndicator.2 fun _ hX _ hτ ↦ hX.stopIndicator hτ

/-! ### The terminal value -/

namespace IsSquareIntegrable

variable [OrderTopology ι] [SecondCountableTopology ι] [IsFiniteMeasure μ]

/-- A square-integrable martingale with values in a space with the Radon–Nikodým property converges
almost surely to its terminal value `ℱ.limitProcess X μ`. -/
theorem hasLimitProcess (hE : HasRNP E) (hX : IsSquareIntegrable X ℱ μ) :
    ℱ.HasLimitProcess X μ :=
  hX.martingale.hasLimitProcess_of_uniformIntegrable hE hX.uniformIntegrable
    (ae_of_all _ fun ω ↦ (hX.isCadlag ω).isRightContinuous)

/-- The terminal value of a square-integrable martingale `X` with values in a space with the
Radon–Nikodým property closes it: `E[X_∞ | ℱ_t] = X_t`. -/
theorem condExp_limitProcess_ae_eq (hE : HasRNP E) (hX : IsSquareIntegrable X ℱ μ) (t : ι) :
    μ[ℱ.limitProcess X μ | ℱ t] =ᵐ[μ] X t :=
  hX.martingale.condExp_limitProcess_ae_eq hE hX.uniformIntegrable
    (ae_of_all _ fun ω ↦ (hX.isCadlag ω).isRightContinuous) t

/-- The `L²` seminorm of the terminal value of a square-integrable martingale, with values in a
space with the Radon–Nikodým property, is the supremum of the `L²` seminorms of its values. -/
theorem iSup_eLpNorm_eq_eLpNorm_limitProcess [Nonempty ι] (hE : HasRNP E)
    (hX : IsSquareIntegrable X ℱ μ) :
    ⨆ t, eLpNorm (X t) 2 μ = eLpNorm (ℱ.limitProcess X μ) 2 μ :=
  hX.martingale.iSup_eLpNorm_eq_eLpNorm_limitProcess hE hX.uniformIntegrable
    (ae_of_all _ fun ω ↦ (hX.isCadlag ω).isRightContinuous) one_le_two

/-- The terminal value of a square-integrable martingale with values in a space with the
Radon–Nikodým property is in `L²`. -/
theorem memLp_limitProcess [Nonempty ι] (hE : HasRNP E) (hX : IsSquareIntegrable X ℱ μ) :
    MemLp (ℱ.limitProcess X μ) 2 μ :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    hX.iSup_eLpNorm_eq_eLpNorm_limitProcess hE ▸ hX.iSup_eLpNorm_lt_top

/-- A square-integrable martingale with values in a space with the Radon–Nikodým property converges
to its terminal value in `L²`. -/
theorem tendsto_eLpNorm_two_limitProcess [Nonempty ι] (hE : HasRNP E)
    (hX : IsSquareIntegrable X ℱ μ) :
    Tendsto (fun t ↦ eLpNorm (X t - ℱ.limitProcess X μ) 2 μ) atTop (𝓝 0) :=
  hX.martingale.tendsto_eLpNorm_limitProcess hE hX.uniformIntegrable
    (ae_of_all _ fun ω ↦ (hX.isCadlag ω).isRightContinuous) ENNReal.ofNat_ne_top
    (hX.memLp_limitProcess hE)

/-- **Doob's `L²` inequality** with the terminal value: `E[sup_t ‖X_t‖²] ≤ 4 E[‖X_∞‖²]` for a
square-integrable martingale with values in a space with the Radon–Nikodým property. -/
theorem lintegral_iSup_eNorm_sq_le_limitProcess (hE : HasRNP E) (hX : IsSquareIntegrable X ℱ μ) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ 2 ∂μ ≤ 4 * ∫⁻ ω, ‖ℱ.limitProcess X μ ω‖ₑ ^ 2 ∂μ := by
  have hconst : ENNReal.ofReal (2 / (2 - 1)) ^ (2 : ℝ) = 4 := by norm_num
  simpa only [hconst, ENNReal.rpow_two] using
    hX.martingale.lintegral_iSup_eNorm_rpow_le_limitProcess hE hX.uniformIntegrable
      (ae_of_all _ fun ω ↦ (hX.isCadlag ω).isRightContinuous) one_lt_two

/-- Conversely, a uniformly integrable martingale with càdlàg paths, with values in a space with the
Radon–Nikodým property, is square integrable if its terminal value is in `L²`. -/
theorem _root_.MeasureTheory.Martingale.isSquareIntegrable_of_memLp_limitProcess (hE : HasRNP E)
    (hX : Martingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) (hc : ∀ ω, IsCadlag (X · ω))
    (hlim : MemLp (ℱ.limitProcess X μ) 2 μ) : IsSquareIntegrable X ℱ μ :=
  have := hE.completeSpace
  hX.stronglyAdapted.isSquareIntegrable_of_ae_eq_condExp hc hlim fun t ↦
    (hX.condExp_limitProcess_ae_eq hE hUI
      (ae_of_all _ fun ω ↦ (hc ω).isRightContinuous) t).symm

variable [Nonempty ι]

/-- **Optional sampling** for a square-integrable martingale `X` with values in a space with the
Radon–Nikodým property: `E[X_∞ | ℱ_τ] = X_τ` for every stopping time `τ`, where `X_τ` is the
terminal value `X_∞` on `{τ = ⊤}`. -/
theorem condExp_limitProcess_ae_eq_stoppedValue' (hE : HasRNP E) (hX : IsSquareIntegrable X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) :
    μ[ℱ.limitProcess X μ | hτ.measurableSpace] =ᵐ[μ] ℱ.stoppedValue' X τ μ := by
  borelize ι
  exact hX.martingale.condExp_limitProcess_ae_eq_stoppedValue' hE hX.uniformIntegrable
    hX.isStronglyProgressive (ae_of_all _ fun ω ↦ (hX.isCadlag ω).isRightContinuous) hτ

/-- The value of a square-integrable martingale at a stopping time, possibly infinite, is in `L²`,
for values in a space with the Radon–Nikodým property. -/
theorem memLp_two_stoppedValue' (hE : HasRNP E) (hX : IsSquareIntegrable X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) : MemLp (ℱ.stoppedValue' X τ μ) 2 μ :=
  have := hE.completeSpace
  (memLp_congr_ae (hX.condExp_limitProcess_ae_eq_stoppedValue' hE hτ)).1
    ((hX.memLp_limitProcess hE).condExp one_le_two)

/-- The terminal value of a square-integrable martingale `X` stopped at a stopping time `τ`,
possibly infinite, is the value of `X` at `τ`, for values in a space with the Radon–Nikodým
property. -/
theorem limitProcess_stoppedProcess (hE : HasRNP E) (hX : IsSquareIntegrable X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) :
    ℱ.limitProcess (stoppedProcess X τ) μ =ᵐ[μ] ℱ.stoppedValue' X τ μ := by
  borelize ι
  exact (hX.hasLimitProcess hE).limitProcess_stoppedProcess hX.isStronglyProgressive hτ

/-- The terminal value of `1_{τ > ⊥} X^τ`, for a square-integrable martingale `X` and a stopping
time `τ`, is `1_{τ > ⊥} X_τ`, for values in a space with the Radon–Nikodým property. -/
theorem limitProcess_stopIndicator [OrderBot ι] (hE : HasRNP E) (hX : IsSquareIntegrable X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) :
    ℱ.limitProcess (stopIndicator τ X) μ =ᵐ[μ]
      {ω | ⊥ < τ ω}.indicator (ℱ.stoppedValue' X τ μ) := by
  borelize ι
  refine Filtration.limitProcess_ae_eq
    (((hX.isStronglyProgressive.stronglyMeasurable_stoppedValue' hτ).mono
      hτ.measurableSpace_le').indicator (le_iSup (ℱ ·) ⊥ _ (hτ.measurableSet_gt ⊥))) ?_
  filter_upwards [(hX.hasLimitProcess hE).ae_tendsto_stoppedProcess τ] with ω hω
  simp only [stopIndicator_eq_indicator']
  by_cases h : ω ∈ {ω | ⊥ < τ ω}
  · simpa only [Set.indicator_of_mem h] using hω
  · simpa only [Set.indicator_of_notMem h] using tendsto_const_nhds

end IsSquareIntegrable

end LinearOrder

end TauCeti
