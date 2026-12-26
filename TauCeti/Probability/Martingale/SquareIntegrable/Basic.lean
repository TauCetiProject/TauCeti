/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.MaximalInequality.Lp
import TauCeti.Probability.Process.Predictable.StoppedLeftLim
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StoppedValue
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
* Algebra: `IsSquareIntegrable.add`, `.sub`, `.neg`, `.const_smul`, the zero process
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
  (`IsSquareIntegrable.memLp_two_of_eNorm_le`), in particular the value and the left value of the
  martingale at a stopping time, on the event that it is finite
  (`IsSquareIntegrable.memLp_two_indicator_stoppedValue`,
  `IsSquareIntegrable.memLp_two_indicator_stoppedValue_leftLimProcess`).
* Constructions: a strongly adapted càdlàg version of `t ↦ E[ξ | ℱ_t]` with `ξ ∈ L²`
  (`MeasureTheory.StronglyAdapted.isSquareIntegrable_of_ae_eq_condExp`), and a càdlàg martingale
  stopped at a fixed time at which its value is in `L²`
  (`MeasureTheory.Martingale.isSquareIntegrable_const_min`). When the index has a last time, a
  càdlàg martingale is square integrable exactly when its last value is in `L²`
  (`MeasureTheory.Martingale.isSquareIntegrable_iff_memLp_two_apply_top`).

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§16–17.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

The definition of `IsSquareIntegrable` is that of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/SquareIntegrable.lean` by Rémy Degenne, with code by Etienne
Marion and Yongxi Lin. The statements of `memLp_two_of_eNorm_le`,
`memLp_two_indicator_stoppedValue` and `memLp_two_indicator_stoppedValue_leftLimProcess` are adapted
from file `BrownianMotion/MartingaleStructure/PredictableJump.lean` by Rémy Degenne, at the same
commit.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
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

/-- For a finite measure, a process constant in time, equal to a random variable in `L²` which is
strongly measurable for the initial σ-algebra `ℱ ⊥`, is a square-integrable martingale. -/
theorem _root_.MeasureTheory.StronglyMeasurable.isSquareIntegrable_const_fun [OrderBot ι]
    [IsFiniteMeasure μ] {ξ : Ω → E} (hξ : StronglyMeasurable[ℱ ⊥] ξ) (hξ2 : MemLp ξ 2 μ) :
    IsSquareIntegrable (fun _ : ι ↦ ξ) ℱ μ :=
  (martingale_const_fun ℱ μ hξ (hξ2.integrable one_le_two)).isSquareIntegrable_of_eLpNorm_le
    (fun _ ↦ .const) hξ2.eLpNorm_ne_top fun _ ↦ le_rfl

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

/-- A martingale with càdlàg paths, stopped at a fixed time `T` at which its value is in `L²`, is a
square-integrable martingale. -/
theorem _root_.MeasureTheory.Martingale.isSquareIntegrable_const_min [OrderClosedTopology ι]
    [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] (hX : Martingale X ℱ μ)
    (hc : ∀ ω, IsCadlag (X · ω)) {T : ι} (hT : MemLp (X T) 2 μ) :
    IsSquareIntegrable (fun t ↦ X (min T t)) ℱ μ :=
  (hX.const_min T).isSquareIntegrable_of_eLpNorm_le
    (fun ω ↦ by simpa only [min_comm] using (hc ω).comp_min_const T) hT.eLpNorm_ne_top
    fun _ ↦ hX.eLpNorm_monotone one_le_two (min_le_left _ _)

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

/-- The value of a square-integrable martingale at a stopping time `S`, on `{S < ∞}`, is in `L²`.
The time `S` may be unbounded. -/
theorem memLp_two_indicator_stoppedValue [Nonempty ι] {S : Ω → WithTop ι}
    (hX : IsSquareIntegrable X ℱ μ) (hS : IsStoppingTime ℱ S) :
    MemLp ({ω | S ω < ⊤}.indicator (stoppedValue X S)) 2 μ := by
  borelize ι
  have hprog := hX.martingale.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (hX.isCadlag ω).isRightContinuous
  refine hX.memLp_two_of_eNorm_le (((hprog.stronglyMeasurable_stoppedValue hS).indicator
    hS.measurableSet_lt_top).mono hS.measurableSpace_le).aestronglyMeasurable
    (.of_forall fun ω ↦ (eNorm_indicator_le_eNorm_self _ _).trans ?_)
  exact le_iSup (fun t ↦ ‖X t ω‖ₑ) _

/-- The left value of a square-integrable martingale at a stopping time `S`, on `{S < ∞}`, is in
`L²`. Here `X'` is the process of the left values of `X`, equal to `X` at the initial time. The time
`S` need not be announced, and may be unbounded. -/
theorem memLp_two_indicator_stoppedValue_leftLimProcess [OrderBot ι] {X' : ι → Ω → E}
    {S : Ω → WithTop ι} (hX : IsSquareIntegrable X ℱ μ) (hbot : X' ⊥ = X ⊥)
    (hX' : ∀ ω s, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω))) (hS : IsStoppingTime ℱ S) :
    MemLp ({ω | S ω < ⊤}.indicator (stoppedValue X' S)) 2 μ := by
  have hle (ω : Ω) (s : ι) : ‖X' s ω‖ₑ ≤ ⨆ t, ‖X t ω‖ₑ := by
    rcases eq_bot_or_bot_lt s with rfl | hs
    · exact congrFun hbot ω ▸ le_iSup (fun t ↦ ‖X t ω‖ₑ) ⊥
    · have : Nonempty (Iio s) := ⟨⟨⊥, hs⟩⟩
      exact le_of_tendsto (hX' ω s).eNorm (.of_forall fun x ↦ le_iSup (fun t ↦ ‖X t ω‖ₑ) x)
  have hmeas := hX.martingale.stronglyAdapted
    |>.stronglyMeasurable_indicator_stoppedValue_leftLimProcess hbot hX' S
  exact hX.memLp_two_of_eNorm_le (hmeas.mono hS.leftMeasurableSpace_le_ambient).aestronglyMeasurable
    (.of_forall fun ω ↦ (eNorm_indicator_le_eNorm_self _ _).trans (hle ω _))

end IsSquareIntegrable

end LinearOrder

end TauCeti
