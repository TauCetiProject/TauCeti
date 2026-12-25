/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Basic
public import TauCeti.Probability.Process.Predictable.StrictPast
public import TauCeti.Probability.Process.SingleJump
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Martingale.PredictableTime
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StoppedValue

/-!
# Jumps of square-integrable martingales at announced times

Let `X` be a square-integrable martingale with values in a Banach space and `S` a stopping time.
Doob's maximal inequality bounds every value of `X` by one random variable in `L²`, so the value
`X_S 1_{S < ∞}`, the left value `X_{S−} 1_{S < ∞}` and the jump `(X_S - X_{S−}) 1_{S < ∞}` are in
`L²`, although `S` may be unbounded.

If `S` is announced by stopping times, then the jump has zero conditional expectation given the
strict past `𝓕_{S−}` (`TauCeti.IsSquareIntegrable.condExp_indicator_sub_leftValue`), and the process
`(X_S - X_{S−}) 1_{[[S, ∞[[}`, whose only jump is that of `X` at `S`, is again a square-integrable
martingale (`TauCeti.IsSquareIntegrable.isSquareIntegrable_singleJump_sub_leftValue`). These
processes are the terms of the decomposition of `X` along its predictable jumps.

As in `TauCeti.Probability.Martingale.PredictableTime`, the process `X'` of the left values of the
paths of `X` is an argument of the theorems: `X' s ω` is the limit of `X x ω` along the times
`x < s`, and `X' ⊥ = X ⊥`. A stopping time `S` is announced by the stopping times `σ n` if they are
strictly smaller than `S` where `S` is not the initial time, and together reach every time smaller
than `S`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§16 and 19.

## Provenance

The statements are adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/PredictableJump.lean` by Rémy Degenne.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace TauCeti.IsSquareIntegrable

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {𝓕 : Filtration ι mΩ}
  {X X' : ι → Ω → E} {S : Ω → WithTop ι} {σ : ℕ → Ω → WithTop ι}

/-- A random variable bounded by the supremum over all times of the norm of a square-integrable
martingale is in `L²`. -/
theorem memLp_two_of_eNorm_le {F : Type*} [NormedAddCommGroup F] (hX : IsSquareIntegrable X 𝓕 μ)
    {f : Ω → F} (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ ω ∂μ, ‖f ω‖ₑ ≤ ⨆ t, ‖X t ω‖ₑ) :
    MemLp f 2 μ := by
  refine hf.memLp_two_iff_lintegral_enorm_sq_lt_top.2
    ((lintegral_mono_ae ?_).trans_lt hX.lintegral_iSup_eNorm_sq_lt_top)
  filter_upwards [h] with ω hω using pow_le_pow_left hω 2

/-- The value of a square-integrable martingale at a stopping time `S`, on `{S < ∞}`, is in `L²`.
The time `S` may be unbounded. -/
theorem memLp_two_indicator_stoppedValue [Nonempty ι] (hX : IsSquareIntegrable X 𝓕 μ)
    (hS : IsStoppingTime 𝓕 S) : MemLp ({ω | S ω < ⊤}.indicator (stoppedValue X S)) 2 μ := by
  borelize ι
  have hprog := hX.martingale.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (hX.isCadlag ω).isRightContinuous
  refine hX.memLp_two_of_eNorm_le (((hprog.stronglyMeasurable_stoppedValue hS).indicator
    hS.measurableSet_lt_top).mono hS.measurableSpace_le).aestronglyMeasurable
    (.of_forall fun ω ↦ (eNorm_indicator_le_eNorm_self _ _).trans ?_)
  exact le_iSup (fun t ↦ ‖X t ω‖ₑ) _

variable [OrderBot ι]

/-- The left value of a square-integrable martingale at an announced time `S`, on `{S < ∞}`, is in
`L²`. -/
theorem memLp_two_indicator_leftValue (hX : IsSquareIntegrable X 𝓕 μ) (hbot : X' ⊥ = X ⊥)
    (hX' : ∀ ω s, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hS : IsStoppingTime 𝓕 S) (hσ : ∀ n, IsStoppingTime 𝓕 (σ n))
    (hlt : ∀ n ω, ⊥ < S ω → σ n ω < S ω) (hcof : ∀ ω (s : ι), s < S ω → ∃ n, s ≤ σ n ω) :
    MemLp ({ω | S ω < ⊤}.indicator (stoppedValue X' S)) 2 μ := by
  borelize ι
  have hprog := hX.martingale.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (hX.isCadlag ω).isRightContinuous
  have hle (ω : Ω) (s : ι) : ‖X' s ω‖ₑ ≤ ⨆ t, ‖X t ω‖ₑ := by
    rcases eq_bot_or_bot_lt s with rfl | hs
    · exact congrFun hbot ω ▸ le_iSup (fun t ↦ ‖X t ω‖ₑ) ⊥
    · have : Nonempty (Iio s) := ⟨⟨⊥, hs⟩⟩
      exact le_of_tendsto (hX' ω s).eNorm (.of_forall fun x ↦ le_iSup (fun t ↦ ‖X t ω‖ₑ) x)
  exact hX.memLp_two_of_eNorm_le ((hprog.stronglyMeasurable_indicator_leftValue hbot hX' hS hσ hlt
    hcof).mono hS.leftMeasurableSpace_le_ambient).aestronglyMeasurable
    (.of_forall fun ω ↦ (eNorm_indicator_le_eNorm_self _ _).trans (hle ω _))

/-- The jump of a square-integrable martingale at an announced time `S`, on `{S < ∞}`, is in
`L²`. -/
theorem memLp_two_indicator_sub_leftValue (hX : IsSquareIntegrable X 𝓕 μ) (hbot : X' ⊥ = X ⊥)
    (hX' : ∀ ω s, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hS : IsStoppingTime 𝓕 S) (hσ : ∀ n, IsStoppingTime 𝓕 (σ n))
    (hlt : ∀ n ω, ⊥ < S ω → σ n ω < S ω) (hcof : ∀ ω (s : ι), s < S ω → ∃ n, s ≤ σ n ω) :
    MemLp ({ω | S ω < ⊤}.indicator (stoppedValue X S - stoppedValue X' S)) 2 μ := by
  rw [indicator_sub']
  exact (hX.memLp_two_indicator_stoppedValue hS).sub
    (hX.memLp_two_indicator_leftValue hbot hX' hS hσ hlt hcof)

/-- **A square-integrable martingale does not jump in conditional mean at an announced time.** The
jump at `S`, on `{S < ∞}`, has zero conditional expectation given the strict past of `S`. -/
theorem condExp_indicator_sub_leftValue (hX : IsSquareIntegrable X 𝓕 μ) (hbot : X' ⊥ = X ⊥)
    (hX' : ∀ ω s, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hS : IsStoppingTime 𝓕 S) (hσ : ∀ n, IsStoppingTime 𝓕 (σ n))
    (hlt : ∀ n ω, ⊥ < S ω → σ n ω < S ω) (hcof : ∀ ω (s : ι), s < S ω → ∃ n, s ≤ σ n ω) :
    μ[{ω | S ω < ⊤}.indicator (stoppedValue X S - stoppedValue X' S) | 𝓕.leftMeasurableSpace S]
      =ᵐ[μ] 0 := by
  borelize ι
  exact hX.martingale.condExp_indicator_sub_leftValue
    (hX.martingale.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hX.isCadlag ω).isRightContinuous)
    (.of_forall fun ω ↦ (hX.isCadlag ω).isRightContinuous)
    (.of_forall fun ω ↦ ⟨congrFun hbot ω, hX' ω⟩) hS hσ hlt hcof
    ((hX.memLp_two_indicator_sub_leftValue hbot hX' hS hσ hlt hcof).integrable one_le_two)

/-- The process `(X_S - X_{S−}) 1_{[[S, ∞[[}`, whose only jump is that of the square-integrable
martingale `X` at the announced time `S`, is a square-integrable martingale. -/
theorem isSquareIntegrable_singleJump_sub_leftValue (hX : IsSquareIntegrable X 𝓕 μ)
    (hbot : X' ⊥ = X ⊥) (hX' : ∀ ω s, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hS : IsStoppingTime 𝓕 S) (hσ : ∀ n, IsStoppingTime 𝓕 (σ n))
    (hlt : ∀ n ω, ⊥ < S ω → σ n ω < S ω) (hcof : ∀ ω (s : ι), s < S ω → ∃ n, s ≤ σ n ω) :
    IsSquareIntegrable (singleJump S (stoppedValue X S - stoppedValue X' S)) 𝓕 μ := by
  borelize ι
  have hJ := hX.memLp_two_indicator_sub_leftValue hbot hX' hS hσ hlt hcof
  refine (hX.martingale.martingale_singleJump_sub_leftValue
    (hX.martingale.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hX.isCadlag ω).isRightContinuous)
    (.of_forall fun ω ↦ (hX.isCadlag ω).isRightContinuous) hbot hX' hS hσ hlt hcof
    (hJ.integrable one_le_two)).isSquareIntegrable_of_eLpNorm_le
    (isCadlag_singleJump S _) hJ.eLpNorm_ne_top fun t ↦ ?_
  rw [← singleJump_indicator_lt_top]
  exact hS.eLpNorm_singleJump_le _ 2 t

end TauCeti.IsSquareIntegrable
