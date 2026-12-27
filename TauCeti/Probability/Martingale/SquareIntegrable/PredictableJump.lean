/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Basic
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.Process.Predictable.StrictPast
public import TauCeti.Probability.Process.SingleJump.Basic
import TauCeti.Probability.Martingale.PredictableTime
import TauCeti.Probability.Process.Progressive

/-!
# Jumps of square-integrable martingales at announced times

Let `X` be a square-integrable martingale with values in a Banach space and `S` a stopping time.
Doob's maximal inequality bounds every value of `X` by one random variable in `L²`, so the value
`X_S 1_{S < ∞}` (`TauCeti.IsSquareIntegrable.memLp_two_indicator_stoppedValue`), the left value
`X_{S−} 1_{S < ∞}` (`TauCeti.IsSquareIntegrable.memLp_two_indicator_stoppedValue_leftLimProcess`)
and the jump `(X_S - X_{S−}) 1_{S < ∞}`
(`TauCeti.IsSquareIntegrable.memLp_two_indicator_sub_leftLimProcess`) are in `L²`, at every stopping
time `S`, although `S` may be unbounded.

If `S` is announced by stopping times, then the jump has zero conditional expectation given the
strict past `𝓕_{S−}`
(`TauCeti.IsSquareIntegrable.condExp_indicator_sub_leftLimProcess_ae_eq_zero`), and the process
`(X_S - X_{S−}) 1_{[[S, ∞[[}`, whose only jump is that of `X` at `S`, is again a square-integrable
martingale (`TauCeti.IsSquareIntegrable.isSquareIntegrable_singleJump_sub_leftLimProcess`). These
processes are the terms of the decomposition of `X` along its predictable jumps.

The left value `X_{S−}` is the value at `S` of the left-limit process
`MeasureTheory.leftLimProcess X`. A stopping time `S` is announced by the stopping times `σ n` if
they are strictly smaller than `S` where `S` is not the initial time, and together reach every time
smaller than `S`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§16 and 19.

## Provenance

The statements are adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/PredictableJump.lean` by Rémy Degenne.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti.IsSquareIntegrable

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {𝓕 : Filtration ι mΩ}
  {X : ι → Ω → E} {S : Ω → WithTop ι} {σ : ℕ → Ω → WithTop ι}

/-- The left value of a square-integrable martingale at a stopping time `S`, on `{S < ∞}`, is in
`L²`. The time `S` need not be announced, and may be unbounded. -/
theorem memLp_two_indicator_stoppedValue_leftLimProcess (hX : IsSquareIntegrable X 𝓕 μ)
    (hS : IsStoppingTime 𝓕 S) :
    MemLp ({ω | S ω < ⊤}.indicator (stoppedValue (leftLimProcess X) S)) 2 μ := by
  have hle (ω : Ω) (s : ι) : ‖leftLimProcess X s ω‖ₑ ≤ ⨆ t, ‖X t ω‖ₑ := by
    by_cases hs : IsMin s
    · exact leftLimProcess_of_isMin hs X ▸ le_iSup (fun t ↦ ‖X t ω‖ₑ) s
    · exact leftLimProcess_mem_of_isClosed (A := {x | ‖x‖ₑ ≤ ⨆ t, ‖X t ω‖ₑ})
        (isClosed_le continuous_eNorm continuous_const) hs ((hX.isCadlag ω).tendsto_nhdsLT s)
        fun t _ ↦ le_iSup (fun t ↦ ‖X t ω‖ₑ) t
  have hmeas := (hX.martingale.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
    hX.isCadlag).stronglyMeasurable_indicator_stoppedValue_left S
  simp only [← lt_top_iff_ne_top] at hmeas
  exact hX.memLp_two_of_eNorm_le (hmeas.mono hS.leftMeasurableSpace_le_ambient).aestronglyMeasurable
    (.of_forall fun ω ↦ (eNorm_indicator_le_eNorm_self _ _).trans (hle ω _))

/-- The jump of a square-integrable martingale at a stopping time `S`, on `{S < ∞}`, is in
`L²`. The time `S` need not be announced, and may be unbounded. -/
theorem memLp_two_indicator_sub_leftLimProcess (hX : IsSquareIntegrable X 𝓕 μ)
    (hS : IsStoppingTime 𝓕 S) :
    MemLp ({ω | S ω < ⊤}.indicator (stoppedValue X S - stoppedValue (leftLimProcess X) S)) 2 μ := by
  rw [indicator_sub']
  exact (hX.memLp_two_indicator_stoppedValue hS).sub
    (hX.memLp_two_indicator_stoppedValue_leftLimProcess hS)

/-- **A square-integrable martingale does not jump in conditional mean at an announced time.** The
jump at `S`, on `{S < ∞}`, has zero conditional expectation given the strict past of `S`. -/
theorem condExp_indicator_sub_leftLimProcess_ae_eq_zero (hX : IsSquareIntegrable X 𝓕 μ)
    (hS : IsStoppingTime 𝓕 S) (hσ : ∀ n, IsStoppingTime 𝓕 (σ n))
    (hlt : ∀ n ω, ⊥ < S ω → σ n ω < S ω) (hcof : ∀ ω (s : ι), s < S ω → ∃ n, s ≤ σ n ω) :
    μ[{ω | S ω < ⊤}.indicator (stoppedValue X S - stoppedValue (leftLimProcess X) S) |
      𝓕.leftMeasurableSpace S] =ᵐ[μ] 0 := by
  borelize ι
  exact hX.martingale.condExp_indicator_sub_leftLimProcess_ae_eq_zero
    (hX.martingale.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hX.isCadlag ω).isRightContinuous)
    (.of_forall hX.isCadlag) hS hσ hlt hcof
    ((hX.memLp_two_indicator_sub_leftLimProcess hS).integrable one_le_two)

/-- The process `(X_S - X_{S−}) 1_{[[S, ∞[[}`, whose only jump is that of the square-integrable
martingale `X` at the announced time `S`, is a square-integrable martingale. -/
theorem isSquareIntegrable_singleJump_sub_leftLimProcess (hX : IsSquareIntegrable X 𝓕 μ)
    (hS : IsStoppingTime 𝓕 S) (hσ : ∀ n, IsStoppingTime 𝓕 (σ n))
    (hlt : ∀ n ω, ⊥ < S ω → σ n ω < S ω) (hcof : ∀ ω (s : ι), s < S ω → ∃ n, s ≤ σ n ω) :
    IsSquareIntegrable (singleJump S (stoppedValue X S - stoppedValue (leftLimProcess X) S)) 𝓕
      μ := by
  have hJ := hX.memLp_two_indicator_sub_leftLimProcess hS
  refine (hX.martingale.martingale_singleJump_sub_leftLimProcess hX.isCadlag hS hσ hlt hcof
    (hJ.integrable one_le_two)).isSquareIntegrable_of_eLpNorm_le
    (isCadlag_singleJump S _) hJ.eLpNorm_ne_top fun t ↦ ?_
  rw [← singleJump_indicator_lt_top]
  exact hS.eLpNorm_singleJump_le _ 2 t

end TauCeti.IsSquareIntegrable
