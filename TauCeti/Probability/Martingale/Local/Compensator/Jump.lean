/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Compensator.Basic
public import TauCeti.Probability.Martingale.Local.Jump

/-!
# Jumps of compensators

Let `C` be a compensator of `A` (`ProbabilityTheory.IsPredictableCompensator A C 𝓕 P`) and `S` a
foretellable time. If the jump of `A` at `S` is integrable, then the jump of `C` is the conditional
expectation of the jump of `A` given the strict past:
`ΔC_S 1_{S < ∞} = E[ΔA_S 1_{S < ∞} | 𝓕_{S−}]`.
Without this integrability, if `A` is of locally integrable variation, there are events
`G n` of `𝓕_{S−}` which exhaust `{S < ∞}`, on which the jump of `A` is integrable and
`1_{G n} ΔC_S = E[1_{G n} ΔA_S | 𝓕_{S−}]`.

The measure is finite and the values are in a Banach space. The statements are made for foretellable
times (`TauCeti.IsForetellable`). They apply to every predictable time when the filtration is
right-continuous and the time index is conditionally complete with a second-countable order
topology, through `MeasureTheory.IsPredictableTime.isForetellable`.

## Main statements

* `ProbabilityTheory.IsPredictableCompensator.jumpAt_ae_eq_condExp`: the jump of a compensator at a
  foretellable time at which the jump of `A` is integrable.
* `ProbabilityTheory.IsPredictableCompensator.indicator_jumpAt_ae_eq_condExp`: the same on an event
  of the strict past on which the jump of `A` is integrable.
* `ProbabilityTheory.IsPredictableCompensator.exists_indicator_jumpAt_ae_eq_condExp`: for `A` of
  locally integrable variation, such events exhaust `{S < ∞}`.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Theorem 5.27.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §3b.

## Provenance

The statements follow `BrownianMotion/MartingaleStructure/CompensatorJump.lean` of
[brownian-motion](https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Copyright (c) 2026 Rémy Degenne, Apache 2.0:
declarations `IsCompensator.jumpAt_ae_eq_condExp` and
`IsCompensator.exists_indicator_jumpAt_ae_eq_condExp`. They are restated for
`ProbabilityTheory.IsPredictableCompensator` and foretellable times, and proved from the lemmas of
this library.
-/

public section

open Filter MeasureTheory Set TauCeti

namespace ProbabilityTheory.IsPredictableCompensator

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A C : ι → Ω → E} {S : Ω → WithTop ι}

/-- Let `C` be a compensator of `A`, let `S` be a foretellable time, and let `G` be an event of the
strict past `𝓕_{S−}` on which the jump of `A` at `S` is integrable. Then
`1_G ΔC_S = E[1_G ΔA_S | 𝓕_{S−}]`. -/
theorem indicator_jumpAt_ae_eq_condExp (hC : IsPredictableCompensator A C 𝓕 P)
    (hS : IsForetellable 𝓕 S P) {G : Set Ω} (hG : MeasurableSet[𝓕.leftMeasurableSpace S] G)
    (hA : IntegrableOn (jumpAt A S) G P) :
    G.indicator (jumpAt C S) =ᵐ[P]
      P[G.indicator (jumpAt A S) | 𝓕.leftMeasurableSpace S] :=
  hC.isLocalMartingale_sub.indicator_jumpAt_ae_eq_condExp hC.isStronglyPredictable
    (fun ω ↦ (hC.isCadlag ω).tendsto_nhdsLT) hS hG hA

/-- **The jumps of a compensator at predictable times** (He–Wang–Yan 5.27). Let `C` be a compensator
of `A` and `S` a foretellable time at which the jump of `A` is integrable. Then
`ΔC_S 1_{S < ∞} = E[ΔA_S 1_{S < ∞} | 𝓕_{S−}]`. -/
theorem jumpAt_ae_eq_condExp (hC : IsPredictableCompensator A C 𝓕 P)
    (hS : IsForetellable 𝓕 S P) (hA : Integrable (jumpAt A S) P) :
    jumpAt C S =ᵐ[P] P[jumpAt A S | 𝓕.leftMeasurableSpace S] :=
  hC.isLocalMartingale_sub.jumpAt_ae_eq_condExp hC.isStronglyPredictable
    (fun ω ↦ (hC.isCadlag ω).tendsto_nhdsLT) hS hA

/-- Let `C` be a compensator of a process `A` of locally integrable variation, and `S` a
foretellable time. There are events `G n` of the strict past `𝓕_{S−}`, which almost surely
eventually contain every point of `{S < ∞}`, such that `1_{G n} ΔA_S` is integrable and
`1_{G n} ΔC_S = E[1_{G n} ΔA_S | 𝓕_{S−}]`. No integrability of the jump of `A` at `S` is
assumed. -/
theorem exists_indicator_jumpAt_ae_eq_condExp (hC : IsPredictableCompensator A C 𝓕 P)
    (hS : IsForetellable 𝓕 S P)
    (hA_loc : HasLocallyIntegrableVariation A 𝓕 P) :
    ∃ G : ℕ → Set Ω, (∀ n, MeasurableSet[𝓕.leftMeasurableSpace S] (G n)) ∧
      (∀ᵐ ω ∂P, S ω ≠ ⊤ → ∀ᶠ n in atTop, ω ∈ G n) ∧
      (∀ n, Integrable ((G n).indicator (jumpAt A S)) P) ∧
      ∀ n, (G n).indicator (jumpAt C S) =ᵐ[P]
        P[(G n).indicator (jumpAt A S) | 𝓕.leftMeasurableSpace S] := by
  -- `A` is the sum of the local martingale `A - C` and of `C`.
  have hAm (t : ι) : AEStronglyMeasurable (A t) P := by
    have hM := (Locally.aestronglyMeasurable (isLocalMartingale_iff.1 hC.isLocalMartingale_sub)
      (fun _ h ↦ h.1.stronglyAdapted) t).mono (𝓕.le t)
    have hCm := ((hC.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable (μ := P)
    simpa using hM.add hCm
  obtain ⟨G, hG, hGS, hint⟩ :=
    hA_loc.exists_integrable_indicator_jumpAt hAm hS.isStoppingTime
  exact ⟨G, hG, hGS, hint, fun n ↦ hC.indicator_jumpAt_ae_eq_condExp hS (hG n)
    ((integrable_indicator_iff (hS.isStoppingTime.leftMeasurableSpace_le_ambient _ (hG n))).1
      (hint n))⟩

end ProbabilityTheory.IsPredictableCompensator
