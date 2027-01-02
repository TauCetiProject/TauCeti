/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Continuous.Part
public import TauCeti.Probability.Martingale.SquareIntegrable.Stopping
public import TauCeti.Probability.Process.StopIndicator
import Mathlib.Analysis.InnerProductSpace.Semisimple
import TauCeti.Probability.Process.Stopping

/-!
# Stopping the continuous and purely discontinuous parts of a martingale

Let `X = Xᶜ + Xᵈ` be the decomposition of a square-integrable martingale with values in a Hilbert
space into its continuous part and its purely discontinuous part, and let `τ` be a stopping time,
possibly infinite. Stopping commutes with the decomposition:

`(X^τ)ᶜ = (Xᶜ)^τ` and `(X^τ)ᵈ = (Xᵈ)^τ`, up to indistinguishability.

Indeed stopping creates no jumps, so it preserves the subspace `ℳ²_c(E)` of the martingales without
jumps. It is an orthogonal projection of `ℳ²(E)`, so it also preserves the orthogonal complement of
`ℳ²_c(E)`, which consists of the purely discontinuous martingales.

The same holds for the processes `1_{⊥ < τ} X^τ` used in localization
(`MeasureTheory.stopIndicator`). If `X` is only locally a square-integrable martingale, with
`1_{⊥ < τ} X^τ ∈ ℳ²(E)`, and if `σ ≤ τ` almost surely, then the continuous part of `1_{⊥ < σ} X^σ`
is obtained by stopping at `σ` that of `1_{⊥ < τ} X^τ` and restricting it to `{⊥ < σ}`. So the
continuous parts of the stages of `X` along a localizing sequence are compatible, which is what is
needed to glue them into the continuous part of `X`.

## Main statements

* `MeasureTheory.IsStoppingTime.stopSquareIntegrable_mem_continuousSquareIntegrable`: stopping
  preserves `ℳ²_c(E)`.
* `TauCeti.IsPurelyDiscontinuous.stoppedProcess`, `TauCeti.IsPurelyDiscontinuous.stopIndicator`: a
  stopped purely discontinuous martingale is purely discontinuous.
* `TauCeti.IsAESquareIntegrable.continuousPart_stoppedProcess`,
  `TauCeti.IsAESquareIntegrable.discontinuousPart_stoppedProcess`: stopping commutes with the
  decomposition.
* `TauCeti.IsAESquareIntegrable.continuousPart_stopIndicator`,
  `TauCeti.IsAESquareIntegrable.discontinuousPart_stopIndicator`: the same for `1_{⊥ < τ} X^τ`.
* `TauCeti.IsAESquareIntegrable.continuousPart_stopIndicator_of_le`: compatibility of the continuous
  parts of the stopped processes at two stopping times with `σ ≤ τ` almost surely.
* `MeasureTheory.IsStoppingTime.continuousPart_indist_stoppedProcess`,
  `MeasureTheory.IsStoppingTime.continuousPart_indist_stopIndicator`: if `X` is stopped at `τ`, so
  is `Xᶜ`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§17, 23.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

The statements about `X^τ` for purely discontinuous martingales and for the two parts follow
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Etienne Marion: file
`BrownianMotion/StochasticIntegral/ContinuousSquareIntegrable.lean` by Etienne Marion, declarations
`IsPurelyDiscontinuous.stoppedProcess`, `continuousPart_stoppedProcess` and
`discontinuousPart_stoppedProcess`. There the first one is proved by conditioning terminal values on
the past of `τ`; the proofs here are independent of that file.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] {X : ι → Ω → E} {σ τ : Ω → WithTop ι}

/-- Stopping a square-integrable martingale whose paths almost surely have no jumps gives a
martingale of the same kind. -/
theorem _root_.MeasureTheory.IsStoppingTime.stopSquareIntegrable_mem_continuousSquareIntegrable
    [Nonempty ι] [NormedSpace ℝ E] [CompleteSpace E] (hτ : IsStoppingTime 𝓕 τ)
    {X : SquareIntegrable E P 𝓕} (hX : X ∈ continuousSquareIntegrable E P 𝓕) :
    hτ.stopSquareIntegrable X ∈ continuousSquareIntegrable E P 𝓕 :=
  mem_continuousSquareIntegrable.2 <| (hτ.coeFn_stopSquareIntegrable X).ae_hasNoJumps_congr.2 <|
    (mem_continuousSquareIntegrable.1 hX).mono fun _ h ↦ h.stoppedProcess

variable [InnerProductSpace ℝ E] [CompleteSpace E]

section StoppedProcess

variable [Nonempty ι]

/-- A purely discontinuous martingale stopped at a stopping time is purely discontinuous. -/
protected theorem IsPurelyDiscontinuous.stoppedProcess (hX : IsPurelyDiscontinuous X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) : IsPurelyDiscontinuous (stoppedProcess X τ) 𝓕 P := by
  have hX' := hX.isAESquareIntegrable
  rw [← hX'.mk_mem_orthogonal_continuousSquareIntegrable] at hX
  rw [← (hX'.stoppedProcess hτ).mk_mem_orthogonal_continuousSquareIntegrable,
    ← hτ.stopSquareIntegrable_mk hX']
  have hinv := (hτ.isSymmetricProjection_stopSquareIntegrable (E := E) (P := P)).isSymmetric
    |>.orthogonalComplement_mem_invtSubmodule
      ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2
        fun _ hY ↦ hτ.stopSquareIntegrable_mem_continuousSquareIntegrable hY)
  exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1 hinv _ hX

variable [𝓕.IsComplete P]

namespace IsAESquareIntegrable

/-- **Stopping commutes with the continuous part**: `(X^τ)ᶜ = (Xᶜ)^τ`, up to
indistinguishability. -/
theorem continuousPart_stoppedProcess (hX : IsAESquareIntegrable X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    continuousPart (stoppedProcess X τ) 𝓕 P ≡ᵐ[P] stoppedProcess (continuousPart X 𝓕 P) τ := by
  refine ((hX.isPurelyDiscontinuous_discontinuousPart.stoppedProcess hτ).indist_continuousPart
    ((isSquareIntegrable_continuousPart X 𝓕 P).stoppedProcess hτ).isAESquareIntegrable
    ((ae_hasNoJumps_continuousPart X 𝓕 P).mono fun _ h ↦ h.stoppedProcess) ?_).symm
  rw [← stoppedProcess_add, continuousPart_add_discontinuousPart]

/-- **Stopping commutes with the purely discontinuous part**: `(X^τ)ᵈ = (Xᵈ)^τ`, up to
indistinguishability. -/
theorem discontinuousPart_stoppedProcess (hX : IsAESquareIntegrable X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    TauCeti.discontinuousPart (stoppedProcess X τ) 𝓕 P ≡ᵐ[P]
      stoppedProcess (TauCeti.discontinuousPart X 𝓕 P) τ := by
  simp only [discontinuousPart_def, stoppedProcess_sub]
  exact (Indistinguishable.refl P _).sub (hX.continuousPart_stoppedProcess hτ)

end IsAESquareIntegrable

/-- If a process is stopped at `τ`, up to indistinguishability, then so is its continuous part. -/
theorem _root_.MeasureTheory.IsStoppingTime.continuousPart_indist_stoppedProcess
    (hτ : IsStoppingTime 𝓕 τ) (h : X ≡ᵐ[P] stoppedProcess X τ) :
    continuousPart X 𝓕 P ≡ᵐ[P] stoppedProcess (continuousPart X 𝓕 P) τ := by
  by_cases hX : IsAESquareIntegrable X 𝓕 P
  · have := hX.continuousPart_stoppedProcess hτ
    rwa [← continuousPart_congr h] at this
  · rw [continuousPart_of_not_isAESquareIntegrable hX]
    filter_upwards with _ _
    simp only [stoppedProcess_apply, Pi.zero_apply]

end StoppedProcess

section StopIndicator

variable [OrderBot ι]

/-- A purely discontinuous martingale stopped at a stopping time `τ` and restricted to `{⊥ < τ}` is
purely discontinuous. -/
protected theorem IsPurelyDiscontinuous.stopIndicator (hX : IsPurelyDiscontinuous X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) : IsPurelyDiscontinuous (stopIndicator τ X) 𝓕 P :=
  (hX.stoppedProcess hτ).congr
    (indist_stopIndicator_stoppedProcess_of_bot_ae_eq_zero
      (hX.ae_bot_eq_zero.mono fun _ h _ ↦ h)).symm

variable [𝓕.IsComplete P]

namespace IsAESquareIntegrable

/-- The continuous part of `1_{⊥ < τ} X^τ` is `1_{⊥ < τ} (Xᶜ)^τ`, up to indistinguishability. -/
theorem continuousPart_stopIndicator (hX : IsAESquareIntegrable X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    continuousPart (stopIndicator τ X) 𝓕 P ≡ᵐ[P] stopIndicator τ (continuousPart X 𝓕 P) := by
  refine ((hX.isPurelyDiscontinuous_discontinuousPart.stopIndicator hτ).indist_continuousPart
    ((isSquareIntegrable_continuousPart X 𝓕 P).stopIndicator hτ).isAESquareIntegrable
    ((ae_hasNoJumps_continuousPart X 𝓕 P).mono fun _ h ↦ h.stopIndicator) ?_).symm
  rw [← stopIndicator_add, continuousPart_add_discontinuousPart]

/-- The purely discontinuous part of `1_{⊥ < τ} X^τ` is `1_{⊥ < τ} (Xᵈ)^τ`, up to
indistinguishability. -/
theorem discontinuousPart_stopIndicator (hX : IsAESquareIntegrable X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    TauCeti.discontinuousPart (stopIndicator τ X) 𝓕 P ≡ᵐ[P]
      stopIndicator τ (TauCeti.discontinuousPart X 𝓕 P) := by
  simp only [discontinuousPart_def, stopIndicator_sub]
  exact (Indistinguishable.refl P _).sub (hX.continuousPart_stopIndicator hτ)

/-- **The continuous parts of the stages of a process are compatible.** Let `σ` be a stopping
time and `τ` a random time with `σ ≤ τ` almost surely, for instance two terms of a localizing
sequence. If `1_{⊥ < τ} X^τ` is a square-integrable martingale, then the continuous part of
`1_{⊥ < σ} X^σ` is that of `1_{⊥ < τ} X^τ`, stopped at `σ` and restricted to `{⊥ < σ}`. The process
`X` itself need not be square integrable. -/
theorem continuousPart_stopIndicator_of_le (hX : IsAESquareIntegrable (stopIndicator τ X) 𝓕 P)
    (hσ : IsStoppingTime 𝓕 σ) (hστ : σ ≤ᵐ[P] τ) :
    continuousPart (stopIndicator σ X) 𝓕 P ≡ᵐ[P]
      stopIndicator σ (continuousPart (stopIndicator τ X) 𝓕 P) := by
  rw [← continuousPart_congr (hστ.mono fun _ h ↦ stopIndicator_stopIndicator_apply_of_le h X)]
  exact hX.continuousPart_stopIndicator hσ

end IsAESquareIntegrable

/-- If `X = 1_{⊥ < τ} X^τ`, up to indistinguishability, then `Xᶜ = 1_{⊥ < τ} (Xᶜ)^τ`: the continuous
part of a process stopped at `τ` is stopped at `τ`. -/
theorem _root_.MeasureTheory.IsStoppingTime.continuousPart_indist_stopIndicator
    (hτ : IsStoppingTime 𝓕 τ) (h : X ≡ᵐ[P] stopIndicator τ X) :
    continuousPart X 𝓕 P ≡ᵐ[P] stopIndicator τ (continuousPart X 𝓕 P) := by
  by_cases hX : IsAESquareIntegrable X 𝓕 P
  · have := hX.continuousPart_stopIndicator hτ
    rwa [← continuousPart_congr h] at this
  · rw [continuousPart_of_not_isAESquareIntegrable hX]
    filter_upwards with ω t
    simp [stopIndicator_apply]

end StopIndicator

end TauCeti
