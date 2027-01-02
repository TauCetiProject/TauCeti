/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Continuous.Part
public import TauCeti.Probability.Martingale.SquareIntegrable.Stopping

/-!
# Stopping and the continuous part of a square-integrable martingale

Stopping at a stopping time `τ` creates no jump. Since it is also self-adjoint on `ℳ²(E)`, it
preserves both the square-integrable martingales without jumps and the purely discontinuous ones,
and therefore commutes with the decomposition `X = Xᶜ + Xᵈ`:
`(X^τ)ᶜ = (Xᶜ)^τ` and `(X^τ)ᵈ = (Xᵈ)^τ` up to indistinguishability. The same holds for the
operation `X ↦ 1_{τ > ⊥} X^τ`. This compatibility is what allows the continuous part to be defined
for locally square-integrable martingales.

## Main statements

* `TauCeti.IsPurelyDiscontinuous.stoppedProcess`,
  `TauCeti.IsPurelyDiscontinuous.stopIndicator`: purely discontinuous martingales stay purely
  discontinuous after stopping.
* `TauCeti.continuousPart_stoppedProcess`, `TauCeti.discontinuousPart_stoppedProcess`,
  `TauCeti.continuousPart_stopIndicator`, `TauCeti.discontinuousPart_stopIndicator`: stopping
  commutes with the decomposition.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

The statements of `IsPurelyDiscontinuous.stoppedProcess`, `continuousPart_stoppedProcess` and
`discontinuousPart_stoppedProcess`, and the plan of their proofs, are those of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Etienne Marion: file
`BrownianMotion/StochasticIntegral/ContinuousSquareIntegrable.lean` by Etienne Marion. No code was
copied.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] {τ : Ω → WithTop ι}
  {X : ι → Ω → E}

variable [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [IsFiniteMeasure P]

/-- A purely discontinuous martingale stopped at a stopping time is purely discontinuous. -/
protected theorem IsPurelyDiscontinuous.stoppedProcess [Nonempty ι]
    (hX : IsPurelyDiscontinuous X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsPurelyDiscontinuous (MeasureTheory.stoppedProcess X τ) 𝓕 P := by
  have hX' := hX.isAESquareIntegrable
  refine (hX'.stoppedProcess hτ).mk_mem_orthogonal_continuousSquareIntegrable.1 <|
    (Submodule.mem_orthogonal _ _).2 fun Y hY ↦ ?_
  have hY' := Y.isSquareIntegrable.isAESquareIntegrable
  rw [← SquareIntegrable.mk_coeFn Y hY',
    ← SquareIntegrable.inner_mk_stoppedProcess_left_eq_right hY' hX' hτ]
  refine (Submodule.mem_orthogonal _ _).1
    (hX'.mk_mem_orthogonal_continuousSquareIntegrable.2 hX) _ <|
    (mk_mem_continuousSquareIntegrable (hY'.stoppedProcess hτ)).2 ?_
  filter_upwards [mem_continuousSquareIntegrable.1 hY] with ω h using h.stoppedProcess τ

/-- If `X` is purely discontinuous, then so is `1_{τ > ⊥} X^τ` for every stopping time `τ`. -/
protected theorem IsPurelyDiscontinuous.stopIndicator [OrderBot ι]
    (hX : IsPurelyDiscontinuous X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsPurelyDiscontinuous (MeasureTheory.stopIndicator τ X) 𝓕 P := by
  have hX' := hX.isAESquareIntegrable
  refine (hX'.stopIndicator hτ).mk_mem_orthogonal_continuousSquareIntegrable.1 <|
    (Submodule.mem_orthogonal _ _).2 fun Y hY ↦ ?_
  have hY' := Y.isSquareIntegrable.isAESquareIntegrable
  rw [← SquareIntegrable.mk_coeFn Y hY',
    ← SquareIntegrable.inner_mk_stopIndicator_left_eq_right hY' hX' hτ]
  refine (Submodule.mem_orthogonal _ _).1
    (hX'.mk_mem_orthogonal_continuousSquareIntegrable.2 hX) _ <|
    (mk_mem_continuousSquareIntegrable (hY'.stopIndicator hτ)).2 ?_
  filter_upwards [mem_continuousSquareIntegrable.1 hY] with ω h using h.stopIndicator τ

variable [𝓕.IsComplete P]

/-- The continuous part commutes with stopping at a stopping time:
`(X^τ)ᶜ = (Xᶜ)^τ`, up to indistinguishability. -/
theorem continuousPart_stoppedProcess [Nonempty ι] (hX : IsAESquareIntegrable X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    continuousPart (MeasureTheory.stoppedProcess X τ) 𝓕 P ≡ᵐ[P]
      MeasureTheory.stoppedProcess (continuousPart X 𝓕 P) τ := by
  refine ((hX.isPurelyDiscontinuous_discontinuousPart.stoppedProcess hτ).indist_continuousPart
    ((isSquareIntegrable_continuousPart X 𝓕 P).stoppedProcess hτ).isAESquareIntegrable ?_ ?_).symm
  · filter_upwards [ae_hasNoJumps_continuousPart X 𝓕 P] with ω h using h.stoppedProcess τ
  · refine ae_of_all _ fun ω t ↦ ?_
    simp [MeasureTheory.stoppedProcess, discontinuousPart_def]

/-- The purely discontinuous part commutes with stopping at a stopping time:
`(X^τ)ᵈ = (Xᵈ)^τ`, up to indistinguishability. -/
theorem discontinuousPart_stoppedProcess [Nonempty ι] (hX : IsAESquareIntegrable X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    discontinuousPart (MeasureTheory.stoppedProcess X τ) 𝓕 P ≡ᵐ[P]
      MeasureTheory.stoppedProcess (discontinuousPart X 𝓕 P) τ := by
  rw [discontinuousPart_def, discontinuousPart_def]
  exact (Indistinguishable.refl P _).sub (continuousPart_stoppedProcess hX hτ)

/-- The continuous part commutes with the operation `X ↦ 1_{τ > ⊥} X^τ`, up to
indistinguishability. -/
theorem continuousPart_stopIndicator [OrderBot ι] (hX : IsAESquareIntegrable X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    continuousPart (MeasureTheory.stopIndicator τ X) 𝓕 P ≡ᵐ[P]
      MeasureTheory.stopIndicator τ (continuousPart X 𝓕 P) := by
  refine ((hX.isPurelyDiscontinuous_discontinuousPart.stopIndicator hτ).indist_continuousPart
    ((isSquareIntegrable_continuousPart X 𝓕 P).stopIndicator hτ).isAESquareIntegrable ?_ ?_).symm
  · filter_upwards [ae_hasNoJumps_continuousPart X 𝓕 P] with ω h using h.stopIndicator τ
  · rw [← stopIndicator_add, continuousPart_add_discontinuousPart]

/-- The purely discontinuous part commutes with the operation `X ↦ 1_{τ > ⊥} X^τ`, up to
indistinguishability. -/
theorem discontinuousPart_stopIndicator [OrderBot ι] (hX : IsAESquareIntegrable X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    discontinuousPart (MeasureTheory.stopIndicator τ X) 𝓕 P ≡ᵐ[P]
      MeasureTheory.stopIndicator τ (discontinuousPart X 𝓕 P) := by
  rw [discontinuousPart_def, discontinuousPart_def, stopIndicator_sub]
  exact (Indistinguishable.refl P _).sub (continuousPart_stopIndicator hX hτ)

end TauCeti
