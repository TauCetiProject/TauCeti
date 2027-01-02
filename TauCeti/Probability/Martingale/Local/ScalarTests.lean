/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Martingale.Local.Dominated
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Martingale.ScalarTests
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.Path

/-!
# Scalar tests for vector-valued local martingales

Fix a filtration on which the measure is σ-finite. Let `N` be a strongly adapted process with càdlàg
paths and values in a Banach space, whose images under a family of continuous linear functionals
separating the points of the space are local martingales. This does not make `N` a local martingale
without a bound on `N` itself, since each functional comes with its own localizing sequence. It does
if the running supremum of the norm of `N` is locally integrable. Take a localizing sequence `τ n`
for the supremum and the processes `stopIndicator (τ n) N`, which are stopped at `τ n` and set to
zero where `τ n = ⊥`: all their images are dominated local martingales, hence martingales. The
functionals may be linear over `ℝ` or `ℂ`.

The counterpart for martingales is
`MeasureTheory.StronglyAdapted.martingale_of_separating_tests`.

## Main statements

* `MeasureTheory.StronglyAdapted.isLocalMartingale_of_separating_tests`: the criterion.

## Provenance

The argument, that the coordinates of the stopped process are dominated local martingales and hence
martingales, is adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/HilbertSemimartingale/Decomposition.lean` by Rémy Degenne, declaration
`IsQuasimartingale.isSemimartingale`. There it is used for the coordinates in a Hilbert basis inside
the proof for quasimartingales; here it is a criterion for any separating family of functionals and
any strongly adapted càdlàg process with locally integrable supremum.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal

namespace MeasureTheory.StronglyAdapted

variable {ι Ω E 𝕜 : Type*} [RCLike 𝕜] [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  {N : ι → Ω → E}

/-- **Scalar tests detect local martingales with locally integrable supremum.** For a filtration on
which the measure is σ-finite, let `N` be a strongly adapted process with càdlàg paths and values in
a Banach space, whose running supremum is locally integrable. If its images under all members of a
family of continuous linear functionals separating the points are local martingales, then `N` is a
local martingale. -/
theorem isLocalMartingale_of_separating_tests (hN : StronglyAdapted 𝓕 N)
    (hNc : ∀ ω, IsCadlag (N · ω)) (hsup : HasLocallyIntegrableSup N 𝓕 P)
    {Y : Set (StrongDual 𝕜 E)} (hY : ∀ x : E, (∀ φ ∈ Y, φ x = 0) → x = 0)
    (h : ∀ φ ∈ Y, IsLocalMartingale (fun t ω ↦ φ (N t ω)) 𝓕 P) : IsLocalMartingale N 𝓕 P := by
  obtain ⟨τ, hτ, hτN⟩ := locally_iff_stopIndicator.1 (hasLocallyIntegrableSup_iff.1 hsup)
  refine isLocalMartingale_iff.2 (locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩)
  set Z : ι → Ω → E := stopIndicator (τ n) N
  have hZ : StronglyAdapted 𝓕 Z :=
    hN.stopIndicator (fun ω ↦ (hNc ω).isRightContinuous) (hτ.isStoppingTime n)
  refine ⟨hZ.martingale_of_separating_tests
    (fun t ↦ (hτN n).integrable ((hZ t).mono (𝓕.le t)).aestronglyMeasurable) hY fun φ hφ ↦ ?_,
    isStable_iff_stopIndicator.1 𝓕.isStable_isCadlag N hNc _ (hτ.isStoppingTime n)⟩
  have hφZ : (fun t ω ↦ φ (Z t ω)) = stopIndicator (τ n) fun t ω ↦ φ (N t ω) :=
    (stopIndicator_comp (τ n) N φ (map_zero φ)).symm
  refine StronglyAdapted.martingale_of_locally_martingale_of_dominated
    (fun t ↦ φ.continuous.comp_stronglyMeasurable (hZ t)) ?_ fun t ↦ ?_
  · rw [hφZ]
    exact Locally.mono (fun _ hM ↦ hM.1)
      (isLocalMartingale_iff.1 ((h φ hφ).stopIndicator (hτ.isStoppingTime n)))
  · have hm := (hτN n).hasStronglyMeasurableSupProcess.measurable_biSup t
    have hfin := (hτN n).lintegral_biSup_lt_top t
    refine ⟨fun ω ↦ ‖φ‖ * (⨆ s ≤ t, ‖Z s ω‖ₑ).toReal,
      (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin.ne).const_mul _, ?_⟩
    filter_upwards [ae_lt_top hm hfin.ne] with ω hω s hs
    refine φ.le_opNorm_of_le ?_
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hω.ne (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖Z s ω‖ₑ) s hs)

end MeasureTheory.StronglyAdapted
