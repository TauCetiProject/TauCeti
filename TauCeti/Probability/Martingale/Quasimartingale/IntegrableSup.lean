/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Quasimartingale.Basic
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.Probability.Martingale.Quasimartingale.StoppedValue
import TauCeti.Probability.Process.IntegrableSup.StoppedValue

/-!
# Quasimartingales have locally integrable supremum

For a measure which is σ-finite on the initial σ-algebra, a quasimartingale with values in a real
normed space has locally integrable supremum if its paths are right-continuous. The filtration need
be neither right-continuous nor complete.

The values of a right-continuous quasimartingale at bounded stopping times are integrable, and by
the maximal inequality almost every path is bounded on every interval `[⊥, t]`
(`TauCeti.Probability.Martingale.Quasimartingale.StoppedValue`), so the criterion for strongly
adapted processes with right-continuous locally bounded paths of
`TauCeti.Probability.Process.IntegrableSup.StoppedValue` applies.

## Main statements

* `TauCeti.IsQuasimartingale.ae_forall_bddAbove_norm_image_Iic`: almost every path of a
  right-continuous quasimartingale is bounded on every interval `(-∞, t]`.
* `TauCeti.IsQuasimartingale.hasLocallyIntegrableSup`: a quasimartingale with right-continuous paths
  has locally integrable supremum.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §10.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter VIII, §2.
-/

public section

open Filter MeasureTheory

namespace TauCeti.IsQuasimartingale

variable {ι Ω F : Type*} [TopologicalSpace ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {X : ι → Ω → F}

/-- Almost every path of a quasimartingale with values in a real normed space is bounded on every
interval `(-∞, t]`, if almost every path is right-continuous. Neither the measure nor the filtration
is restricted. -/
theorem ae_forall_bddAbove_norm_image_Iic [LinearOrder ι] [OrderBot ι] [OrderTopology ι]
    [SecondCountableTopology ι] {ℱ : Filtration ι mΩ} (hX : IsQuasimartingale ℱ X P)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂P, ∀ t, BddAbove ((fun s ↦ ‖X s ω‖) '' Set.Iic t) := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter ι)
  have h (n : ℕ) : ∀ᵐ ω ∂P, BddAbove ((fun s ↦ ‖X s ω‖) '' Set.Iic (u n)) := by
    obtain ⟨C, hC⟩ := hX.boundedVariation (u n)
    exact hX.stronglyAdapted.ae_bddAbove_norm_image_Iic (fun s _ ↦ hX.integrable s) hC
      (hc.mono fun ω hω t _ ↦ hω t)
  filter_upwards [ae_all_iff.2 h] with ω hω t
  obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop t).exists
  exact (hω n).mono (Set.image_mono (Set.Iic_subset_Iic.2 hn))

/-- For a measure which is σ-finite on the initial σ-algebra, a quasimartingale with values in a
real normed space has locally integrable supremum if its paths are right-continuous. The filtration
need not be right-continuous. -/
theorem hasLocallyIntegrableSup [ConditionallyCompleteLinearOrderBot ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] {ℱ : Filtration ι mΩ}
    [SigmaFinite (P.trim (ℱ.le ⊥))] (hX : IsQuasimartingale ℱ X P)
    (hc : ∀ ω, IsRightContinuous (X · ω)) : HasLocallyIntegrableSup X ℱ P := by
  refine hX.stronglyAdapted.hasLocallyIntegrableSup_of_integrable_stoppedValue hc
    ((hX.ae_forall_bddAbove_norm_image_Iic (ae_of_all _ hc)).mono fun ω hω t ↦
      (hω t).mono (Set.image_mono Set.Icc_subset_Iic_self)) fun t τ hτ hτt ↦ ?_
  obtain ⟨C, hC⟩ := hX.boundedVariation t
  exact (hX.stronglyAdapted.integrable_and_integral_norm_stoppedValue_le
    (fun s _ ↦ hX.integrable s) hC hτ (ae_of_all _ hτt)
    (ae_of_all _ fun ω ↦ continuousWithinAt_Ioi_iff_Ici.1 (hc ω _))).1

end TauCeti.IsQuasimartingale
