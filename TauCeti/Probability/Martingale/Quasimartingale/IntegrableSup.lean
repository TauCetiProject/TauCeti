/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.Quasimartingale.Basic
import TauCeti.Probability.Martingale.CountableStopping.Submartingale
import TauCeti.Probability.Martingale.Quasimartingale.Rao
import TauCeti.Probability.Process.LocalProperty.IntegrableSup
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StoppedValue

/-!
# Quasimartingales have locally integrable supremum

On a filtration satisfying the usual conditions, a real quasimartingale with càdlàg paths has
locally integrable supremum.

By Rao's decomposition, a real quasimartingale `X` agrees up to time `T` with a difference of two
supermartingales. Hence its values at the stopping times `ρ ≤ T` with countably many values are
bounded in `L¹`, and the criterion of `TauCeti.Probability.Process.LocalProperty.IntegrableSup`
applies.

## Main statements

* `TauCeti.IsQuasimartingale.locally_lintegral_biSup_eNorm_lt_top`: a real càdlàg quasimartingale
  has locally integrable supremum.

## References

* K. M. Rao, *Quasi-martingales*, Math. Scand. 24 (1969), 79–92.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter VIII, §2.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace TauCeti.IsQuasimartingale

section Bound

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ι mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ] {X : ι → Ω → ℝ}

/-- The values of a real quasimartingale at the stopping times bounded by `T` with countably many
values are bounded in `L¹`. -/
private theorem exists_lintegral_eNorm_stoppedValue_le (hX : IsQuasimartingale ℱ X P)
    (T : ι) : ∃ C < ∞, ∀ ρ, IsStoppingTime ℱ ρ → (range ρ).Countable → (∀ ω, ρ ω ≤ T) →
      ∫⁻ ω, ‖stoppedValue X ρ ω‖ₑ ∂P ≤ C := by
  obtain ⟨Y, Z, hY, hZ, -, -, hXYZ⟩ := hX.exists_supermartingale_sub T
  -- A supermartingale is bounded in `L¹` at the stopping times bounded by `T`.
  have hbound {W : ι → Ω → ℝ} (hW : Supermartingale W ℱ P) :
      ∃ C < ∞, ∀ ρ, IsStoppingTime ℱ ρ → (range ρ).Countable → (∀ ω, ρ ω ≤ T) →
        ∫⁻ ω, ‖stoppedValue W ρ ω‖ₑ ∂P ≤ C :=
    ⟨_, ENNReal.ofReal_lt_top, fun ρ hρ hc hρT ↦ by
      simpa only [stoppedValue_neg, Pi.neg_apply, eNorm_neg] using
        hW.neg.lintegral_eNorm_stoppedValue_le_of_countable_range hρ hc (r := ⊥)
          (ae_of_all _ fun _ ↦ bot_le) (ae_of_all _ hρT)⟩
  obtain ⟨C, hC, hYC⟩ := hbound hY
  obtain ⟨D, hD, hZD⟩ := hbound hZ
  refine ⟨C + D, ENNReal.add_lt_top.2 ⟨hC, hD⟩, fun ρ hρ hc hρT ↦ ?_⟩
  -- Up to time `T`, stopping `X` is stopping `X (min · T)`, which is a version of `Y - Z`.
  have hae : ∀ᵐ ω ∂P, stoppedValue X ρ ω = stoppedValue Y ρ ω - stoppedValue Z ρ ω := by
    filter_upwards [stoppedValue_ae_eq_of_countable_range hXYZ hc] with ω hω
    refine Eq.trans ?_ hω
    rw [stoppedValue, stoppedValue, min_eq_left
      ((WithTop.untopA_le_iff (ne_top_of_le_ne_top WithTop.coe_ne_top (hρT ω))).2 (hρT ω))]
  have hYmeas : AEStronglyMeasurable (stoppedValue Y ρ) P :=
    ((hY.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hρ hc).mono
      hρ.measurableSpace_le).aestronglyMeasurable
  calc ∫⁻ ω, ‖stoppedValue X ρ ω‖ₑ ∂P
      ≤ ∫⁻ ω, ‖stoppedValue Y ρ ω‖ₑ + ‖stoppedValue Z ρ ω‖ₑ ∂P :=
        lintegral_mono_ae (hae.mono fun ω hω ↦ hω ▸ eNorm_sub_le)
    _ = ∫⁻ ω, ‖stoppedValue Y ρ ω‖ₑ ∂P + ∫⁻ ω, ‖stoppedValue Z ρ ω‖ₑ ∂P :=
        lintegral_add_left' hYmeas.eNorm _
    _ ≤ C + D := add_le_add (hYC ρ hρ hc hρT) (hZD ρ hρ hc hρT)

end Bound

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
  [ℱ.IsRightContinuous] {P : Measure Ω} [IsFiniteMeasure P] [ℱ.IsComplete P] {X : ι → Ω → ℝ}

/-- On a filtration satisfying the usual conditions, a real quasimartingale with càdlàg paths has
locally integrable supremum: `⨆ s ≤ t, ‖X s‖ₑ` has locally a finite integral for every `t`. -/
theorem locally_lintegral_biSup_eNorm_lt_top (hX : IsQuasimartingale ℱ X P)
    (hc : ∀ ω, IsCadlag (X · ω)) :
    Locally (fun Y ↦ ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P < ∞) ℱ X P := by
  borelize ι
  refine (hX.stronglyAdapted.isStronglyProgressive_of_isRightContinuous fun ω ↦
    (hc ω).isRightContinuous).locally_lintegral_biSup_eNorm_lt_top_of_forall_finite_range
    (ae_of_all _ hc) fun t ↦ ?_
  obtain ⟨C, hC, h⟩ := hX.exists_lintegral_eNorm_stoppedValue_le t
  exact ⟨C, hC, fun ρ hρ hfin hρt ↦ h ρ hρ hfin.countable hρt⟩

end TauCeti.IsQuasimartingale
