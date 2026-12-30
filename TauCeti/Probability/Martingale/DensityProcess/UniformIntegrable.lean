/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LimitProcess

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Uniqueness
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.WithDensity.Trim.RNDeriv
import TauCeti.MeasureTheory.Measure.WithDensity.Trim.UniformIntegrable
import TauCeti.MeasureTheory.VectorMeasure.Basic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Probability.Martingale.Convergence.UniformIntegrable
import TauCeti.Probability.Martingale.WithDensity

/-!
# Absolute continuity and uniform integrability of a density process

Let `μ` and `ν` be finite measures on `Ω`, let `ℱ` be a filtration whose σ-algebras generate the
σ-algebra of `Ω`, and let `X t : Ω → ℝ≥0∞` be a density of `μ` with respect to `ν` on `ℱ t` for
every time `t`: it is `ℱ t`-measurable and `μ s = ∫⁻ ω in s, X t ω ∂ν` for every `ℱ t`-measurable
set `s`. So `μ` is absolutely continuous with respect to `ν` on every `ℱ t`. This does not imply
`μ ≪ ν`: for instance, the laws of two Brownian motions with different constant drifts are
equivalent on every bounded time interval and mutually singular on `[0, ∞)`.

This file proves that `μ ≪ ν` if and only if `X` is uniformly integrable for `ν`, and that `μ` and
`ν` have the same null sets if and only if moreover the limit of `X t` as `t → ∞` is positive
`ν`-almost everywhere. The time set may be any nonempty directed preorder, and the limit is taken in
measure. It is the terminal value `ℱ.limitProcess` if the time set is a linear order with a second
countable order topology, such as `ℝ≥0`, and `ν`-almost every path of the real-valued process
`fun t ω ↦ (X t ω).toReal` is right-continuous. That `X` is a martingale, which needs only that `ν`
is σ-finite on every `ℱ t`, is `MeasureTheory.martingale_toReal_of_forall_setLIntegral_eq`.

Two facts used here need no filtration. If `μ ≪ ν`, then `X t` is the conditional expectation of the
Radon–Nikodym derivative `μ.rnDeriv ν` given `ℱ t`
(`MeasureTheory.toReal_ae_eq_condExp_rnDeriv`), and `X` is uniformly integrable
(`MeasureTheory.uniformIntegrable_toReal_of_forall_setLIntegral_eq`).

For a filtration indexed by `ℕ`, the file `TauCeti/Probability/Martingale/DensityProcess.lean` gives
the Lebesgue decomposition of `μ` with respect to `ν` in terms of `limsup X n`, and criteria for
absolute continuity and singularity which do not mention uniform integrability.

## Main results

* `TauCeti.MeasureTheory.tendsto_eLpNorm_toReal_sub_rnDeriv`: if `μ ≪ ν` and the filtration
  generates the σ-algebra, the density process converges in `L¹(ν)` to `μ.rnDeriv ν`.
* `TauCeti.MeasureTheory.absolutelyContinuous_iff_uniformIntegrable`: `μ ≪ ν` if and only if the
  density process is uniformly integrable.
* `TauCeti.MeasureTheory.equivalent_iff_of_tendstoInMeasure` and
  `TauCeti.MeasureTheory.equivalent_iff_uniformIntegrable_and_limitProcess_pos`: `μ` and `ν` have
  the same null sets if and only if the density process is uniformly integrable with a positive
  limit.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Section 3.5.
* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999),
  Chapter VIII, Section 1.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} [IsFiniteMeasure μ]

section Preorder

variable [IsFiniteMeasure ν] [Preorder ι] {ℱ : Filtration ι mΩ} {X : ι → Ω → ℝ≥0∞}

/-- If the `ℱ t` generate the σ-algebra and `μ ≪ ν`, the density process of `μ` with respect to `ν`
converges in `L¹(ν)` to the Radon–Nikodym derivative `μ.rnDeriv ν`. -/
theorem tendsto_eLpNorm_toReal_sub_rnDeriv (hℱ : ⨆ t, ℱ t = mΩ)
    (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν) (hμν : μ ≪ ν) :
    Tendsto (fun t ↦ eLpNorm ((fun ω ↦ (X t ω).toReal) - fun ω ↦ (μ.rnDeriv ν ω).toReal) 1 ν)
      atTop (𝓝 0) := by
  have h := ℱ.tendsto_eLpNorm_condExp_iSup (P := ν) fun ω ↦ (μ.rnDeriv ν ω).toReal
  rw [hℱ, condExp_of_stronglyMeasurable le_rfl
    (μ.measurable_rnDeriv ν).ennreal_toReal.stronglyMeasurable
    Measure.integrable_toReal_rnDeriv] at h
  exact h.congr fun t ↦
    eLpNorm_congr_ae
      ((toReal_ae_eq_condExp_rnDeriv (ℱ.le t) (hXm t) (hX t) hμν).symm.sub .rfl)

variable [IsDirectedOrder ι]

/-- **Absolute continuity is uniform integrability of the density process.** Let `X t` be a density
of `μ` with respect to `ν` on `ℱ t` for every time `t`, where the `ℱ t` generate the σ-algebra. Then
`μ ≪ ν` if and only if `X` is uniformly integrable for `ν`. -/
theorem absolutelyContinuous_iff_uniformIntegrable [Nonempty ι] (hℱ : ⨆ t, ℱ t = mΩ)
    (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν) :
    μ ≪ ν ↔ UniformIntegrable (fun t ω ↦ (X t ω).toReal) 1 ν := by
  refine ⟨uniformIntegrable_toReal_of_forall_setLIntegral_eq ℱ.le hXm hX, fun hUI ↦ ?_⟩
  obtain ⟨Z, -, hZint, hZ, -⟩ :=
    (martingale_toReal_of_forall_setLIntegral_eq hXm hX).exists_ae_eq_condExp_of_uniformIntegrable
      (hasRNP_rclike ℝ) hUI
  -- The function `Z` which closes the martingale is a density of `μ` on every `ℱ t`.
  have key : ν.withDensityᵥ Z = μ.toSignedMeasure :=
    VectorMeasure.ext_of_iSup_eq ℱ.mono'.directed_le hℱ fun t s hs ↦ by
      have hXt : Measurable (X t) := (hXm t).mono (ℱ.le t) le_rfl
      rw [withDensityᵥ_apply hZint (ℱ.le t s hs),
        Measure.toSignedMeasure_apply_measurable (ℱ.le t s hs), measureReal_def, hX t s hs,
        ← integral_toReal hXt.aemeasurable (ae_lt_top hXt (hX t s hs ▸ measure_ne_top μ s)),
        ← setIntegral_condExp (ℱ.le t) hZint hs]
      exact integral_congr_ae (ae_restrict_of_ae (hZ t).symm)
  simpa only [key, Measure.variation_toSignedMeasure] using
    Measure.variation_withDensityᵥ_absolutelyContinuous ν Z

/-- **Equivalence of measures from a density process.** Let `X t` be a density of `μ` with respect
to `ν` on `ℱ t` for every time `t`, where the `ℱ t` generate the σ-algebra, and let `X t` converge
to `Z` in `ν`-measure as `t → ∞`. Then `μ` and `ν` have the same null sets if and only if `X` is
uniformly integrable for `ν` and `Z` is positive `ν`-almost everywhere. -/
theorem equivalent_iff_of_tendstoInMeasure [Nonempty ι] (hℱ : ⨆ t, ℱ t = mΩ)
    (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν) {Z : Ω → ℝ}
    (hZ : TendstoInMeasure ν (fun t ω ↦ (X t ω).toReal) atTop Z) :
    μ ≪ ν ∧ ν ≪ μ ↔
      UniformIntegrable (fun t ω ↦ (X t ω).toReal) 1 ν ∧ ∀ᵐ ω ∂ν, 0 < Z ω := by
  rw [← absolutelyContinuous_iff_uniformIntegrable hℱ hXm hX]
  refine and_congr_right fun h ↦ ?_
  have hlim := hZ.ae_eq_of_neBot <| tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero <|
    tendsto_eLpNorm_toReal_sub_rnDeriv hℱ hXm hX h
  rw [Measure.absolutelyContinuous_iff_ae_rnDeriv_pos]
  refine eventually_congr ?_
  filter_upwards [hlim, μ.rnDeriv_lt_top ν] with ω hω hlt
  rw [hω, ENNReal.toReal_pos_iff, and_iff_left hlt]

end Preorder

section RightContinuous

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [Nonempty ι] {ℱ : Filtration ι mΩ} {X : ι → Ω → ℝ≥0∞}

/-- **Equivalence of measures from a right-continuous density process.** Let the time set be a
nonempty linear order with a second countable order topology. Let `X t` be a density of `μ` with
respect to `ν` on `ℱ t` for every time `t`, where the `ℱ t` generate the σ-algebra, and let
`ν`-almost every path of the real-valued process `fun t ω ↦ (X t ω).toReal` be right-continuous.
Then `μ` and `ν` have the same null sets if and only if `X` is uniformly integrable for `ν` and the
terminal value of the real-valued process is positive `ν`-almost everywhere. -/
theorem equivalent_iff_uniformIntegrable_and_limitProcess_pos [IsFiniteMeasure ν]
    (hℱ : ⨆ t, ℱ t = mΩ) (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ t s, MeasurableSet[ℱ t] s → μ s = ∫⁻ ω in s, X t ω ∂ν)
    (hRC : ∀ᵐ ω ∂ν, IsRightContinuous fun t ↦ (X t ω).toReal) :
    μ ≪ ν ∧ ν ≪ μ ↔ UniformIntegrable (fun t ω ↦ (X t ω).toReal) 1 ν ∧
      ∀ᵐ ω ∂ν, 0 < ℱ.limitProcess (fun t ω ↦ (X t ω).toReal) ν ω := by
  -- A uniformly integrable `X` converges to its terminal value, so the previous theorem applies.
  have hM := martingale_toReal_of_forall_setLIntegral_eq hXm hX
  have hiff (hUI : UniformIntegrable (fun t ω ↦ (X t ω).toReal) 1 ν) :=
    equivalent_iff_of_tendstoInMeasure hℱ hXm hX <|
      tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero <|
      hM.tendsto_eLpNorm_limitProcess (hasRNP_rclike ℝ) hUI hRC ENNReal.one_ne_top <|
      memLp_one_iff_integrable.2 (hM.integrable_limitProcess (hasRNP_rclike ℝ) hUI hRC)
  exact ⟨fun h ↦ (hiff ((absolutelyContinuous_iff_uniformIntegrable hℱ hXm hX).1 h.1)).1 h,
    fun h ↦ (hiff h.1).2 h⟩

end RightContinuous

end TauCeti.MeasureTheory
