/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
-- Proof-only: the weighted layer cake `TauCeti.lintegral_mul_eq_lintegral_setLIntegral_ofReal_le`.
import TauCeti.MeasureTheory.Integral.LayerCake
-- Proof-only: `MonotoneOn.measurable_comp`.
import TauCeti.MeasureTheory.Function.Monotone
-- Proof-only: `TauCeti.mem_superlevel_of_norm_le`.
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Radially decreasing weights as mixtures of centred balls

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E`, and let `ρ` be
nonincreasing on `[0, ∞)` with values in `[0, ∞]`. Integration against the weight `y ↦ ρ ‖y‖` is a
positive mixture of integrals over balls about the origin: there are radii `r t`, one for each
level `t > 0`, such that

`∫⁻ y, ρ ‖y‖ * g y ∂μ = ∫⁻ t in Ioi 0, ∫⁻ y in B(0, r t), g y ∂μ`

for every measurable `g ≥ 0`. The radii depend on `ρ` but not on `g`. Taking `g = 1` expresses the
mass of the weight as `∫⁻ t in Ioi 0, μ (B(0, r t))`, so an estimate for the integrals of `g` over
centred balls that is proportional to their measures integrates to an estimate against the weight
with constant its mass. This is how bounds for averages over balls pass to convolutions with
radially decreasing kernels.

In general a radius may be infinite, for instance for a constant weight. If the weight has finite
mass, the radii can be taken to be real numbers.

## Main statements

* `AntitoneOn.exists_antitone_lintegral_mul_eq_lintegral_setLIntegral_eball`: the formula for every
  radially decreasing weight, with radii in `[0, ∞]` that are nonincreasing in the level.
* `AntitoneOn.exists_measurable_lintegral_mul_eq_lintegral_setLIntegral_ball`: the formula for a
  weight of finite mass, with real radii.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §2.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.3.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace AntitoneOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : ℝ → ℝ≥0∞}

/-- **A radially decreasing weight is a mixture of centred balls.** If `ρ` is nonincreasing on
`[0, ∞)`, then there are radii `r t ∈ [0, ∞]`, nonincreasing in the level `t`, such that

`∫⁻ y, ρ ‖y‖ * g y ∂μ = ∫⁻ t in Ioi 0, ∫⁻ y in B(0, r t), g y ∂μ`

for every a.e.-measurable `g ≥ 0`. The weight may take the value `∞`, and need not be integrable. -/
theorem exists_antitone_lintegral_mul_eq_lintegral_setLIntegral_eball
    (hρ : AntitoneOn ρ (Ici 0)) :
    ∃ r : ℝ → ℝ≥0∞, Antitone r ∧ ∀ g : E → ℝ≥0∞, AEMeasurable g μ →
      ∫⁻ y, ρ ‖y‖ * g y ∂μ = ∫⁻ t in Ioi 0, ∫⁻ y in eball 0 (r t), g y ∂μ := by
  -- The radius at level `t` is that of the largest centred ball inside the superlevel set `A t`.
  set A : ℝ → Set E := fun t => {y | ENNReal.ofReal t ≤ ρ ‖y‖}
  set r : ℝ → ℝ≥0∞ := fun t => sSup {s | eball 0 s ⊆ A t}
  have hball (t : ℝ) : A t =ᵐ[μ] eball 0 (r t) := by
    have hsub : eball 0 (r t) ⊆ A t := fun y hy => by
      obtain ⟨s, hs, hys⟩ := lt_sSup_iff.1 (mem_eball.1 hy)
      exact hs (mem_eball.2 hys)
    have hle (y : E) (hy : y ∈ A t) : edist y 0 ≤ r t := le_sSup fun z hz =>
      TauCeti.mem_superlevel_of_norm_le hρ t y hy z (by
        simpa only [mem_eball, edist_zero_right, eNorm_le_iff_norm_le] using (mem_eball.1 hz).le)
    -- The difference lies in the sphere of radius `r t`, which is null unless `E` is trivial.
    refine ae_eq_set.2 ⟨?_, by rw [sdiff_eq_empty.2 hsub, measure_empty]⟩
    rcases subsingleton_or_nontrivial E with hE | hE
    · have hempty : A t \ eball 0 (r t) = ∅ := by
        refine sdiff_eq_empty.2 fun y hy => ?_
        have htop : r t = ∞ := top_le_iff.1 (le_sSup fun z _ => Subsingleton.elim y z ▸ hy)
        rw [htop, eball_top]
        exact mem_univ y
      rw [hempty, measure_empty]
    · refine measure_mono_null (fun y hy => ?_) (Measure.addHaar_sphere μ 0 (r t).toReal)
      have hyr : edist y 0 = r t := (hle y hy.1).antisymm (not_lt.1 hy.2)
      rw [mem_sphere, dist_edist, hyr]
  -- `ρ` is monotone into the order dual of `ℝ≥0∞`, which carries the same measurable space.
  have hm : Measurable fun y : E => ρ ‖y‖ :=
    hρ.dual_right.measurable_comp (α := ℝ≥0∞ᵒᵈ) continuous_norm.measurable fun y => norm_nonneg y
  have hA : Antitone A := fun s t hst y hy => (ENNReal.ofReal_le_ofReal hst).trans hy
  refine ⟨r, fun s t hst => sSup_le_sSup fun u hu => Subset.trans hu (hA hst), fun g hg => ?_⟩
  rw [TauCeti.lintegral_mul_eq_lintegral_setLIntegral_ofReal_le μ hm.aemeasurable hg]
  exact lintegral_congr fun t => setLIntegral_congr (hball t)

/-- **A radially decreasing weight of finite mass is a mixture of balls of finite radius.** If `ρ`
is nonincreasing on `[0, ∞)` and `∫⁻ y, ρ ‖y‖ ∂μ < ∞`, then there are real radii `r t ≥ 0`,
measurable in the level `t`, such that

`∫⁻ y, ρ ‖y‖ * g y ∂μ = ∫⁻ t in Ioi 0, ∫⁻ y in B(0, r t), g y ∂μ`

for every a.e.-measurable `g ≥ 0`. The weight may take the value `∞`, for instance at the
origin. -/
theorem exists_measurable_lintegral_mul_eq_lintegral_setLIntegral_ball
    (hρ : AntitoneOn ρ (Ici 0)) (hmass : ∫⁻ y, ρ ‖y‖ ∂μ ≠ ∞) :
    ∃ r : ℝ → ℝ, Measurable r ∧ (∀ t, 0 ≤ r t) ∧ ∀ g : E → ℝ≥0∞, AEMeasurable g μ →
      ∫⁻ y, ρ ‖y‖ * g y ∂μ = ∫⁻ t in Ioi 0, ∫⁻ y in ball 0 (r t), g y ∂μ := by
  obtain ⟨R, hR, hmix⟩ :=
    hρ.exists_antitone_lintegral_mul_eq_lintegral_setLIntegral_eball (μ := μ)
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On the zero space every ball of positive radius is the whole space, so cap the radii at `1`.
    refine ⟨fun t => (min (R t) 1).toReal, (hR.measurable.min measurable_const).ennreal_toReal,
      fun t => ENNReal.toReal_nonneg, fun g hg => (hmix g hg).trans ?_⟩
    refine lintegral_congr fun t => ?_
    have hfin : min (R t) 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    rw [← eball_ofReal, ENNReal.ofReal_toReal hfin]
    congr 2
    ext y
    simp [Subsingleton.elim y 0]
  -- Testing the mixture with `g = 1` shows that almost every ball has finite measure.
  have hfin : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), μ (eball 0 (R t)) < ∞ := by
    refine ae_lt_top (Antitone.measurable fun s t hst => measure_mono (eball_subset_eball (hR hst)))
      ?_
    simpa using (hmix 1 aemeasurable_one).symm.trans_ne (by simpa using hmass)
  refine ⟨fun t => (R t).toReal, hR.measurable.ennreal_toReal, fun t => ENNReal.toReal_nonneg,
    fun g hg => (hmix g hg).trans (lintegral_congr_ae ?_)⟩
  filter_upwards [hfin] with t ht
  have htop : R t ≠ ∞ := fun h => by
    rw [h, eball_top, measure_univ_of_isAddLeftInvariant] at ht
    exact ht.ne rfl
  rw [← eball_ofReal, ENNReal.ofReal_toReal htop]

end AntitoneOn
