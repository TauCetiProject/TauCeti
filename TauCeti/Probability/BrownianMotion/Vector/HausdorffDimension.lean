/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.MeasureTheory.Measure.RieszCapacity
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct

import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Hausdorff.Capacity
import TauCeti.MeasureTheory.Measure.Hausdorff.Energy
import TauCeti.Probability.BrownianMotion.Vector.Regularity
import TauCeti.Probability.Distributions.Gaussian.NormMoments
import TauCeti.Probability.Process.Version
import TauCeti.Topology.MetricSpace.HausdorffDimension

/-!
# Brownian motion doubles the Hausdorff dimension of time sets

For a standard Brownian motion `W` in a finite-dimensional real inner-product space `E` of
dimension `d` (`TauCeti.Probability.IsBrownian W P`), this file proves McKean's dimension doubling
theorem: if `A ⊆ ℝ≥0` is σ-compact (for instance closed) and `2 dimH A ≤ d`, then almost surely
the image `W(A)` has Hausdorff dimension exactly `2 dimH A`.

*Upper bound.* Almost surely, simultaneously for every set of times `A ⊆ ℝ≥0`, the image `W(A)`
has Hausdorff dimension at most `2 dimH A`; the exceptional null set does not depend on `A`.
Almost every path is locally Hölder of every exponent `γ < 1 / 2`
(`TauCeti.Probability.IsBrownian.ae_exists_holderOnWith`), and a map that is locally Hölder of
every exponent below `1 / 2` at most doubles the Hausdorff dimension
(`TauCeti.dimH_image_le_of_locally_holder_on_of_lt`). The bound is not sharp when `2 dimH A`
exceeds `d`, since `dimH W(A) ≤ d`.

*Lower bound.* Let `μ` be a measure on the times with finite `α`-energy. Its image `ν_ω` under the
path of a jointly measurable version of `W` has expected `2α`-energy equal to the `α`-energy of
`μ` times the moment `∫⁻ x, ‖x‖ₑ ^ (-2α)` of a standard Gaussian vector, because `W t - W s` is
`√|t - s|` times a standard Gaussian vector
(`TauCeti.Probability.IsPreBrownian.lintegral_energy_map`). That moment is finite for `2α < d`
(`TauCeti.Probability.lintegral_enorm_rpow_stdGaussian`), so almost surely `ν_ω` has
finite `2α`-energy, and the energy criterion bounds the dimension of `W(A)` below by `2α` whenever
`A` has nonzero `α`-capacity. A σ-compact (for instance closed) set of times has nonzero
`α`-capacity for every `α < dimH A` (`IsSigmaCompact.capacity_ne_zero_of_lt_dimH`, transported
from `ℝ` by `Isometry.capacity_image`), and countably many rational `α` close the gap.

The null set of the lower bound depends on `A`: in dimension `d = 1` the zero set of the path is
mapped to a point.

## Main results

* `TauCeti.Probability.IsBrownian.ae_forall_dimH_image_le`: almost surely, for every `A ⊆ ℝ≥0`,
  `dimH ((W · ω) '' A) ≤ 2 * dimH A`.
* `TauCeti.Probability.IsPreBrownian.lintegral_energy_map`: the expected `2α`-energy of the image
  of a measure under a jointly measurable pre-Brownian path;
  `TauCeti.Probability.IsBrownian.lintegral_energy_map` is the same formula for a Brownian motion,
  without the assumption of joint measurability.
* `TauCeti.Probability.IsBrownian.ae_energy_map_lt_top`: if `2α < d`, the image of a measure of
  finite `α`-energy almost surely has finite `2α`-energy.
* `TauCeti.Probability.IsBrownian.ae_le_dimH_image_of_capacity_ne_zero`: if `2α < d` and `A` has
  nonzero `α`-capacity, then almost surely `2α ≤ dimH ((W · ω) '' A)`.
* `TauCeti.Probability.IsBrownian.ae_dimH_image_eq_two_mul`: **McKean's theorem**, for σ-compact
  (for instance closed) `A` with `2 dimH A ≤ d`, almost surely `dimH ((W · ω) '' A) = 2 * dimH A`.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Corollary 6.4.2 (p. 171) and Theorem 7.1.2 (p. 199).
* H. P. McKean, *Hausdorff–Besicovitch dimension of Brownian motion paths*, Duke Math. J. 22
  (1955), 229–234.
-/
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] {W : ℝ≥0 → Ω → E}

/-- **Uniform dimension bound for Brownian images.** Almost surely, simultaneously for every set
of times `A ⊆ ℝ≥0`, the image of `A` under the path of a Brownian motion in a finite-dimensional
real inner-product space has Hausdorff dimension at most `2 * dimH A`. -/
theorem IsBrownian.ae_forall_dimH_image_le [OpensMeasurableSpace E] (hW : IsBrownian W P) :
    ∀ᵐ ω ∂P, ∀ A : Set ℝ≥0, dimH ((W · ω) '' A) ≤ 2 * dimH A := by
  filter_upwards [hW.ae_exists_holderOnWith] with ω hω A
  have h2 : 2 * dimH A = dimH A / ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, div_eq_mul_inv, inv_inv, mul_comm]
  rw [h2]
  refine dimH_image_le_of_locally_holder_on_of_lt (by norm_num) fun γ _ hγ t _ ↦ ?_
  obtain ⟨C, hC⟩ := hω γ (by rw [one_div]; exact_mod_cast hγ) (t + 1)
  exact ⟨C, Iic (t + 1), mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)), hC⟩

section Lower

variable [BorelSpace E]

/-- Measurability of the inner integral in the energy of the image of a measure under a jointly
measurable process. -/
private lemma measurable_lintegral_edist_rpow (hWm : Measurable (Function.uncurry W))
    (μ : Measure ℝ≥0) [SFinite μ] (q : ℝ) :
    Measurable fun p : Ω × ℝ≥0 ↦ ∫⁻ s, edist (W p.2 p.1) (W s p.1) ^ q ∂μ :=
  Measurable.lintegral_prod_right' (((hWm.comp (measurable_fst.snd.prodMk measurable_fst.fst)).edist
    (hWm.comp (measurable_snd.prodMk measurable_fst.fst))).pow_const _)

/-- **Expected energy of a Brownian image measure.** For a pre-Brownian motion `W` in `E` that is
jointly measurable in time and chance, the image `μ.map (W · ω)` of an s-finite measure `μ` on the
times has expected `2α`-energy equal to `energy α μ` times the moment `∫⁻ x, ‖x‖ₑ ^ (-2α)` of a
standard Gaussian vector in `E`. -/
theorem IsPreBrownian.lintegral_energy_map (hW : IsPreBrownian W P)
    (hWm : Measurable (Function.uncurry W)) (μ : Measure ℝ≥0) [SFinite μ] (α : ℝ) :
    ∫⁻ ω, energy (2 * α) (μ.map (W · ω)) ∂P =
      energy α μ * ∫⁻ x, ‖x‖ₑ ^ (-(2 * α)) ∂stdGaussian E := by
  have := hW.isProbabilityMeasure
  have hpath (ω : Ω) : Measurable (W · ω) := hWm.comp (measurable_id.prodMk measurable_const)
  simp_rw [energy_map (hpath _) μ]
  rw [lintegral_lintegral_swap (measurable_lintegral_edist_rpow hWm μ _).aemeasurable]
  have hq : -(2 * α) / 2 = -α := by ring
  calc ∫⁻ t, ∫⁻ ω, ∫⁻ s, edist (W t ω) (W s ω) ^ (-(2 * α)) ∂μ ∂P ∂μ
      = ∫⁻ t, ∫⁻ s, ∫⁻ ω, edist (W t ω) (W s ω) ^ (-(2 * α)) ∂P ∂μ ∂μ :=
        lintegral_congr fun t ↦ lintegral_lintegral_swap
          (((hWm.comp (measurable_const.prodMk measurable_fst)).edist
            (hWm.comp (measurable_snd.prodMk measurable_fst))).pow_const _).aemeasurable
    _ = ∫⁻ t, ∫⁻ s, edist t s ^ (-α) * ∫⁻ x, ‖x‖ₑ ^ (-(2 * α)) ∂stdGaussian E ∂μ ∂μ := by
        simp_rw [hW.lintegral_edist_rpow, hq]
    _ = _ := by
        have hk : Measurable fun p : ℝ≥0 × ℝ≥0 ↦ edist p.1 p.2 ^ (-α) :=
          measurable_edist.pow_const _
        have hk' (t : ℝ≥0) : Measurable fun s ↦ edist t s ^ (-α) :=
          hk.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_congr fun t ↦ lintegral_mul_const _ (hk' t), lintegral_mul_const _
          hk.lintegral_prod_right', energy_def]

/-- A Brownian motion agrees almost surely, at all times at once, with a pre-Brownian motion that is
jointly measurable in time and chance. -/
private lemma IsBrownian.exists_measurable_uncurry_version (hW : IsBrownian W P) :
    ∃ Y : ℝ≥0 → Ω → E, IsPreBrownian Y P ∧ Measurable (Function.uncurry Y) ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = W t ω := by
  obtain ⟨Y, hYm, hYc, hYW⟩ := exists_stronglyMeasurable_continuous_indist
    (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable) hW.ae_continuous
  exact ⟨Y, hW.toIsPreBrownian.congr_indist hYW.symm,
    measurable_uncurry_of_continuous_of_measurable hYc fun t ↦ (hYm t).measurable, hYW⟩

/-- **Expected energy of a Brownian image measure.** The image `μ.map (W · ω)` of an s-finite
measure `μ` on the times under the path of a Brownian motion in `E` has expected `2α`-energy equal
to `energy α μ` times the moment `∫⁻ x, ‖x‖ₑ ^ (-2α)` of a standard Gaussian vector in `E`. -/
theorem IsBrownian.lintegral_energy_map (hW : IsBrownian W P) (μ : Measure ℝ≥0) [SFinite μ]
    (α : ℝ) :
    ∫⁻ ω, energy (2 * α) (μ.map (W · ω)) ∂P =
      energy α μ * ∫⁻ x, ‖x‖ₑ ^ (-(2 * α)) ∂stdGaussian E := by
  obtain ⟨Y, hY, hYj, hYW⟩ := hW.exists_measurable_uncurry_version
  rw [← hY.lintegral_energy_map hYj]
  exact lintegral_congr_ae (hYW.mono fun ω hω ↦ by simp only [hω])

/-- **Brownian images of measures of finite energy.** If `2α` is less than the dimension of `E` and
the measure `μ` on the times has finite `α`-energy, then almost surely the image of `μ` under the
path of a Brownian motion in `E` has finite `2α`-energy. The null set depends on `μ`. -/
theorem IsBrownian.ae_energy_map_lt_top (hW : IsBrownian W P) {μ : Measure ℝ≥0} [SFinite μ]
    {α : ℝ} (hαE : 2 * α < Module.finrank ℝ E) (hμ : energy α μ ≠ ∞) :
    ∀ᵐ ω ∂P, energy (2 * α) (μ.map (W · ω)) < ∞ := by
  have := hW.isProbabilityMeasure
  obtain ⟨Y, hY, hYj, hYW⟩ := hW.exists_measurable_uncurry_version
  have hen : Measurable fun ω ↦ energy (2 * α) (μ.map (Y · ω)) := by
    have hpath (ω : Ω) : Measurable (Y · ω) := hYj.comp (measurable_id.prodMk measurable_const)
    simp_rw [energy_map (hpath _)]
    exact (measurable_lintegral_edist_rpow hYj μ _).lintegral_prod_right'
  have hfin : ∀ᵐ ω ∂P, energy (2 * α) (μ.map (Y · ω)) < ∞ := ae_lt_top hen (by
    rw [hY.lintegral_energy_map hYj, lintegral_enorm_rpow_stdGaussian E (neg_lt_neg hαE)]
    exact ENNReal.mul_ne_top hμ ENNReal.ofReal_ne_top)
  filter_upwards [hfin, hYW] with ω hω hYWω
  simpa only [hYWω] using hω

/-- **Brownian images of sets of positive capacity.** If `2α` is less than the dimension of `E`
and the set of times `A` has nonzero `α`-capacity, then almost surely the image of `A` under the
path of a Brownian motion in `E` has Hausdorff dimension at least `2α`. The set `A` need not be
measurable, and the null set depends on `A`. -/
theorem IsBrownian.ae_le_dimH_image_of_capacity_ne_zero (hW : IsBrownian W P) {A : Set ℝ≥0}
    {α : ℝ} (hαE : 2 * α < Module.finrank ℝ E) (hA : capacity α A ≠ 0) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (2 * α) ≤ dimH ((W · ω) '' A) := by
  rcases le_or_gt α 0 with hα | hα
  · exact Filter.Eventually.of_forall fun _ ↦ by
      simp [ENNReal.ofReal_of_nonpos (by linarith : 2 * α ≤ 0)]
  obtain ⟨μ, hμ, hμA, hμE⟩ := capacity_ne_zero_iff.1 hA
  have hA0 : μ A ≠ 0 := fun h ↦ by simpa [h, hμA] using measure_univ_le_add_compl (μ := μ) A
  filter_upwards [hW.ae_energy_map_lt_top hαE hμE.ne, hW.ae_continuous] with ω hω hc
  refine le_dimH_of_energy_ne_top (μ := μ.map (W · ω)) (fun h ↦ hA0 ?_) (by linarith)
    (energy_def (2 * α) (μ.map (W · ω)) ▸ hω.ne)
  exact measure_mono_null (Set.subset_preimage_image _ _)
    (nonpos_iff_eq_zero.1 (h ▸ Measure.le_map_apply hc.measurable.aemeasurable _))

/-- **McKean's dimension doubling theorem.** If `A ⊆ ℝ≥0` is σ-compact (for instance closed) and
`2 dimH A` is at most the dimension of `E`, then almost surely the image of `A` under the path of
a Brownian motion in `E` has Hausdorff dimension exactly `2 * dimH A`. The null set depends on
`A`. -/
theorem IsBrownian.ae_dimH_image_eq_two_mul (hW : IsBrownian W P) {A : Set ℝ≥0}
    (hA : IsSigmaCompact A) (hAE : 2 * dimH A ≤ Module.finrank ℝ E) :
    ∀ᵐ ω ∂P, dimH ((W · ω) '' A) = 2 * dimH A := by
  have h : ∀ᵐ ω ∂P, ∀ q : ℚ, ENNReal.ofReal q < 2 * dimH A →
      ENNReal.ofReal q ≤ dimH ((W · ω) '' A) := by
    refine ae_all_iff.2 fun q ↦ ?_
    by_cases hq : ENNReal.ofReal q < 2 * dimH A
    swap
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hq
    have hα : ENNReal.ofReal ((q : ℝ) / 2) < dimH A := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
        ENNReal.div_lt_iff (by simp) (by simp), mul_comm]
      exact hq
    -- the σ-compact set `A` has positive `q / 2`-capacity, computed in `ℝ`
    have hcap : capacity ((q : ℝ) / 2) A ≠ 0 := by
      rw [← NNReal.isometry_coe.capacity_image NNReal.isClosedEmbedding_coe.measurableEmbedding]
      exact (hA.image NNReal.continuous_coe).capacity_ne_zero_of_lt_dimH
        (by rwa [NNReal.isometry_coe.dimH_image])
    have hαE : 2 * ((q : ℝ) / 2) < Module.finrank ℝ E := by
      have := hq.trans_le hAE
      rw [← ENNReal.ofReal_natCast] at this
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1
    filter_upwards [hW.ae_le_dimH_image_of_capacity_ne_zero hαE hcap] with ω hω _
    rwa [mul_div_cancel₀ _ two_ne_zero] at hω
  filter_upwards [hW.ae_forall_dimH_image_le, h] with ω hle hω
  refine le_antisymm (hle A) (le_of_forall_lt fun c hc ↦ ?_)
  obtain ⟨q, -, hcq, hqA⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
  exact hcq.trans_le (hω q hqA)

end Lower

end TauCeti.Probability
