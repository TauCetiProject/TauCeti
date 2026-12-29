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
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Process.Version
import TauCeti.Topology.MetricSpace.HausdorffDimension

/-!
# Brownian motion doubles the Hausdorff dimension of time sets

For a standard Brownian motion `W` in a finite-dimensional real inner-product space `E` of
dimension `d` (`TauCeti.Probability.IsBrownian W P`), this file proves McKean's dimension doubling
theorem: if `A ⊆ ℝ≥0` is σ-compact (for instance closed) and `2 dimH A ≤ d`, then almost surely
the image `W(A)` has Hausdorff dimension exactly `2 dimH A`. Without the condition on `d` the
dimension is `min (2 dimH A) d`. For `d ≥ 2` it follows that almost surely the image of every set of
times with nonempty interior has dimension `2`.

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
(`TauCeti.Probability.lintegral_enorm_rpow_stdGaussian_lt_top_iff`), so almost surely `ν_ω` has
finite `2α`-energy, and the energy criterion bounds the dimension of `W(A)` below by `2α` whenever
`A` has nonzero `α`-capacity. A σ-compact (for instance closed) set of times has nonzero
`α`-capacity for every `α < dimH A` (`IsSigmaCompact.capacity_ne_zero_of_lt_dimH`, transported
from `ℝ` by `Isometry.capacity_image`), and letting `α` increase to `min (dimH A) (d / 2)` gives the
bound.

The null set of the lower bound depends on `A`: in dimension `d = 1` the zero set of the path is
mapped to a point, although it almost surely has dimension `1 / 2`
(`ProbabilityTheory.IsBrownianReal.ae_exists_isClosed_dimH_image_ne_two_mul`).

*Sets of times with nonempty interior.* Such a set has dimension `1` and contains a member of any
basis of the topology of `ℝ≥0`. Applying the lower bound to one compact set with nonempty interior
inside each member of a countable basis gives a single null set outside which all these sets of
times have an image of dimension `min 2 d`. The interior cannot be replaced by density: the image
of a countable set is countable, of dimension `0`.

*Sets of times with nonempty interior.* Such a set has dimension `1` and contains a member of any
basis of the topology of `ℝ≥0`. Applying the lower bound to one compact set with nonempty interior
inside each member of a countable basis gives a single null set outside which all these sets of
times have an image of dimension `min 2 d`. The interior cannot be replaced by density: the image
of a countable set is countable, of dimension `0`.

*Sets of times with nonempty interior.* Such a set has dimension `1` and contains a member of any
basis of the topology of `ℝ≥0`. Applying the lower bound to one compact set with nonempty interior
inside each member of a countable basis gives a single null set outside which all these sets of
times have an image of dimension `min 2 d`. The interior cannot be replaced by density: the image
of a countable set is countable, of dimension `0`.

*Sets of times with nonempty interior.* Such a set has dimension `1` and contains a member of any
basis of the topology of `ℝ≥0`. Applying the lower bound to one compact set with nonempty interior
inside each member of a countable basis gives a single null set outside which all these sets of
times have an image of dimension `min 2 d`. The interior cannot be replaced by density: the image
of a countable set is countable, of dimension `0`.

*Sets of times with nonempty interior.* Such a set has dimension `1` and contains a member of any
basis of the topology of `ℝ≥0`. Applying the lower bound to one compact set with nonempty interior
inside each member of a countable basis gives a single null set outside which all these sets of
times have an image of dimension `min 2 d`. The interior cannot be replaced by density: the image
of a countable set is countable, of dimension `0`.

## Main results

* `TauCeti.Probability.IsBrownian.ae_forall_dimH_image_le`: almost surely, for every `A ⊆ ℝ≥0`,
  `dimH ((W · ω) '' A) ≤ 2 * dimH A`.
* `TauCeti.Probability.IsPreBrownian.lintegral_energy_map`: the expected `2α`-energy of the image
  of a measure under a jointly measurable pre-Brownian path.
* `TauCeti.Probability.IsBrownian.ae_le_dimH_image_of_capacity_ne_zero`: if `2α < d` and `A` has
  nonzero `α`-capacity, then almost surely `2α ≤ dimH ((W · ω) '' A)`.
* `TauCeti.Probability.IsBrownian.ae_dimH_image_eq_min`: for σ-compact (for instance closed) `A`,
  almost surely `dimH ((W · ω) '' A) = min (2 * dimH A) d`.
* `TauCeti.Probability.IsBrownian.ae_dimH_image_eq_two_mul`: **McKean's theorem**, for σ-compact
  (for instance closed) `A` with `2 dimH A ≤ d`, almost surely `dimH ((W · ω) '' A) = 2 * dimH A`.
* `TauCeti.Probability.IsBrownian.ae_forall_dimH_image_eq_min`: almost surely, for every `I ⊆ ℝ≥0`
  with nonempty interior, `dimH ((W · ω) '' I) = min 2 d`.
* `TauCeti.Probability.IsBrownian.ae_forall_dimH_image_eq_two`: if `d ≥ 2`, almost surely, for every
  `I ⊆ ℝ≥0` with nonempty interior, `dimH ((W · ω) '' I) = 2`.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Corollary 6.4.2 (p. 171), Theorem 6.4.3 (p. 172) and Theorem 7.1.2 (p. 199).
* H. P. McKean, *Hausdorff–Besicovitch dimension of Brownian motion paths*, Duke Math. J. 22
  (1955), 229–234.
-/
public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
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
  have := hW.isProbabilityMeasure
  obtain ⟨μ, hμ, hμA, hμE⟩ := capacity_ne_zero_iff.1 hA
  -- a version `Y` of `W` with continuous paths, jointly measurable in time and chance
  obtain ⟨Y, hYm, hYc, hYW⟩ := exists_stronglyMeasurable_continuous_indist
    (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable) hW.ae_continuous
  have hY : IsPreBrownian Y P := hW.toIsPreBrownian.congr_indist hYW.symm
  have hYj : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hYc fun t ↦ (hYm t).measurable
  have hpath (ω : Ω) : Measurable (Y · ω) := hYj.comp (measurable_id.prodMk measurable_const)
  -- the image of `μ` under the path has finite expected `2α`-energy
  have hE : 0 < Module.finrank ℝ E := by
    exact_mod_cast (by linarith : (0 : ℝ) < Module.finrank ℝ E)
  have hm : ∫⁻ x, ‖x‖ₑ ^ (-(2 * α)) ∂stdGaussian E < ∞ :=
    (lintegral_enorm_rpow_stdGaussian_lt_top_iff E hE _).2 (by linarith)
  have hen : Measurable fun ω ↦ energy (2 * α) (μ.map (Y · ω)) := by
    simp_rw [energy_map (hpath _)]
    exact (measurable_lintegral_edist_rpow hYj μ _).lintegral_prod_right'
  have hfin : ∀ᵐ ω ∂P, energy (2 * α) (μ.map (Y · ω)) < ∞ := ae_lt_top hen (by
    rw [hY.lintegral_energy_map hYj]
    exact ENNReal.mul_ne_top hμE.ne hm.ne)
  filter_upwards [hfin, hYW] with ω hω hYWω
  rw [← Set.image_congr fun t _ ↦ hYWω t]
  have hA0 : μ A ≠ 0 := fun h ↦ by simpa [h, hμA] using measure_univ_le_add_compl (μ := μ) A
  refine le_dimH_of_energy_ne_top (μ := μ.map (Y · ω)) (fun h ↦ hA0 ?_) (by linarith)
    (energy_def (2 * α) (μ.map (Y · ω)) ▸ hω.ne)
  exact measure_mono_null (Set.subset_preimage_image _ _)
    (nonpos_iff_eq_zero.1 (h ▸ Measure.le_map_apply (hpath ω).aemeasurable _))

/-- **Dimension of Brownian images.** If `A ⊆ ℝ≥0` is σ-compact (for instance closed), then almost
surely the image of `A` under the path of a Brownian motion in `E` has Hausdorff dimension
`2 * dimH A` or the dimension of `E`, whichever is smaller. The null set depends on `A`. -/
theorem IsBrownian.ae_dimH_image_eq_min (hW : IsBrownian W P) {A : Set ℝ≥0}
    (hA : IsSigmaCompact A) :
    ∀ᵐ ω ∂P, dimH ((W · ω) '' A) = min (2 * dimH A) (Module.finrank ℝ E) := by
  have h : ∀ᵐ ω ∂P, min (2 * dimH A) (Module.finrank ℝ E) ≤ dimH ((W · ω) '' A) := by
    rw [eventually_const_le_iff_forall_lt_eventually_const_lt]
    intro c hc
    obtain ⟨q, -, hcq, hq⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
    obtain ⟨hqA, hqE⟩ := lt_min_iff.1 hq
    have hα : ENNReal.ofReal (q / 2) < dimH A := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
        ENNReal.div_lt_iff (by simp) (by simp), mul_comm]
      exact hqA
    -- the σ-compact set `A` has positive `q / 2`-capacity, computed in `ℝ`
    have hcap : capacity (q / 2) A ≠ 0 := by
      rw [← NNReal.isometry_coe.capacity_image NNReal.isClosedEmbedding_coe.measurableEmbedding]
      exact (hA.image NNReal.continuous_coe).capacity_ne_zero_of_lt_dimH
        (by rwa [NNReal.isometry_coe.dimH_image])
    have hαE : 2 * (q / 2) < Module.finrank ℝ E := by
      rw [← ENNReal.ofReal_natCast] at hqE
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 hqE).1
    filter_upwards [hW.ae_le_dimH_image_of_capacity_ne_zero hαE hcap] with ω hω
    rw [mul_div_cancel₀ _ two_ne_zero] at hω
    exact hcq.trans_le hω
  filter_upwards [hW.ae_forall_dimH_image_le, h] with ω hle hω
  refine le_antisymm (le_min (hle A) ?_) hω
  exact Real.dimH_univ_eq_finrank E ▸ dimH_mono (subset_univ _)

/-- **McKean's dimension doubling theorem.** If `A ⊆ ℝ≥0` is σ-compact (for instance closed) and
`2 dimH A` is at most the dimension of `E`, then almost surely the image of `A` under the path of
a Brownian motion in `E` has Hausdorff dimension exactly `2 * dimH A`. The null set depends on
`A`. -/
theorem IsBrownian.ae_dimH_image_eq_two_mul (hW : IsBrownian W P) {A : Set ℝ≥0}
    (hA : IsSigmaCompact A) (hAE : 2 * dimH A ≤ Module.finrank ℝ E) :
    ∀ᵐ ω ∂P, dimH ((W · ω) '' A) = 2 * dimH A := by
  simpa only [min_eq_left hAE] using hW.ae_dimH_image_eq_min hA

/-- **Dimension of the Brownian range.** Almost surely, simultaneously for every set of times `I`
with nonempty interior, bounded or not, the image of `I` under the path of a Brownian motion in `E`
has Hausdorff dimension `2` or the dimension of `E`, whichever is smaller. -/
theorem IsBrownian.ae_forall_dimH_image_eq_min (hW : IsBrownian W P) :
    ∀ᵐ ω ∂P, ∀ I : Set ℝ≥0, (interior I).Nonempty →
      dimH ((W · ω) '' I) = min 2 (Module.finrank ℝ E : ℝ≥0∞) := by
  -- It suffices to bound the dimension below on the sets of a countable basis of `ℝ≥0`.
  have h : ∀ᵐ ω ∂P, ∀ U ∈ countableBasis ℝ≥0,
      min 2 (Module.finrank ℝ E : ℝ≥0∞) ≤ dimH ((W · ω) '' U) := by
    refine (ae_ball_iff (countable_countableBasis _)).2 fun U hU ↦ ?_
    obtain ⟨x, hx⟩ := nonempty_of_mem_countableBasis hU
    obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset (isOpen_of_mem_countableBasis hU) hx
    filter_upwards [hW.ae_dimH_image_eq_min hK.isSigmaCompact] with ω hω
    rw [Set.Nonempty.dimH_eq_one_of_interior ⟨x, hxK⟩, mul_one] at hω
    exact hω ▸ dimH_mono (image_mono hKU)
  filter_upwards [hW.ae_dimH_image_eq_min isSigmaCompact_univ, h] with ω huniv hω I ⟨x, hx⟩
  rw [Set.Nonempty.dimH_eq_one_of_interior (by simp), mul_one] at huniv
  refine le_antisymm (huniv ▸ dimH_mono (image_mono (subset_univ I))) ?_
  obtain ⟨U, hU, -, hUI⟩ :=
    (isBasis_countableBasis ℝ≥0).exists_subset_of_mem_open hx isOpen_interior
  exact (hω U hU).trans (dimH_mono (image_mono (hUI.trans interior_subset)))

/-- **The Brownian range has dimension two.** In dimension at least two, almost surely,
simultaneously for every set of times `I` with nonempty interior, bounded or not, the image of `I`
under the path of a Brownian motion has Hausdorff dimension `2`. -/
theorem IsBrownian.ae_forall_dimH_image_eq_two (hW : IsBrownian W P)
    (hE : 2 ≤ Module.finrank ℝ E) :
    ∀ᵐ ω ∂P, ∀ I : Set ℝ≥0, (interior I).Nonempty → dimH ((W · ω) '' I) = 2 := by
  simpa only [min_eq_left (Nat.ofNat_le_cast.2 hE : (2 : ℝ≥0∞) ≤ Module.finrank ℝ E)] using
    hW.ae_forall_dimH_image_eq_min

end Lower

end TauCeti.Probability
