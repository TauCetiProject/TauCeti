/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.MeasureTheory.Measure.RieszCapacity
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.Normed.Module.HolderGraph
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Hausdorff.Capacity
import TauCeti.MeasureTheory.Measure.Hausdorff.Energy
import TauCeti.Probability.BrownianMotion.Regularity
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# The graph of linear Brownian motion has dimension three halves

Almost surely, for every set `I ⊆ ℝ≥0` of times with nonempty interior, the graph
`{(t, B t) | t ∈ I}` of a real Brownian motion `B` has Hausdorff dimension `3 / 2`. If `I` is
bounded, both box-counting dimensions of the graph are `3 / 2` as well. The null set does not
depend on `I`. The graph lies in `ℝ × ℝ` with the product metric, which is bi-Lipschitz equivalent
to the Euclidean one.

*Upper bound.* Almost every path is Hölder continuous of every exponent `γ < 1 / 2` on bounded sets
of times, and the graph of a `γ`-Hölder real function over a set `A` has upper box-counting
dimension at most `upperBoxDim A + (1 - γ)` (`HolderOnWith.upperBoxDim_graph_le`).

*Lower bound.* Let `μ` be a probability measure on the times and `1 < α`. The increment
`B t - B s` has density at most `(2 π |t - s|) ^ (-1 / 2)`, so the mean of the kernel
`max |t - s| |B t - B s| ^ (-α)` is at most a constant times `|t - s| ^ (-(α - 1 / 2))`. If `μ` has
finite `(α - 1 / 2)`-energy, then its image on the graph almost surely has finite `α`-energy, and
the graph has dimension at least `α`. An open set of times carries such a measure for every
`α < 3 / 2`.

Boundedness of `I` is needed for the box-counting dimensions, which are infinite for a set that is
not totally bounded.

## Main results

* `ProbabilityTheory.IsBrownianReal.ae_forall_upperBoxDim_graph_le`: almost surely, for every
  `A ⊆ ℝ≥0`, the graph over `A` has upper box-counting dimension at most `upperBoxDim A + 1 / 2`.
* `ProbabilityTheory.IsPreBrownianReal.exists_lintegral_energy_map_graph_le`: the expected
  `α`-energy of the image of `μ` on the graph is at most a constant times the `(α - 1 / 2)`-energy
  of `μ`, for `1 < α`.
* `ProbabilityTheory.IsBrownianReal.ae_le_dimH_graph_of_capacity_ne_zero`: if `A ⊆ ℝ≥0` has nonzero
  `(α - 1 / 2)`-capacity, where `1 < α`, then almost surely the graph over `A` has Hausdorff
  dimension at least `α`.
* `ProbabilityTheory.IsBrownianReal.ae_dimH_graph_eq`: the dimensions of the graph over a set of
  times with nonempty interior.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 6.4.3.
-/

public section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-- For `1 < α`, the kernel `max 1 |x| ^ (-α)` is integrable on the line. -/
private theorem lintegral_max_one_eNorm_rpow_neg_ne_top {α : ℝ} (hα : 1 < α) :
    ∫⁻ x : ℝ, max 1 ‖x‖ₑ ^ (-α) ≠ ∞ := by
  have hle (x : ℝ) : max 1 ‖x‖ₑ ^ (-α) ≤ 2 ^ α * ENNReal.ofReal ((1 + ‖x‖) ^ (-α)) := by
    have h : (1 + ‖x‖ₑ) / 2 ≤ max 1 ‖x‖ₑ := by
      refine ENNReal.div_le_of_le_mul ?_
      rw [mul_two]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    refine (ENNReal.rpow_le_rpow_of_nonpos h (by linarith)).trans_eq ?_
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_add zero_le_one
      (norm_nonneg x), ENNReal.ofReal_one, ofReal_norm, div_eq_mul_inv,
      ENNReal.mul_rpow_of_ne_top (by finiteness) (by simp), ENNReal.inv_rpow, ENNReal.rpow_neg 2,
      inv_inv, mul_comm]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact ENNReal.mul_ne_top (by finiteness)
    (finite_integral_one_add_norm (μ := volume) (by simpa using hα)).ne

/-- For `1 < α`, the mean of `max v |x| ^ (-α)` under the centred Gaussian law of variance `v` is
at most a constant multiple of `v ^ (-(α - 1 / 2))`. -/
private theorem exists_lintegral_max_eNorm_rpow_neg_gaussianReal_le {α : ℝ} (hα : 1 < α) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ v : ℝ≥0,
      ∫⁻ x, max (v : ℝ≥0∞) ‖x‖ₑ ^ (-α) ∂gaussianReal 0 v ≤
        C * (v : ℝ≥0∞) ^ (-(α - 1 / 2)) := by
  set K := ∫⁻ x : ℝ, max 1 ‖x‖ₑ ^ (-α) with hK
  have hKtop : K ≠ ∞ := lintegral_max_one_eNorm_rpow_neg_ne_top hα
  refine ⟨1 + K, by finiteness, fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · -- at variance `0` the right-hand side is infinite
    rw [ENNReal.coe_zero, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top (by simp)]
    exact le_top
  have hv' : (0 : ℝ) < v := by positivity
  have hv0 : (v : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hv
  have hdens (x : ℝ) : gaussianPDF 0 v x ≤ (v : ℝ≥0∞) ^ (-(1 / 2) : ℝ) := by
    refine (TauCeti.Probability.gaussianPDF_le 0 v x).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hv', Real.rpow_neg hv'.le,
      ← Real.sqrt_eq_rpow]
    gcongr
    nlinarith [Real.two_le_pi]
  -- the substitution `x = v y`
  have hscale : ∫⁻ x : ℝ, max (v : ℝ≥0∞) ‖x‖ₑ ^ (-α) = (v : ℝ≥0∞) ^ (1 - α) * K := by
    have h := Measure.lintegral_comp_inv_smul (volume : Measure ℝ)
      (fun x : ℝ ↦ max (1 : ℝ≥0∞) ‖x‖ₑ ^ (-α)) hv'.ne'
    rw [Module.finrank_self, pow_one, abs_of_pos hv', ENNReal.ofReal_coe_nnreal, ← hK] at h
    rw [sub_eq_neg_add, ENNReal.rpow_add _ _ hv0 ENNReal.coe_ne_top, ENNReal.rpow_one, mul_assoc,
      ← h, ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top (by finiteness), mul_max, mul_one,
      smul_eq_mul, eNorm_mul, eNorm_inv hv'.ne', NNReal.eNorm_eq, ← mul_assoc,
      ENNReal.mul_inv_cancel hv0 ENNReal.coe_ne_top, one_mul]
  calc ∫⁻ x, max (v : ℝ≥0∞) ‖x‖ₑ ^ (-α) ∂gaussianReal 0 v
      = ∫⁻ x, gaussianPDF 0 v x * max (v : ℝ≥0∞) ‖x‖ₑ ^ (-α) := by
        rw [gaussianReal_of_var_ne_zero 0 hv, lintegral_withDensity_eq_lintegral_mul _
          (measurable_gaussianPDF 0 v) (by fun_prop)]
        rfl
    _ ≤ ∫⁻ x : ℝ, (v : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * max (v : ℝ≥0∞) ‖x‖ₑ ^ (-α) := by
        gcongr with x
        exact hdens x
    _ = K * (v : ℝ≥0∞) ^ (-(α - 1 / 2)) := by
        rw [lintegral_const_mul' _ _ (by finiteness), hscale, ← mul_assoc,
          ← ENNReal.rpow_add _ _ hv0 ENNReal.coe_ne_top, mul_comm]
        ring_nf
    _ ≤ _ := by gcongr; exact le_add_self

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Mean Riesz kernel along the graph of Brownian motion.** For `1 < α`, the mean of the kernel
`edist · · ^ (-α)` between the points of the graph at the times `s` and `t` is at most a constant
multiple of `edist s t ^ (-(α - 1 / 2))`. -/
theorem IsPreBrownianReal.exists_lintegral_edist_graph_rpow_neg_le (hB : IsPreBrownianReal B P)
    {α : ℝ} (hα : 1 < α) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s t : ℝ≥0,
      ∫⁻ ω, edist ((s : ℝ), B s ω) ((t : ℝ), B t ω) ^ (-α) ∂P ≤
        C * edist s t ^ (-(α - 1 / 2)) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_max_eNorm_rpow_neg_gaussianReal_le hα
  refine ⟨C, hC, fun s t ↦ ?_⟩
  have hst : edist (s : ℝ) t = nnDist (s : ℝ) t := eDist_nnDist _ _
  have hmeas : Measurable fun x : ℝ ↦ max (nnDist (s : ℝ) t : ℝ≥0∞) ‖x‖ₑ ^ (-α) := by fun_prop
  calc ∫⁻ ω, edist ((s : ℝ), B s ω) ((t : ℝ), B t ω) ^ (-α) ∂P
      = ∫⁻ ω, max (nnDist (s : ℝ) t : ℝ≥0∞) ‖(B s - B t) ω‖ₑ ^ (-α) ∂P := by
        simp_rw [Prod.edist_eq, hst, Pi.sub_apply, eDist_eq_eNorm_sub]
    _ = ∫⁻ x, max (nnDist (s : ℝ) t : ℝ≥0∞) ‖x‖ₑ ^ (-α) ∂gaussianReal 0 (nnDist (s : ℝ) t) :=
        (hB.hasLaw_sub s t).lintegral_comp hmeas.aemeasurable
    _ ≤ C * edist s t ^ (-(α - 1 / 2)) := by
        rw [← NNReal.isometry_coe.edist_eq, hst]
        exact h _

/-- **Expected energy of a measure on the graph of Brownian motion.** Let `1 < α`, and let `B` be a
pre-Brownian motion that is jointly measurable in time and chance. The image on the random graph of
an s-finite measure `μ` on the times has expected `α`-energy at most a constant multiple of
`energy (α - 1 / 2) μ`. The constant does not depend on `μ`. -/
theorem IsPreBrownianReal.exists_lintegral_energy_map_graph_le (hB : IsPreBrownianReal B P)
    (hBm : Measurable (Function.uncurry B)) {α : ℝ} (hα : 1 < α) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (μ : Measure ℝ≥0) [SFinite μ],
      ∫⁻ ω, energy α (μ.map fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) ∂P ≤ C * energy (α - 1 / 2) μ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C, hC, hkernel⟩ := hB.exists_lintegral_edist_graph_rpow_neg_le hα
  refine ⟨C, hC, fun μ _ ↦ ?_⟩
  have hG : Measurable fun p : ℝ≥0 × Ω ↦ ((p.1 : ℝ), B p.1 p.2) :=
    (measurable_coe_nnreal_real.comp measurable_fst).prodMk hBm
  have hGω (ω : Ω) : Measurable fun t : ℝ≥0 ↦ ((t : ℝ), B t ω) :=
    hG.comp (measurable_id.prodMk measurable_const)
  simp_rw [energy_map (hGω _) μ]
  calc ∫⁻ ω, ∫⁻ t, ∫⁻ s, edist ((t : ℝ), B t ω) ((s : ℝ), B s ω) ^ (-α) ∂μ ∂μ ∂P
      = ∫⁻ t, ∫⁻ ω, ∫⁻ s, edist ((t : ℝ), B t ω) ((s : ℝ), B s ω) ^ (-α) ∂μ ∂P ∂μ :=
        lintegral_lintegral_swap (Measurable.lintegral_prod_right'
          (((hG.comp (measurable_fst.snd.prodMk measurable_fst.fst)).edist
            (hG.comp (measurable_snd.prodMk measurable_fst.fst))).pow_const _)).aemeasurable
    _ = ∫⁻ t, ∫⁻ s, ∫⁻ ω, edist ((t : ℝ), B t ω) ((s : ℝ), B s ω) ^ (-α) ∂P ∂μ ∂μ :=
        lintegral_congr fun t ↦ lintegral_lintegral_swap
          (((hG.comp (measurable_const.prodMk measurable_fst)).edist
            (hG.comp (measurable_snd.prodMk measurable_fst))).pow_const _).aemeasurable
    _ ≤ ∫⁻ t, ∫⁻ s, C * edist t s ^ (-(α - 1 / 2)) ∂μ ∂μ :=
        lintegral_mono fun t ↦ lintegral_mono fun s ↦ hkernel t s
    _ = C * energy (α - 1 / 2) μ := by simp_rw [lintegral_const_mul' _ _ hC, energy_def]

/-- An isometry preserves the upper box-counting dimension. -/
private theorem upperBoxDim_image_of_isometry {X Y : Type*} [EMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} (hf : Isometry f) (A : Set X) :
    upperBoxDim (f '' A) = upperBoxDim A :=
  eq_of_forall_ge_iff fun _ ↦ by simp only [upperBoxDim_le_iff, hf.coveringNumber_image]

/-- A bounded set of times has upper box-counting dimension at most one. -/
private theorem upperBoxDim_le_one_of_isBounded {A : Set ℝ≥0} (hA : Bornology.IsBounded A) :
    upperBoxDim A ≤ 1 := by
  obtain ⟨r, hr⟩ := (NNReal.isometry_coe.lipschitzWith.isBounded_image hA).subset_closedBall 0
  have hr' : (↑) '' A ⊆ closedBall (0 : ℝ) (r.toNNReal : ℝ) :=
    hr.trans (closedBall_subset_closedBall (Real.le_coe_toNNReal r))
  rw [← upperBoxDim_image_of_isometry NNReal.isometry_coe, ← ENNReal.coe_one]
  refine upperBoxDim_le_of_eventually_le_mul (C := 1 + 2 * r.toNNReal) (by finiteness) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  have h1 : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ := ENNReal.one_le_inv.2 (by exact_mod_cast hε.2)
  calc (coveringNumber ε (((↑) : ℝ≥0 → ℝ) '' A) : ℝ≥0∞)
      ≤ (1 + 2 * r.toNNReal / ε) ^ Module.finrank ℝ ℝ := coveringNumber_le_of_subset_closedBall hr'
    _ ≤ (1 + 2 * r.toNNReal) * (ε : ℝ≥0∞)⁻¹ ^ ((1 : ℝ≥0) : ℝ) := by
        rw [Module.finrank_self, pow_one, NNReal.coe_one, ENNReal.rpow_one, add_mul, one_mul,
          div_eq_mul_inv]
        gcongr

/-- Every open nonempty set of times has nonzero capacity in every dimension below one. -/
private theorem capacity_ne_zero_of_isOpen {U : Set ℝ≥0} (hU : IsOpen U) (hne : U.Nonempty) {s : ℝ}
    (hs : s < 1) : capacity s U ≠ 0 := by
  -- a compact subset `K` of `U` that is a neighbourhood of a positive time `x`
  obtain ⟨x, hxU, hx0⟩ := (dense_compl_singleton (0 : ℝ≥0)).inter_open_nonempty U hU hne
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hxU
  have hnhds : (↑) '' K ∈ 𝓝 (x : ℝ) := by
    have h1 : Real.toNNReal ⁻¹' K ∈ 𝓝 (x : ℝ) :=
      continuous_real_toNNReal.continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.1 hxK)
    filter_upwards [h1, Ioi_mem_nhds (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx0))] with y hy hy0
    exact ⟨_, hy, Real.coe_toNNReal y hy0.le⟩
  have h := capacity_ne_zero_of_lt_dimH (hK.image NNReal.continuous_coe) (t := s) (by
    rw [Real.dimH_of_mem_nhds hnhds]
    simpa using hs)
  rw [NNReal.isometry_coe.capacity_image NNReal.isClosedEmbedding_coe.measurableEmbedding] at h
  exact fun h0 ↦ h (nonpos_iff_eq_zero.1 (h0 ▸ capacity_mono hKU))

namespace IsBrownianReal

/-- **Upper bound for the dimension of Brownian graphs.** Almost surely, for every set `A` of
times, the graph of the path over `A` has upper box-counting dimension at most
`upperBoxDim A + 1 / 2`. This is trivial for unbounded `A`, where `upperBoxDim A = ∞`. -/
theorem ae_forall_upperBoxDim_graph_le (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ A : Set ℝ≥0,
      upperBoxDim ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' A) ≤ upperBoxDim A + 1 / 2 := by
  filter_upwards [hB.ae_exists_holderOnWith] with ω hω A
  by_cases hA : Bornology.IsBounded A
  swap
  · simp [upperBoxDim_eq_top_of_not_totallyBounded fun h ↦ hA h.isBounded]
  have hiso : Isometry (Prod.map ((↑) : ℝ≥0 → ℝ) (id : ℝ → ℝ)) :=
    NNReal.isometry_coe.prodMap isometry_id
  have himage : (fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' A =
      Prod.map (↑) id '' ((fun t : ℝ≥0 ↦ (t, B t ω)) '' A) := by
    rw [image_image]; rfl
  rw [himage, upperBoxDim_image_of_isometry hiso]
  obtain ⟨T, hT⟩ := (isBounded_iff_bddBelow_bddAbove.1 hA).2
  -- the bound at every Hölder exponent `γ < 1 / 2`
  have key (γ : ℝ≥0) (hγ : γ < 1 / 2) :
      upperBoxDim ((fun t : ℝ≥0 ↦ (t, B t ω)) '' A) ≤ upperBoxDim A + (1 - γ) := by
    obtain ⟨C, hC⟩ := hω γ (by exact_mod_cast hγ) T
    simpa using (hC.mono fun t ht ↦ hT ht).upperBoxDim_graph_le
  -- let `γ` increase to `1 / 2`
  have hlim : Tendsto (fun γ : ℝ≥0 ↦ upperBoxDim A + (1 - (γ : ℝ≥0∞))) (𝓝[<] (1 / 2))
      (𝓝 (upperBoxDim A + (1 - ((1 / 2 : ℝ≥0) : ℝ≥0∞)))) :=
    ((((ENNReal.continuous_sub_left ENNReal.one_ne_top).comp
      ENNReal.continuous_coe).const_add _).tendsto _).mono_left nhdsWithin_le_nhds
  have hhalf : (1 : ℝ≥0∞) - ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
    rw [ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat, one_div,
      ENNReal.one_sub_inv_two]
  have : (𝓝[<] (1 / 2 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, by positivity⟩
  rw [← hhalf]
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- **Lower bound for the dimension of Brownian graphs.** If `1 < α` and the set `A` of times has
nonzero `(α - 1 / 2)`-capacity, then almost surely the graph of the path over `A` has Hausdorff
dimension at least `α`. The set `A` need not be measurable, and the null set depends on `A`. -/
theorem ae_le_dimH_graph_of_capacity_ne_zero (hB : IsBrownianReal B P) {A : Set ℝ≥0} {α : ℝ}
    (hα : 1 < α) (hA : capacity (α - 1 / 2) A ≠ 0) :
    ∀ᵐ ω ∂P, ENNReal.ofReal α ≤ dimH ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' A) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨μ, hμ, hμA, hμE⟩ := capacity_ne_zero_iff.1 hA
  -- a version `Y` of `B` with continuous paths, jointly measurable in time and chance
  obtain ⟨Y, hYm, hYc, -, hY, hYB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  have hYj : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hYc fun t ↦ (hYm t).measurable
  set G : ℝ≥0 → Ω → ℝ × ℝ := fun t ω ↦ ((t : ℝ), Y t ω)
  have hGj : Measurable (Function.uncurry G) :=
    (measurable_coe_nnreal_real.comp measurable_fst).prodMk hYj
  have hG (ω : Ω) : Measurable (G · ω) := hGj.comp (measurable_id.prodMk measurable_const)
  have hen : Measurable fun ω ↦ energy α (μ.map (G · ω)) := by
    simp_rw [energy_map (hG _)]
    exact (Measurable.lintegral_prod_right' (((hGj.comp (measurable_fst.snd.prodMk
      measurable_fst.fst)).edist (hGj.comp (measurable_snd.prodMk
        measurable_fst.fst))).pow_const _)).lintegral_prod_right'
  -- the image of `μ` on the graph has finite expected `α`-energy
  obtain ⟨C, hC, hE⟩ := hY.exists_lintegral_energy_map_graph_le hYj hα
  filter_upwards [ae_lt_top hen (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hμE.ne) (hE μ)), hYB]
    with ω hω hYω
  have hgraph : (fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' A = (G · ω) '' A :=
    image_congr fun t _ ↦ by simp [G, hYω t]
  rw [hgraph]
  have hA0 : μ A ≠ 0 := fun h ↦ by simpa [h, hμA] using measure_univ_le_add_compl (μ := μ) A
  refine le_dimH_of_energy_ne_top (μ := μ.map (G · ω)) (fun h ↦ hA0 ?_) (by linarith)
    (energy_def α (μ.map (G · ω)) ▸ hω.ne)
  exact measure_mono_null (subset_preimage_image _ _)
    (nonpos_iff_eq_zero.1 (h ▸ Measure.le_map_apply (hG ω).aemeasurable _))

/-- The dimension `1` of an interval and the excess `1 / 2` of the graph add up to `3 / 2`. -/
private theorem one_add_one_half : (1 : ℝ≥0∞) + 1 / 2 = 3 / 2 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_div]

/-- Almost surely, the graph over every set of times with nonempty interior has Hausdorff dimension
at least `3 / 2`. -/
private theorem ae_three_half_le_dimH_graph (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ I : Set ℝ≥0, (interior I).Nonempty →
      3 / 2 ≤ dimH ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' I) := by
  -- work over a countable basis of open sets of times and at rational exponents
  have hlow : ∀ᵐ ω ∂P, ∀ U ∈ countableBasis ℝ≥0, ∀ q : ℚ, 1 < (q : ℝ) → (q : ℝ) < 3 / 2 →
      ENNReal.ofReal q ≤ dimH ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' U) := by
    refine (ae_ball_iff (countable_countableBasis ℝ≥0)).2 fun U hU ↦ ae_all_iff.2 fun q ↦ ?_
    by_cases hq : 1 < (q : ℝ) ∧ (q : ℝ) < 3 / 2
    · filter_upwards [hB.ae_le_dimH_graph_of_capacity_ne_zero hq.1
        (capacity_ne_zero_of_isOpen (isOpen_of_mem_countableBasis hU)
          (nonempty_of_mem_countableBasis hU) (by linarith [hq.2]))] with ω hω _ _ using hω
    · exact .of_forall fun _ h1 h2 ↦ absurd ⟨h1, h2⟩ hq
  filter_upwards [hlow] with ω hlow I hI
  obtain ⟨x, hx⟩ := hI
  obtain ⟨U, hU, -, hUI⟩ :=
    (isBasis_countableBasis ℝ≥0).exists_subset_of_mem_open hx isOpen_interior
  refine le_trans ?_ (dimH_mono (image_mono (hUI.trans interior_subset)))
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨q, -, hcq, hq⟩ := ENNReal.lt_iff_exists_rat_btwn.1
    (max_lt hc (one_add_one_half ▸ ENNReal.lt_add_right ENNReal.one_ne_top (by simp) :
      (1 : ℝ≥0∞) < 3 / 2))
  have h1 : 1 < (q : ℝ) := ENNReal.one_lt_ofReal.1 ((le_max_right _ _).trans_lt hcq)
  have h2 : (q : ℝ) < 3 / 2 := by
    have : (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 (this ▸ hq)).1
  exact ((le_max_left _ _).trans_lt hcq).trans_le (hlow U hU q h1 h2)

/-- **The dimension of the graph of linear Brownian motion.** Almost surely, for every set `I` of
times with nonempty interior, the graph of the path over `I` has Hausdorff dimension `3 / 2`, and
if `I` is bounded then both box-counting dimensions of the graph are `3 / 2`. -/
theorem ae_dimH_graph_eq (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ I : Set ℝ≥0, (interior I).Nonempty →
      dimH ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' I) = 3 / 2 ∧
      (Bornology.IsBounded I →
        lowerBoxDim ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' I) = 3 / 2 ∧
        upperBoxDim ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' I) = 3 / 2) := by
  filter_upwards [hB.ae_three_half_le_dimH_graph, hB.ae_forall_upperBoxDim_graph_le]
    with ω hlow hup I hI
  have hge := hlow I hI
  have hbdd (J : Set ℝ≥0) (hJ : Bornology.IsBounded J) :
      upperBoxDim ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' J) ≤ 3 / 2 :=
    (hup J).trans (one_add_one_half ▸ add_le_add_left (upperBoxDim_le_one_of_isBounded hJ) _)
  have hle : dimH ((fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' I) ≤ 3 / 2 := by
    have hcover : I ⊆ ⋃ n : ℕ, Iic (n : ℝ≥0) := fun t _ ↦ mem_iUnion.2 (exists_nat_ge t)
    refine (dimH_mono (image_mono hcover)).trans ?_
    rw [image_iUnion, dimH_iUnion]
    exact iSup_le fun n ↦ (dimH_le_upperBoxDim _).trans (hbdd _ (isBounded_iff_bddBelow_bddAbove.2
      ⟨OrderBot.bddBelow _, bddAbove_Iic⟩))
  refine ⟨le_antisymm hle hge, fun hI ↦ ?_⟩
  have hlu := lowerBoxDim_le_upperBoxDim (A := (fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) '' I)
  have hdl := hge.trans (dimH_le_lowerBoxDim _)
  exact ⟨le_antisymm (hlu.trans (hbdd I hI)) hdl, le_antisymm (hbdd I hI) (hdl.trans hlu)⟩

end IsBrownianReal

end ProbabilityTheory
