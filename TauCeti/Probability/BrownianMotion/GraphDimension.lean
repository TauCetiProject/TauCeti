/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.MeasureTheory.Measure.RieszCapacity
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import TauCeti.Analysis.Normed.Module.BoxCountingDimension
import TauCeti.Analysis.Normed.Module.HolderGraph
import TauCeti.MeasureTheory.Measure.Hausdorff.Capacity
import TauCeti.MeasureTheory.Measure.Hausdorff.RandomImage
import TauCeti.MeasureTheory.Measure.RieszCapacity.Interval
import TauCeti.Probability.BrownianMotion.Regularity
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Topology.Instances.NNReal

/-!
# The graph of linear Brownian motion has dimension three halves

Almost surely, for every set `I ⊆ ℝ≥0` of times with nonempty interior, the graph
`{(t, B t) | t ∈ I}` of a real Brownian motion `B` has Hausdorff dimension `3 / 2`. If `I` is
bounded, both box-counting dimensions of the graph are `3 / 2` as well. The null set does not
depend on `I`. The graph lies in `ℝ × ℝ` with the product metric, which is bi-Lipschitz equivalent
to the Euclidean one.

*Upper bound.* Almost every path is Hölder continuous of every exponent `γ < 1 / 2` on bounded sets
of times, and the graph of a `γ`-Hölder real function over a set `A` has upper box-counting
dimension at most `upperBoxDim A + (1 - γ)` (`HolderOnWith.upperBoxDim_graphOn_le`).

*Lower bound.* Let `μ` be a probability measure on the times and `1 < α`. The increment
`B t - B s` has density at most `(2 π |t - s|) ^ (-1 / 2)`, so the mean of the kernel
`max |t - s| |B t - B s| ^ (-α)` is at most a constant times `|t - s| ^ (-(α - 1 / 2))`. If `μ` has
finite `(α - 1 / 2)`-energy, then its image on the graph almost surely has finite `α`-energy, and
the graph has dimension at least `α` (`TauCeti.ae_le_dimH_image_of_capacity_ne_zero`). An open set
of times carries such a measure for every `α < 3 / 2`.

The exponent `3 / 2` is also where this method stops: for `a < b`, the lift of Lebesgue measure on
the bounded time interval `[a, b]` to the graph has finite expected `α`-energy exactly for
`α < 3 / 2`. For times at bounded distance, the increment `B t - B s` is at most `|t - s|` in
absolute value with probability of order `√|t - s|`, so a constant times
`|t - s| ^ (-(α - 1 / 2))` bounds the mean of the kernel from below too.

Boundedness of `I` is needed for the box-counting dimensions, which are infinite for a set that is
not totally bounded.

## Main results

* `ProbabilityTheory.IsBrownianReal.ae_forall_upperBoxDim_graph_le`: almost surely, for every
  `A ⊆ ℝ≥0`, the graph over `A` has upper box-counting dimension at most `upperBoxDim A + 1 / 2`.
* `ProbabilityTheory.IsPreBrownianReal.exists_lintegral_energy_map_graph_le`: the expected
  `α`-energy of the image of `μ` on the graph is at most a constant times the `(α - 1 / 2)`-energy
  of `μ`, for `1 < α`.
* `ProbabilityTheory.IsPreBrownianReal.exists_mul_energy_le_lintegral_energy_map_graph`: for times
  at bounded distance, it is also at least a constant times that energy, for every `α`.
* `ProbabilityTheory.IsBrownianReal.ae_le_dimH_graph_of_capacity_ne_zero`: if `A ⊆ ℝ≥0` has nonzero
  `(α - 1 / 2)`-capacity, where `1 < α`, then almost surely the graph over `A` has Hausdorff
  dimension at least `α`.
* `ProbabilityTheory.IsBrownianReal.lintegral_energy_map_graph_nnvolume_Icc_lt_top_iff`: for
  `a < b`, the image on the graph of Lebesgue measure on `[a, b]` has finite expected `α`-energy if
  and only if `α < 3 / 2`.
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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The mean of a power of the distance between the points of the graph at the times `s` and `t`, as
an integral against the law of the increment `B s - B t`. -/
private theorem IsPreBrownianReal.lintegral_edist_graph_rpow (hB : IsPreBrownianReal B P)
    (s t : ℝ≥0) (q : ℝ) :
    ∫⁻ ω, edist ((s : ℝ), B s ω) ((t : ℝ), B t ω) ^ q ∂P =
      ∫⁻ x, max (nnDist (s : ℝ) t : ℝ≥0∞) ‖x‖ₑ ^ q ∂gaussianReal 0 (nnDist (s : ℝ) t) := by
  have hmeas : Measurable fun x : ℝ ↦ max (nnDist (s : ℝ) t : ℝ≥0∞) ‖x‖ₑ ^ q := by fun_prop
  calc ∫⁻ ω, edist ((s : ℝ), B s ω) ((t : ℝ), B t ω) ^ q ∂P
      = ∫⁻ ω, max (nnDist (s : ℝ) t : ℝ≥0∞) ‖(B s - B t) ω‖ₑ ^ q ∂P := by
        have hst : edist (s : ℝ) t = nnDist (s : ℝ) t := eDist_nnDist _ _
        simp_rw [Prod.edist_eq, hst, Pi.sub_apply, eDist_eq_eNorm_sub]
    _ = _ := (hB.hasLaw_sub s t).lintegral_comp hmeas.aemeasurable

/-- **Mean Riesz kernel along the graph of Brownian motion.** For `1 < α`, the mean of the kernel
`edist · · ^ (-α)` between the points of the graph at the times `s` and `t` is at most a constant
multiple of `edist s t ^ (-(α - 1 / 2))`. -/
theorem IsPreBrownianReal.exists_lintegral_edist_graph_rpow_neg_le (hB : IsPreBrownianReal B P)
    {α : ℝ} (hα : 1 < α) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s t : ℝ≥0,
      ∫⁻ ω, edist ((s : ℝ), B s ω) ((t : ℝ), B t ω) ^ (-α) ∂P ≤
        C * edist s t ^ (-(α - 1 / 2)) := by
  obtain ⟨C, hC, h⟩ :=
    TauCeti.Probability.exists_lintegral_max_eNorm_rpow_neg_gaussianReal_le hα
  refine ⟨C, hC, fun s t ↦ ?_⟩
  rw [hB.lintegral_edist_graph_rpow, ← NNReal.isometry_coe.edist_eq, eDist_nnDist]
  exact h 0 _

/-- For times `s` and `t` at distance at most `V`, the mean of the kernel `edist · · ^ (-α)` between
the points of the graph at `s` and `t` is at least a nonzero constant multiple of
`edist s t ^ (-(α - 1 / 2))`. The constant does not depend on `α`, `s` or `t`. -/
theorem IsPreBrownianReal.exists_mul_edist_rpow_neg_le_lintegral_edist_graph
    (hB : IsPreBrownianReal B P) (V : ℝ≥0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ (α : ℝ) (s t : ℝ≥0), nnDist s t ≤ V →
      c * edist s t ^ (-(α - 1 / 2)) ≤
        ∫⁻ ω, edist ((s : ℝ), B s ω) ((t : ℝ), B t ω) ^ (-α) ∂P := by
  obtain ⟨c, hc, h⟩ :=
    TauCeti.Probability.exists_mul_rpow_neg_le_lintegral_max_eNorm_rpow_neg_gaussianReal V
  refine ⟨c, hc, fun α s t hst ↦ ?_⟩
  rw [hB.lintegral_edist_graph_rpow, ← NNReal.isometry_coe.edist_eq, eDist_nnDist]
  exact h α _ ((NNReal.isometry_coe.nnDist_eq s t).trans_le hst)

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
  exact lintegral_energy_map_le hG hC hkernel μ

/-- **Lower bound for the expected energy on the graph of Brownian motion.** Let `B` be a
pre-Brownian motion that is jointly measurable in time and chance, and let `μ` be an s-finite
measure on the times for which almost all pairs of times are at distance at most `V`. The image of
`μ` on the random graph has expected `α`-energy at least a nonzero constant multiple of
`energy (α - 1 / 2) μ`. The constant depends only on `V`. -/
theorem IsPreBrownianReal.exists_mul_energy_le_lintegral_energy_map_graph
    (hB : IsPreBrownianReal B P) (hBm : Measurable (Function.uncurry B)) (V : ℝ≥0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ (α : ℝ) (μ : Measure ℝ≥0) [SFinite μ],
      (∀ᵐ t ∂μ, ∀ᵐ s ∂μ, nnDist t s ≤ V) →
        c * energy (α - 1 / 2) μ ≤
          ∫⁻ ω, energy α (μ.map fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) ∂P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hG : Measurable (Function.uncurry fun (t : ℝ≥0) ω ↦ ((t : ℝ), B t ω)) :=
    (measurable_coe_nnreal_real.comp measurable_fst).prodMk hBm
  obtain ⟨c, hc, hkernel⟩ := hB.exists_mul_edist_rpow_neg_le_lintegral_edist_graph V
  refine ⟨c, hc, fun α μ _ hμ ↦ ?_⟩
  calc c * energy (α - 1 / 2) μ ≤ ∫⁻ t, ∫⁻ s, c * edist t s ^ (-(α - 1 / 2)) ∂μ ∂μ := by
        rw [energy_def]
        exact (lintegral_const_mul_le _ _).trans (lintegral_mono fun t ↦ lintegral_const_mul_le _ _)
    _ ≤ _ := by
        rw [TauCeti.lintegral_energy_map hG μ α]
        exact lintegral_mono_ae <| hμ.mono fun t ht ↦ lintegral_mono_ae <|
          ht.mono fun s hs ↦ hkernel α t s hs

/-- Two times in `[a, b]` are at distance at most `nnDist a b`. -/
private theorem nnDist_le_nnDist_of_mem_Icc {a b s t : ℝ≥0} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : nnDist s t ≤ nnDist a b := by
  rw [← NNReal.coe_le_coe, coe_nnDist, coe_nnDist]
  exact NNReal.dist_le_of_mem_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc ht)

/-- For `3 / 2 ≤ α` and `a < b`, the image of Lebesgue measure on `[a, b]` on the graph of a
jointly measurable pre-Brownian motion has infinite expected `α`-energy. -/
private theorem IsPreBrownianReal.lintegral_energy_map_graph_nnvolume_Icc_eq_top
    (hB : IsPreBrownianReal B P) (hBm : Measurable (Function.uncurry B)) {a b : ℝ≥0} (hab : a < b)
    {α : ℝ} (hα : 3 / 2 ≤ α) :
    ∫⁻ ω, energy α ((nnvolume.restrict (Icc a b)).map fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) ∂P = ∞ := by
  obtain ⟨c, hc, hle⟩ := hB.exists_mul_energy_le_lintegral_energy_map_graph hBm (nnDist a b)
  have h := hle α (nnvolume.restrict (Icc a b)) <|
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
      ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
        nnDist_le_nnDist_of_mem_Icc ht hs
  rwa [energy_nnvolume_restrict, NNReal.image_coe_Icc,
    energy_volume_restrict_Icc_eq_top (by linarith) (NNReal.coe_lt_coe.2 hab),
    ENNReal.mul_top hc, top_le_iff] at h

/-- For `α ≤ 0` and times `s` and `t` at distance at most `V`, the mean of the kernel
`edist · · ^ (-α)` between the points of the graph at `s` and `t` is bounded. -/
private theorem IsPreBrownianReal.exists_lintegral_edist_graph_rpow_neg_le_of_nonpos
    (hB : IsPreBrownianReal B P) {α : ℝ} (hα : α ≤ 0) (V : ℝ≥0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s t : ℝ≥0, nnDist s t ≤ V →
      ∫⁻ ω, edist ((s : ℝ), B s ω) ((t : ℝ), B t ω) ^ (-α) ∂P ≤ C := by
  obtain ⟨q, rfl⟩ : ∃ q, α = -q := ⟨-α, (neg_neg α).symm⟩
  have hq : 0 ≤ q := neg_nonpos.1 hα
  rw [neg_neg]
  refine ⟨V ^ q + ENNReal.ofReal ((2 * V) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / √Real.pi),
    by finiteness, fun s t hst ↦ ?_⟩
  rw [hB.lintegral_edist_graph_rpow]
  set v := nnDist (s : ℝ) t
  have hv : v ≤ V := (NNReal.isometry_coe.nnDist_eq s t).trans_le hst
  have hint : Integrable (fun x : ℝ ↦ |x| ^ q) (gaussianReal 0 v) := by
    simpa [ENNReal.toReal_ofReal hq] using
      (memLp_id_gaussianReal' (μ := 0) (v := v) (ENNReal.ofReal q) (by simp)).integrable_norm_rpow'
  have hmoment : ∫⁻ x, ‖x‖ₑ ^ q ∂gaussianReal 0 v =
      ENNReal.ofReal ((2 * v) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / √Real.pi) := by
    rw [← TauCeti.Probability.integral_abs_sub_rpow_gaussianReal 0 v (by linarith)]
    simp_rw [sub_zero]
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ by positivity)]
    simp_rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq]
  calc ∫⁻ x, max (v : ℝ≥0∞) ‖x‖ₑ ^ q ∂gaussianReal 0 v
      ≤ ∫⁻ x, ((v : ℝ≥0∞) ^ q + ‖x‖ₑ ^ q) ∂gaussianReal 0 v := by
        refine lintegral_mono fun x ↦ ?_
        rw [ENNReal.max_rpow hq]
        exact max_le le_self_add le_add_self
    _ = (v : ℝ≥0∞) ^ q +
          ENNReal.ofReal ((2 * v) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / √Real.pi) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hmoment]
    _ ≤ _ := by
        have := (Real.Gamma_pos_of_pos (by linarith : 0 < (q + 1) / 2)).le
        gcongr

/-- For `α < 3 / 2`, the image of Lebesgue measure on a bounded time interval `[a, b]` on the graph
of a jointly measurable pre-Brownian motion has finite expected `α`-energy. -/
private theorem IsPreBrownianReal.lintegral_energy_map_graph_nnvolume_Icc_lt_top
    (hB : IsPreBrownianReal B P) (hBm : Measurable (Function.uncurry B)) {a b : ℝ≥0} (hab : a ≤ b)
    {α : ℝ} (hα : α < 3 / 2) :
    ∫⁻ ω, energy α ((nnvolume.restrict (Icc a b)).map fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) ∂P < ∞ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  set μ := nnvolume.restrict (Icc a b) with hμ
  have hG : Measurable (Function.uncurry fun (t : ℝ≥0) ω ↦ ((t : ℝ), B t ω)) :=
    (measurable_coe_nnreal_real.comp measurable_fst).prodMk hBm
  have hGω (ω : Ω) : Measurable fun t : ℝ≥0 ↦ ((t : ℝ), B t ω) :=
    hG.comp (measurable_id.prodMk measurable_const)
  have hμu : μ univ ≠ ∞ := by
    rw [hμ, Measure.restrict_apply_univ, nnvolume_apply, NNReal.image_coe_Icc]
    exact measure_Icc_lt_top.ne
  rcases le_total α 0 with hα₀ | hα₀
  · -- the mean of the kernel is bounded
    obtain ⟨C, hC, hle⟩ :=
      hB.exists_lintegral_edist_graph_rpow_neg_le_of_nonpos hα₀ (nnDist a b)
    rw [TauCeti.lintegral_energy_map hG μ α]
    calc _ ≤ ∫⁻ _, ∫⁻ _, C ∂μ ∂μ :=
          setLIntegral_mono' measurableSet_Icc fun t ht ↦
            setLIntegral_mono' measurableSet_Icc fun s hs ↦ hle t s <|
              nnDist_le_nnDist_of_mem_Icc ht hs
      _ < ∞ := by simp only [lintegral_const]; finiteness
  -- compare with an exponent `β ∈ (1, 3 / 2)`
  obtain ⟨β, hβ, hβ'⟩ := exists_between (max_lt hα (by norm_num : (1 : ℝ) < 3 / 2))
  obtain ⟨C, hC, hle⟩ :=
    hB.exists_lintegral_energy_map_graph_le hBm ((le_max_right _ _).trans_lt hβ)
  have hfin : energy (β - 1 / 2) μ ≠ ∞ := by
    rw [energy_nnvolume_restrict, NNReal.image_coe_Icc,
      energy_volume_restrict_Icc (by linarith) (NNReal.coe_le_coe.2 hab)]
    exact ENNReal.ofReal_ne_top
  calc ∫⁻ ω, energy α (μ.map fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) ∂P
      ≤ ∫⁻ ω, (μ univ ^ 2 + energy β (μ.map fun t : ℝ≥0 ↦ ((t : ℝ), B t ω))) ∂P := by
        refine lintegral_mono fun ω ↦ (energy_le_measure_univ_sq_add_energy hα₀
          ((le_max_left _ _).trans hβ.le) _).trans_eq ?_
        rw [Measure.map_apply (hGω ω) .univ, preimage_univ]
    _ ≤ μ univ ^ 2 + C * energy (β - 1 / 2) μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ (μ := P), mul_one]
        gcongr
        exact hle μ
    _ < ∞ := by finiteness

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
      Prod.map (↑) id '' A.graphOn (B · ω) := by
    simp only [graphOn, image_image, Prod.map_apply, id_eq]
  rw [himage, hiso.upperBoxDim_image]
  obtain ⟨T, hT⟩ := (isBounded_iff_bddBelow_bddAbove.1 hA).2
  -- the bound at every Hölder exponent `γ < 1 / 2`
  have key (γ : ℝ≥0) (hγ : γ < 1 / 2) :
      upperBoxDim (A.graphOn (B · ω)) ≤ upperBoxDim A + (1 - γ) := by
    obtain ⟨C, hC⟩ := hω γ (by exact_mod_cast hγ) T
    simpa using (hC.mono fun t ht ↦ hT ht).upperBoxDim_graphOn_le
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
  -- a version `Y` of `B` with continuous paths, jointly measurable in time and chance
  obtain ⟨Y, hYm, hYc, -, hY, hYB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  have hYj : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hYc fun t ↦ (hYm t).measurable
  have hG : Measurable (Function.uncurry fun (t : ℝ≥0) ω ↦ ((t : ℝ), Y t ω)) :=
    (measurable_coe_nnreal_real.comp measurable_fst).prodMk hYj
  obtain ⟨C, hC, hkernel⟩ := hY.exists_lintegral_edist_graph_rpow_neg_le hα
  filter_upwards [ae_le_dimH_image_of_capacity_ne_zero hG hC hkernel hA, hYB] with ω hω hYω
  rwa [image_congr fun t _ ↦ by rw [← hYω t]]

/-- **The expected energy on the graph is finite exactly below `3 / 2`.** For every real `α`, the
image of Lebesgue measure on a nondegenerate time interval `[a, b]` under `t ↦ (t, B t)` has finite
expected `α`-energy if and only if `α < 3 / 2`. -/
theorem lintegral_energy_map_graph_nnvolume_Icc_lt_top_iff (hB : IsBrownianReal B P) {a b : ℝ≥0}
    (hab : a < b) {α : ℝ} :
    ∫⁻ ω, energy α ((nnvolume.restrict (Icc a b)).map fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) ∂P < ∞ ↔
      α < 3 / 2 := by
  -- a version `Y` of `B` with continuous paths, jointly measurable in time and chance
  obtain ⟨Y, hYm, hYc, -, hY, hYB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  have hYj : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hYc fun t ↦ (hYm t).measurable
  have hcongr :
      ∫⁻ ω, energy α ((nnvolume.restrict (Icc a b)).map fun t : ℝ≥0 ↦ ((t : ℝ), B t ω)) ∂P =
        ∫⁻ ω, energy α ((nnvolume.restrict (Icc a b)).map fun t : ℝ≥0 ↦ ((t : ℝ), Y t ω)) ∂P :=
    lintegral_congr_ae (hYB.mono fun ω hω ↦ by simp only [hω])
  rw [hcongr]
  refine ⟨fun h ↦ ?_, hY.lintegral_energy_map_graph_nnvolume_Icc_lt_top hYj hab.le⟩
  by_contra! hα
  exact h.ne (hY.lintegral_energy_map_graph_nnvolume_Icc_eq_top hYj hab hα)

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
        (NNReal.capacity_ne_zero_of_nonempty_interior
          ((isOpen_of_mem_countableBasis hU).interior_eq.symm ▸ nonempty_of_mem_countableBasis hU)
          (by linarith [hq.2]))] with ω hω _ _ using hω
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
    (hup J).trans (one_add_one_half ▸ add_le_add_left (NNReal.upperBoxDim_le_one_of_isBounded hJ) _)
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
