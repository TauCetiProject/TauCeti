/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Topology.ContinuousMap.Bounded.LipschitzApprox

/-!
# Slutsky's lemma on varying probability spaces

Let `X i` and `Y i` be random elements of a pseudometric space `E`, defined on probability spaces
`(Ω i, μ i)` that may vary with the index `i`, and let `l` be any filter on the indices. If
`X i → Z` in distribution and `dist (Y i) (X i) → 0` in probability, with `Y i` almost everywhere
measurable, then `Y i → Z` in distribution (van der Vaart, Theorem 2.7 (iv), p. 10). The
distance `dist (Y i) (X i)` need not be measurable: convergence in probability is measured by the
outer measure (`TauCeti.TendstoInProbability`). With a constant `c`, `Y i → Z` in distribution and
`W i → c` in probability give the joint convergence `(Y i, W i) → (Z, c)` (van der Vaart,
Theorem 2.7 (v)), and a family converging in distribution is bounded in probability.

Mathlib's `MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub` and
`MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const` are the fixed-space,
second-countable forms along countably generated filters. Here the filter is arbitrary: for a
bounded Lipschitz `f`, `|∫ f(Y i) - ∫ f(X i)| ≤ L δ + 2‖f‖ μ i {δ ≤ dist (Y i) (X i)}`, and a
bounded continuous function is approximated from below and above by bounded Lipschitz functions
(`BoundedContinuousFunction.exists_seq_lipschitzWith_le_tendsto`), which needs no countability.

## Main results

* `MeasureTheory.TendstoInDistribution.of_forall_lipschitzWith_integral_tendsto`: convergence in
  distribution on varying spaces, along any filter, from bounded Lipschitz test functions.
* `MeasureTheory.TendstoInDistribution.of_tendstoInProbability_dist`: Slutsky's lemma on varying
  spaces.
* `MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInProbability`: the joint form with a
  constant limit.
* `MeasureTheory.TendstoInDistribution.isBoundedInProbabilityAlong`: convergence in distribution
  implies boundedness in probability.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 2.7,
  p. 10, and §2.2, pp. 12–13.
-/

public section

open Filter Topology BoundedContinuousFunction TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
  [IsProbabilityMeasure μ'] {l : Filter ι}

section Slutsky

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The integrals of a bounded Lipschitz function along two families whose distance tends to `0`
in probability become asymptotically equal. -/
private theorem tendsto_integral_sub_integral_of_lipschitzWith
    {X Y : ∀ i, Ω i → E} (hX : ∀ i, AEMeasurable (X i) (μ i))
    (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hXY : TendstoInProbability μ (fun i ω ↦ dist (Y i ω) (X i ω)) l 0) (g : E →ᵇ ℝ) {K : ℝ≥0}
    (hg : LipschitzWith K g) :
    Tendsto (fun i ↦ ∫ ω, g (Y i ω) ∂μ i - ∫ ω, g (X i ω) ∂μ i) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set δ := ε / (2 * (K + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  set η := ε / (4 * (‖g‖ + 1)) with hηdef
  have hη : 0 < η := by positivity
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (tendstoInProbability_iff_dist.1 hXY δ hδ)
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)] with i hi
  -- the deviation event and a measurable hull of it with the same mass
  set S := toMeasurable (μ i) {ω | δ ≤ dist (dist (Y i ω) (X i ω)) 0}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hint (V : Ω i → E) (hV : AEMeasurable V (μ i)) : Integrable (fun ω ↦ g (V ω)) (μ i) :=
    (g.integrable _).comp_aemeasurable hV
  have hpt (ω : Ω i) : ‖g (Y i ω) - g (X i ω)‖ ≤ K * δ + S.indicator (fun _ ↦ 2 * ‖g‖) ω := by
    rw [← dist_eq_norm]
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have := g.dist_le_two_norm (Y i ω) (X i ω)
      have : 0 ≤ (K : ℝ) * δ := by positivity
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hlt : dist (Y i ω) (X i ω) < δ := by
        by_contra! hge
        exact hω (subset_toMeasurable _ _ (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg]))
      exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hlt.le K.coe_nonneg)
  have hmass : (μ i).real S ≤ η := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hη.le hi
  rw [dist_zero_right, ← integral_sub (hint _ (hY i)) (hint _ (hX i))]
  calc ‖∫ ω, g (Y i ω) - g (X i ω) ∂μ i‖
      ≤ ∫ ω, (K * δ + S.indicator (fun _ ↦ 2 * ‖g‖) ω) ∂μ i :=
        norm_integral_le_of_norm_le ((integrable_const _).add
          ((integrable_const _).indicator hS)) (ae_of_all _ hpt)
    _ = K * δ + (μ i).real S * (2 * ‖g‖) := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hS),
          integral_const, integral_indicator_const _ hS, probReal_univ, one_smul, smul_eq_mul]
    _ < ε := by
        have hK : (K : ℝ) * δ < ε / 2 := by
          rw [hδdef, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [K.coe_nonneg]
        have hG : η * (2 * ‖g‖) < ε / 2 := by
          rw [hηdef, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [norm_nonneg g]
        nlinarith [mul_le_mul_of_nonneg_right hmass (by positivity : (0 : ℝ) ≤ 2 * ‖g‖)]

/-- **Convergence in distribution from bounded Lipschitz test functions**, along any filter and on
varying spaces. If the integrals of every bounded Lipschitz function along `Y i` converge to its
integral along `Z`, then `Y i → Z` in distribution. -/
theorem TendstoInDistribution.of_forall_lipschitzWith_integral_tendsto {Y : ∀ i, Ω i → E}
    {Z : Ω' → E} (hY : ∀ i, AEMeasurable (Y i) (μ i)) (hZ : AEMeasurable Z μ')
    (h : ∀ (g : E →ᵇ ℝ) (K : ℝ≥0), LipschitzWith K g →
      Tendsto (fun i ↦ ∫ ω, g (Y i ω) ∂μ i) l (𝓝 (∫ ω, g (Z ω) ∂μ'))) :
    TendstoInDistribution Y l Z μ μ' := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY hZ]
  -- the lower bound, through Lipschitz approximations from below
  have key (f : E →ᵇ ℝ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l, ∫ ω, f (Z ω) ∂μ' - ε < ∫ ω, f (Y i ω) ∂μ i := by
    obtain ⟨g, hglip, hgf, hglow, hgt⟩ := f.exists_seq_lipschitzWith_le_tendsto
    have hconv : Tendsto (fun n ↦ ∫ ω, g n (Z ω) ∂μ') atTop (𝓝 (∫ ω, f (Z ω) ∂μ')) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ ((g n).continuous.measurable.comp_aemeasurable hZ).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le.2 ⟨hglow n _, (hgf n _).trans (f.apply_le_norm _)⟩)
        (ae_of_all _ fun ω ↦ hgt (Z ω))
    obtain ⟨n, hn⟩ := (hconv.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).exists
    filter_upwards [(h (g n) _ (hglip n)).eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos hε)))] with i hi
    have : ∫ ω, g n (Y i ω) ∂μ i ≤ ∫ ω, f (Y i ω) ∂μ i :=
      integral_mono ((g n).integrable _ |>.comp_aemeasurable (hY i))
        ((f.integrable _).comp_aemeasurable (hY i)) fun ω ↦ hgf n _
    linarith
  refine fun f ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [key f _ (sub_pos.2 ha)] with i hi
    linarith
  · filter_upwards [key (-f) _ (sub_pos.2 ha)] with i hi
    simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg] at hi
    linarith

/-- **Slutsky's lemma on varying spaces** (van der Vaart, Theorem 2.7 (iv)). If `X i → Z` in
distribution and `dist (Y i) (X i) → 0` in probability along any filter, with every `Y i` almost
everywhere measurable, then `Y i → Z` in distribution. The distance need not be measurable. -/
theorem TendstoInDistribution.of_tendstoInProbability_dist {X Y : ∀ i, Ω i → E} {Z : Ω' → E}
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) (hXZ : TendstoInDistribution X l Z μ μ')
    (hXY : TendstoInProbability μ (fun i ω ↦ dist (Y i ω) (X i ω)) l 0) :
    TendstoInDistribution Y l Z μ μ' := by
  have hX := hXZ.forall_aemeasurable
  have hZ := hXZ.aemeasurable_limit
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX hZ] at hXZ
  refine .of_forall_lipschitzWith_integral_tendsto hY hZ fun g K hg ↦ ?_
  simpa using (tendsto_integral_sub_integral_of_lipschitzWith hX hY hXY g hg).add (hXZ g)

end Slutsky

/-- **Slutsky's lemma, joint form** (van der Vaart, Theorem 2.7 (v)). If `Y i → Z` in
distribution and `W i → c` in probability for a constant `c`, with every `W i` almost everywhere
measurable, then `(Y i, W i) → (Z, c)` in distribution, along any filter. One of the two spaces
is second countable, so that the product σ-algebra contains the open sets of `E × F`. -/
theorem TendstoInDistribution.prodMk_of_tendstoInProbability {E F : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [PseudoMetricSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopologyEither E F]
    {Y : ∀ i, Ω i → E} {W : ∀ i, Ω i → F} {Z : Ω' → E} {c : F}
    (hYZ : TendstoInDistribution Y l Z μ μ') (hW : ∀ i, AEMeasurable (W i) (μ i))
    (hWc : TendstoInProbability μ W l c) :
    TendstoInDistribution (fun i ω ↦ (Y i ω, W i ω)) l (fun ω ↦ (Z ω, c)) μ μ' := by
  have hY := hYZ.forall_aemeasurable
  have hZ := hYZ.aemeasurable_limit
  -- first `(Y i, c) → (Z, c)`, by composing test functions with `y ↦ (y, c)`
  have hc : TendstoInDistribution (fun i ω ↦ (Y i ω, c)) l (fun ω ↦ (Z ω, c)) μ μ' := by
    rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun i ↦ (hY i).prodMk aemeasurable_const) (hZ.prodMk aemeasurable_const)]
    rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY hZ] at hYZ
    exact fun h ↦ hYZ (h.compContinuous ⟨fun y ↦ (y, c), by fun_prop⟩)
  refine hc.of_tendstoInProbability_dist (fun i ↦ (hY i).prodMk (hW i)) ?_
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  simpa only [Prod.dist_eq, dist_self, dist_nonneg, sup_of_le_right, Real.dist_eq, sub_zero,
    abs_dist] using tendstoInProbability_iff_dist.1 hWc ε hε

/-- **Convergence in distribution implies boundedness in probability.** If `X i → Z` in
distribution along `l`, then `X` is bounded in probability along `l`. -/
theorem TendstoInDistribution.isBoundedInProbabilityAlong {E : Type*}
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ∀ i, Ω i → E} {Z : Ω' → E} (h : TendstoInDistribution X l Z μ μ') :
    IsBoundedInProbabilityAlong μ X l := by
  refine isBoundedInProbabilityAlong_iff.2 fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := h.exists_measure_nnnorm_ge_le (ENNReal.ofReal_pos.2 hε)
  refine ⟨R + 1, by positivity, hR.mono fun i hi ↦ ?_⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans (ENNReal.toReal_le_of_le_ofReal hε.le hi)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  linarith

end MeasureTheory
