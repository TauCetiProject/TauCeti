/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Slutsky's lemma on varying probability spaces

Let `X i` and `Y i` be random elements of a pseudometric space `E`, defined on probability spaces
`(Ω i, μ i)` that may vary with the index `i`, and let `l` be any filter on the indices. If
`X i → Z` in distribution and `dist (Y i) (X i) → 0` in probability, with `Y i` almost everywhere
measurable, then `Y i → Z` in distribution (van der Vaart, Theorem 2.7 (iv), p. 10). The
distance `dist (Y i) (X i)` need not be measurable: convergence in probability is measured by the
outer measure (`TauCeti.TendstoInProbability`). With a constant `c`, `Y i → Z` in distribution and
`W i → c` in probability, with every `W i` almost everywhere measurable, give the joint convergence
`(Y i, W i) → (Z, c)` (van der Vaart, Theorem 2.7 (v)) whenever the open sets of `E × F` are
measurable for the product σ-algebra (for instance when one factor is second countable), and a
family converging in distribution is bounded in probability.

Mathlib's `MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub` and
`MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const` are the fixed-space,
second-countable forms along countably generated filters. Here the filter is arbitrary: for a
bounded Lipschitz `f`, `|∫ f(Y i) - ∫ f(X i)| ≤ L δ + 2‖f‖ μ i {δ ≤ dist (Y i) (X i)}`, and a
bounded continuous function is approximated from below and above by bounded Lipschitz functions
(`BoundedContinuousFunction.exists_seq_lipschitzWith_le_tendsto`), which needs no countability.

## Main results

* `MeasureTheory.abs_integral_sub_integral_le_of_lipschitzWith`: for a `K`-Lipschitz `f` of
  oscillation at most `C`, `|∫ f(Y) - ∫ f(X)| ≤ K δ + C μ {δ ≤ dist Y X}`, with the outer measure.
* `MeasureTheory.TendstoInDistribution.of_tendstoInProbability_dist`: Slutsky's lemma on varying
  spaces.
* `MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInProbability_dist`: under the hypotheses of
  Slutsky's lemma, the two families converge jointly, to the diagonal.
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

/-- **Coupling estimate for a bounded Lipschitz test function.** If `f` is `K`-Lipschitz with
oscillation at most `C`, then for `δ ≥ 0` the expectations of `f (Y ω)` and `f (X ω)` differ by
at most `K δ + C ν {δ ≤ dist (Y ω) (X ω)}`. The set is measured by the outer measure, so the
distance between `X` and `Y` need not be measurable. This is the bound in the proof of Mathlib's
`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub` (Rémy Degenne), whose argument is
adapted here to a pseudometric space and the outer measure. -/
theorem abs_integral_sub_integral_le_of_lipschitzWith {α : Type*} {_ : MeasurableSpace α}
    {ν : Measure α} [IsProbabilityMeasure ν] {f : E → ℝ} {K : ℝ≥0} (hK : LipschitzWith K f)
    {C : ℝ} (hC : ∀ x y, dist (f x) (f y) ≤ C) {X Y : α → E} (hX : AEMeasurable X ν)
    (hY : AEMeasurable Y ν) {δ : ℝ} (hδ : 0 ≤ δ) :
    |∫ ω, f (Y ω) ∂ν - ∫ ω, f (X ω) ∂ν| ≤ K * δ + C * ν.real {ω | δ ≤ dist (Y ω) (X ω)} := by
  -- `f` as a bounded continuous function, whose coercion `mkOfBound_coe` turns back into `f`
  let g : E →ᵇ ℝ := mkOfBound ⟨f, hK.continuous⟩ C hC
  have hint {V : α → E} (hV : AEMeasurable V ν) : Integrable (fun ω ↦ f (V ω)) ν := by
    simpa [g, Function.comp_def] using (g.integrable (ν.map V)).comp_aemeasurable hV
  -- Off the measurable hull `S` of `{δ ≤ dist Y X}` the integrand is at most `K δ`.
  set S := toMeasurable ν {ω | δ ≤ dist (Y ω) (X ω)}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hpt (ω : α) : |f (Y ω) - f (X ω)| ≤ K * δ + S.indicator (fun _ ↦ C) ω := by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, ← Real.dist_eq]
      linarith [hC (Y ω) (X ω), mul_nonneg K.coe_nonneg hδ]
    · have hlt : dist (Y ω) (X ω) < δ := not_le.1 fun h ↦ hω (subset_toMeasurable _ _ h)
      rw [Set.indicator_of_notMem hω, add_zero, ← Real.dist_eq]
      exact (hK.dist_le_mul _ _).trans (by gcongr)
  rw [← integral_sub (hint hY) (hint hX), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    ((integrable_const _).add ((integrable_const C).indicator hS)) (ae_of_all _ hpt)).trans_eq ?_
  rw [Pi.add_def, integral_add (integrable_const _) ((integrable_const C).indicator hS),
    integral_indicator_const _ hS]
  simp [S, Measure.real, measure_toMeasurable, mul_comm]

/-- The integrals of a bounded Lipschitz function along two families whose distance tends to `0`
in probability become asymptotically equal. -/
private theorem tendsto_integral_sub_integral_of_lipschitzWith
    {X Y : ∀ i, Ω i → E} (hX : ∀ i, AEMeasurable (X i) (μ i))
    (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hXY : TendstoInProbability μ (fun i ω ↦ dist (Y i ω) (X i ω)) l 0) (g : E →ᵇ ℝ) {K : ℝ≥0}
    (hg : LipschitzWith K g) :
    Tendsto (fun i ↦ ∫ ω, g (Y i ω) ∂μ i - ∫ ω, g (X i ω) ∂μ i) l (𝓝 0) := by
  -- choose `δ` with `K δ < ε / 2`; the tail term of the coupling estimate is eventually small
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set δ := ε / (2 * (K + 1))
  have hδ : 0 < δ := by positivity
  have hKδ : K * δ < ε / 2 := by
    have : ((K : ℝ) + 1) * δ = ε / 2 := by simp only [δ]; field_simp
    nlinarith
  have htail : Tendsto (fun i ↦ 2 * ‖g‖ * (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)}) l
      (𝓝 0) := by
    have h := tendstoInProbability_iff_dist.1 hXY δ hδ
    simp only [Real.dist_eq, sub_zero, abs_dist] at h
    simpa [Measure.real] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul (2 * ‖g‖)
  filter_upwards [htail.eventually (gt_mem_nhds (half_pos hε))] with i hi
  rw [Real.dist_eq, sub_zero]
  linarith [abs_integral_sub_integral_le_of_lipschitzWith hg g.dist_le_two_norm (hX i) (hY i)
    hδ.le]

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

/-- **Slutsky's lemma, joint form for two families at vanishing distance.** If `X i → Z` in
distribution and `dist (Y i) (X i) → 0` in probability along any filter, with every `Y i` almost
everywhere measurable, then `(Y i, X i) → (Z, Z)` in distribution. The open sets of `E × E` are
assumed measurable for the product σ-algebra, which holds for instance when `E` is second
countable. -/
theorem TendstoInDistribution.prodMk_of_tendstoInProbability_dist [OpensMeasurableSpace (E × E)]
    {X Y : ∀ i, Ω i → E} {Z : Ω' → E} (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hXZ : TendstoInDistribution X l Z μ μ')
    (hXY : TendstoInProbability μ (fun i ω ↦ dist (Y i ω) (X i ω)) l 0) :
    TendstoInDistribution (fun i ω ↦ (Y i ω, X i ω)) l (fun ω ↦ (Z ω, Z ω)) μ μ' := by
  have hX := hXZ.forall_aemeasurable
  -- first `(X i, X i) → (Z, Z)`, by composing with the diagonal
  have hdiag : TendstoInDistribution (fun i ω ↦ (X i ω, X i ω)) l (fun ω ↦ (Z ω, Z ω)) μ μ' :=
    hXZ.continuous_comp_of_measurable (g := fun x ↦ (x, x)) (by fun_prop) (by fun_prop)
  refine hdiag.of_tendstoInProbability_dist (fun i ↦ (hY i).prodMk (hX i)) ?_
  simpa only [Prod.dist_eq, dist_self, dist_nonneg, sup_of_le_left] using hXY

end Slutsky

/-- **Slutsky's lemma, joint form** (van der Vaart, Theorem 2.7 (v)). If `Y i → Z` in
distribution and `W i → c` in probability for a constant `c`, with every `W i` almost everywhere
measurable, then `(Y i, W i) → (Z, c)` in distribution, along any filter. The open sets of
`E × F` are assumed measurable for the product σ-algebra, which holds for instance when one of the
two spaces is second countable. -/
theorem TendstoInDistribution.prodMk_of_tendstoInProbability {E F : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [PseudoMetricSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace (E × F)]
    {Y : ∀ i, Ω i → E} {W : ∀ i, Ω i → F} {Z : Ω' → E} {c : F}
    (hYZ : TendstoInDistribution Y l Z μ μ') (hW : ∀ i, AEMeasurable (W i) (μ i))
    (hWc : TendstoInProbability μ W l c) :
    TendstoInDistribution (fun i ω ↦ (Y i ω, W i ω)) l (fun ω ↦ (Z ω, c)) μ μ' := by
  have hY := hYZ.forall_aemeasurable
  -- first `(Y i, c) → (Z, c)`, by composing with `y ↦ (y, c)`
  have hc : TendstoInDistribution (fun i ω ↦ (Y i ω, c)) l (fun ω ↦ (Z ω, c)) μ μ' :=
    hYZ.continuous_comp_of_measurable (g := fun y ↦ (y, c)) (by fun_prop) (by fun_prop)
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
