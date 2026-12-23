/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Hyperplane
public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.PointProcess.Poisson.Intensity
public import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Analysis.Convex.Topology

/-!
# Poisson hyperplane processes

A hyperplane of a real inner product space `E` is described by parameters `p = (u, τ) ∈ E × ℝ`,
as `TauCeti.hyperplane p = {x | ⟪x, u⟫ = τ}`. A stationary Poisson hyperplane process with
intensity `γ ≥ 0` and directional law `φ` is a Poisson random measure on the parameters with
intensity measure `hyperplaneIntensity γ φ = γ (φ ⊗ λ)`; a directional law (`IsDirectionalLaw`) is
a probability carried by the unit sphere, not necessarily even. The intensity `γ` is a real number,
and a negative `γ` counts as `0` in `hyperplaneIntensity`.

For a bounded convex set `K`, the offsets `τ` with `u` fixed whose hyperplane hits `K` form an
interval with endpoints `-h_K(-u)` and `h_K(u)`, of length the width `w_K(u)`
(`Set.widthFunction`). Hence, for `γ ≥ 0`, the hyperplanes hitting `K` have mean number
`γ ∫ w_K dφ`, and `K` is hit by no hyperplane with probability `exp (-γ ∫ w_K dφ)`, the void
probability of a Poisson random measure.

## Main definitions

* `TauCeti.IsDirectionalLaw`: a probability carried by the unit sphere.
* `TauCeti.IsNondegenerateDirectionalLaw`: the condition on a measure, to be used together with
  `TauCeti.IsDirectionalLaw`, that every hyperplane through the origin has measure less than `1`.
* `TauCeti.hyperplaneIntensity`: the intensity measure `γ (φ ⊗ λ)` on the parameters, for `γ ≥ 0`.
* `TauCeti.zonoidSupport`: the support function `(γ / 2) ∫ |⟪u, v⟫| φ(dv)` of the associated
  zonoid.

## Main results

* `TauCeti.IsDirectionalLaw.integrable_id`: the identity is integrable for a directional law
  in a second-countable space with measurable open sets.

The formulas are for `γ ≥ 0`.

* `TauCeti.hyperplaneIntensity_setOf_inter_nonempty`: the parameters of the hyperplanes hitting a
  bounded convex `K` have intensity `γ ∫⁻ w_K dφ`.
* `TauCeti.poissonHyperplane_lintegral_hit`, `TauCeti.poissonHyperplane_avoid_eq_expNeg`: for
  every measure `φ`, the mean number of hyperplanes hitting `K` and the probability that none
  does.
* `TauCeti.poissonHyperplane_hitSegment`: the mean number of hyperplanes hitting the segment
  `[0, u]` is `2 h_Π(u) = γ ∫ |⟪u, v⟫| φ(dv)`.
* `TauCeti.poissonHyperplane_avoid`: a bounded convex `K` is hit by no hyperplane with
  probability `exp (-γ ∫ w_K dφ)`; for a ball of radius `r` this is `exp (-2 γ r)`, and for the
  uniform directional law it is `exp (-γ w(K))`, with `w(K)` the mean width.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, (4.33), p. 133,
  Theorem 4.4.8, p. 134, and (4.60), p. 156.
* D. Coupier (ed.), *Stochastic Geometry*, Lecture Notes in Math. 2237, Springer, 2019, chapter
  by P. Calka, §1.3.4.1, p. 17, and (1.14), p. 18.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

open Probability

section Intensity

variable {E : Type*} [MeasurableSpace E]

/-- The intensity measure `γ (φ ⊗ λ)` of a stationary hyperplane process with intensity `γ ≥ 0`
and directional law `φ`, on the parameters `(u, τ)`. For `γ < 0` it is the zero measure. -/
def hyperplaneIntensity (γ : ℝ) (φ : Measure E) : Measure (E × ℝ) :=
  ENNReal.ofReal γ • φ.prod volume

/-- The defining formula for the intensity measure of a hyperplane process: `φ ⊗ λ` scaled by
`ENNReal.ofReal γ`. -/
theorem hyperplaneIntensity_def (γ : ℝ) (φ : Measure E) :
    hyperplaneIntensity γ φ = ENNReal.ofReal γ • φ.prod volume := (rfl)

end Intensity

section SeminormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- A **directional law**: a probability carried by the unit sphere. -/
def IsDirectionalLaw (φ : Measure E) : Prop :=
  IsProbabilityMeasure φ ∧ ∀ᵐ v ∂φ, ‖v‖ = 1

section

omit [InnerProductSpace ℝ E]

/-- A directional law is exactly a probability measure with almost surely unit norm. -/
theorem isDirectionalLaw_iff {φ : Measure E} :
    IsDirectionalLaw φ ↔ IsProbabilityMeasure φ ∧ ∀ᵐ v ∂φ, ‖v‖ = 1 :=
  Iff.rfl

/-- A directional law has total mass one. -/
theorem IsDirectionalLaw.isProbabilityMeasure {φ : Measure E} (hφ : IsDirectionalLaw φ) :
    IsProbabilityMeasure φ :=
  (isDirectionalLaw_iff.mp hφ).1

/-- A direction sampled from a directional law almost surely has unit norm. -/
theorem IsDirectionalLaw.ae_norm_eq_one {φ : Measure E} (hφ : IsDirectionalLaw φ) :
    ∀ᵐ v ∂φ, ‖v‖ = 1 :=
  (isDirectionalLaw_iff.mp hφ).2

/-- The identity is integrable for a directional law. -/
theorem IsDirectionalLaw.integrable_id [SecondCountableTopology E] [OpensMeasurableSpace E]
    {φ : Measure E} (hφ : IsDirectionalLaw φ) : Integrable id φ := by
  have := hφ.isProbabilityMeasure
  refine (integrable_const (1 : ℝ)).congr'_eNorm aestronglyMeasurable_id ?_
  filter_upwards [hφ.ae_norm_eq_one] with v hv
  simpa only [eNorm_eq_iff_norm_eq, id_eq, norm_one] using hv.symm

end

/-- The support function `h_Π(u) = (γ / 2) ∫ |⟪u, v⟫| φ(dv)` of the associated zonoid of a
stationary hyperplane process with intensity `γ ≥ 0` and directional law `φ`. -/
def zonoidSupport (γ : ℝ) (φ : Measure E) (u : E) : ℝ :=
  γ / 2 * ∫ v, |⟪u, v⟫| ∂φ

/-- The defining formula for the support function of the associated zonoid. -/
theorem zonoidSupport_def (γ : ℝ) (φ : Measure E) (u : E) :
    zonoidSupport γ φ u = γ / 2 * ∫ v, |⟪u, v⟫| ∂φ := (rfl)

variable [OpensMeasurableSpace E]

variable {γ : ℝ} {φ : Measure E} {K : Set E}

/-- The parameters of the hyperplanes hitting a bounded convex set `K` lie between two measurable
sets of intensity `γ ∫ w_K dφ` (for `γ ≥ 0`; a negative `γ` counts as `0`): for each `u` the
offsets lie between the open and the closed interval with endpoints `-h_K(-u)` and `h_K(u)`. -/
private theorem exists_subset_setOf_inter_nonempty_subset (γ : ℝ) (φ : Measure E)
    (hK : Bornology.IsBounded K) (hKc : Convex ℝ K) :
    ∃ L U : Set (E × ℝ), MeasurableSet L ∧ MeasurableSet U ∧
      L ⊆ {p | (hyperplane p ∩ K).Nonempty} ∧ {p | (hyperplane p ∩ K).Nonempty} ⊆ U ∧
      hyperplaneIntensity γ φ L =
        ENNReal.ofReal γ * ∫⁻ u, ENNReal.ofReal (widthFunction K u) ∂φ ∧
      hyperplaneIntensity γ φ U =
        ENNReal.ofReal γ * ∫⁻ u, ENNReal.ofReal (widthFunction K u) ∂φ := by
  have hr : Measurable (realSupportFunction K) := (continuous_realSupportFunction hK).measurable
  have hl : Measurable fun u ↦ -realSupportFunction K (-u) :=
    ((continuous_realSupportFunction hK).comp continuous_neg).neg.measurable
  have hL : MeasurableSet {p : E × ℝ | p.2 ∈ Ioo (-realSupportFunction K (-p.1))
      (realSupportFunction K p.1)} :=
    (measurableSet_lt (hl.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hr.comp measurable_fst))
  have hU : MeasurableSet {p : E × ℝ | p.2 ∈ Icc (-realSupportFunction K (-p.1))
      (realSupportFunction K p.1)} :=
    (measurableSet_le (hl.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hr.comp measurable_fst))
  refine ⟨_, _, hL, hU, fun p hp ↦ Ioo_subset_setOf_hyperplane_inter_nonempty hK hKc p.1 hp,
    fun p hp ↦ setOf_hyperplane_inter_nonempty_subset_Icc hK p.1 hp, ?_, ?_⟩
  · simp only [hyperplaneIntensity_def, smul_apply, smul_eq_mul, Measure.prod_apply hL,
      preimage_ofPred_eq, ofPred_mem_eq, Real.volume_Ioo, sub_neg_eq_add, ← widthFunction_def]
  · simp only [hyperplaneIntensity_def, smul_apply, smul_eq_mul, Measure.prod_apply hU,
      preimage_ofPred_eq, ofPred_mem_eq, Real.volume_Icc, sub_neg_eq_add, ← widthFunction_def]

/-- For `γ ≥ 0`, the parameters of the hyperplanes hitting a bounded convex set `K` have intensity
`γ ∫ w_K dφ`, written with the lower Lebesgue integral. A negative `γ` counts as `0`. -/
theorem hyperplaneIntensity_setOf_inter_nonempty (hK : Bornology.IsBounded K)
    (hKc : Convex ℝ K) :
    hyperplaneIntensity γ φ {p | (hyperplane p ∩ K).Nonempty} =
      ENNReal.ofReal γ * ∫⁻ u, ENNReal.ofReal (widthFunction K u) ∂φ := by
  obtain ⟨L, U, -, -, hLK, hKU, hL, hU⟩ := exists_subset_setOf_inter_nonempty_subset γ φ hK hKc
  exact le_antisymm ((measure_mono hKU).trans_eq hU) (hL.ge.trans (measure_mono hLK))

/-- Under a directional law, the width function of a bounded set is integrable. -/
theorem IsDirectionalLaw.integrable_widthFunction (hφ : IsDirectionalLaw φ)
    (hK : Bornology.IsBounded K) : Integrable (widthFunction K) φ := by
  have := hφ.isProbabilityMeasure
  refine Integrable.of_bound (continuous_widthFunction hK).aestronglyMeasurable (diam K) ?_
  filter_upwards [hφ.ae_norm_eq_one] with v hv
  rw [Real.norm_of_nonneg (widthFunction_nonneg hK v)]
  simpa [hv] using widthFunction_le_diam_mul_norm hK v

/-- Under a directional law, the lower integral of the width of a bounded set is the integral. -/
theorem IsDirectionalLaw.lintegral_ofReal_widthFunction (hφ : IsDirectionalLaw φ)
    (hK : Bornology.IsBounded K) :
    ∫⁻ u, ENNReal.ofReal (widthFunction K u) ∂φ = ENNReal.ofReal (∫ u, widthFunction K u ∂φ) :=
  (ofReal_integral_eq_lintegral_ofReal (hφ.integrable_widthFunction hK)
    (.of_forall (widthFunction_nonneg hK))).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (E × ℝ)}

/-- For `γ ≥ 0` and every measure `φ`, the mean number of hyperplanes of a Poisson hyperplane
process hitting a bounded convex set `K` is `γ ∫ w_K dφ`, written with the lower Lebesgue integral.
A negative `γ` counts as `0`. -/
theorem poissonHyperplane_lintegral_hit (hN : IsPoissonRandomMeasure P N (hyperplaneIntensity γ φ))
    (hK : Bornology.IsBounded K) (hKc : Convex ℝ K) :
    ∫⁻ ω, N ω {p | (hyperplane p ∩ K).Nonempty} ∂P =
      ENNReal.ofReal γ * ∫⁻ u, ENNReal.ofReal (widthFunction K u) ∂φ := by
  obtain ⟨L, U, hLm, hUm, hLK, hKU, hL, hU⟩ :=
    exists_subset_setOf_inter_nonempty_subset γ φ hK hKc
  refine le_antisymm ?_ ?_
  · rw [← hU, ← hN.lintegral_apply hUm]
    exact lintegral_mono fun ω ↦ measure_mono hKU
  · rw [← hL, ← hN.lintegral_apply hLm]
    exact lintegral_mono fun ω ↦ measure_mono hLK

/-- For `γ ≥ 0` and every measure `φ`, a bounded convex set `K` is hit by no hyperplane of a
Poisson hyperplane process with probability `exp (-γ ∫ w_K dφ)`, written with the lower Lebesgue
integral; this is `0` when the intensity `γ ∫ w_K dφ` of the hyperplanes hitting `K` is infinite.
A negative `γ` counts as `0`, so the probability is then `1`. -/
theorem poissonHyperplane_avoid_eq_expNeg
    (hN : IsPoissonRandomMeasure P N (hyperplaneIntensity γ φ)) (hK : Bornology.IsBounded K)
    (hKc : Convex ℝ K) :
    P {ω | N ω {p | (hyperplane p ∩ K).Nonempty} = 0} =
      ENNReal.expNeg (ENNReal.ofReal γ * ∫⁻ u, ENNReal.ofReal (widthFunction K u) ∂φ) := by
  obtain ⟨L, U, hLm, hUm, hLK, hKU, hL, hU⟩ :=
    exists_subset_setOf_inter_nonempty_subset γ φ hK hKc
  refine le_antisymm ?_ ?_
  · rw [← hL, ← hN.measure_apply_eq_zero_eq_expNeg hLm]
    exact measure_mono fun ω hω ↦ measure_mono_null hLK hω
  · rw [← hU, ← hN.measure_apply_eq_zero_eq_expNeg hUm]
    exact measure_mono fun ω hω ↦ measure_mono_null hKU hω

/-- **Hits of a segment** (Schneider–Weil (4.60)): for `γ ≥ 0` and a directional law `φ`, the mean
number of hyperplanes of a Poisson hyperplane process hitting the segment `[0, u]` is
`2 h_Π(u) = γ ∫ |⟪u, v⟫| φ(dv)`. For `γ < 0` it is `0`. -/
theorem poissonHyperplane_hitSegment (hφ : IsDirectionalLaw φ)
    (hN : IsPoissonRandomMeasure P N (hyperplaneIntensity γ φ)) (u : E) :
    ∫⁻ ω, N ω {p | (hyperplane p ∩ segment ℝ 0 u).Nonempty} ∂P =
      ENNReal.ofReal (2 * zonoidSupport γ φ u) := by
  have hK := (TauCeti.isCompact_segment ℝ (0 : E) u).isBounded
  have h := hφ.lintegral_ofReal_widthFunction hK
  rw [poissonHyperplane_lintegral_hit hN hK (convex_segment 0 u)]
  simp only [widthFunction_segment, zero_sub, inner_neg_left, abs_neg] at h ⊢
  rw [h, ← ENNReal.ofReal_mul' (integral_nonneg fun _ ↦ abs_nonneg _), zonoidSupport_def,
    ← mul_assoc, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

end SeminormedSpace

section Nondegenerate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The **nondegeneracy** condition on a measure `φ`, meant to be used together with
`IsDirectionalLaw φ`, which it does not include: for every `v ≠ 0`, the hyperplane of the vectors
orthogonal to `v` has `φ`-measure less than `1`. For a directional law this says that `φ` is not
concentrated on a great subsphere. -/
def IsNondegenerateDirectionalLaw (φ : Measure E) : Prop :=
  ∀ v : E, v ≠ 0 → φ {u | ⟪u, v⟫ = 0} < 1

/-- The nondegeneracy condition says that, for every `v ≠ 0`, the hyperplane of the vectors
orthogonal to `v` has measure less than `1`. -/
theorem isNondegenerateDirectionalLaw_iff {φ : Measure E} :
    IsNondegenerateDirectionalLaw φ ↔ ∀ v : E, v ≠ 0 → φ {u | ⟪u, v⟫ = 0} < 1 :=
  Iff.rfl

/-- On the real line the unit point mass at `1` satisfies the nondegeneracy condition. -/
theorem isNondegenerateDirectionalLaw_dirac_one :
    IsNondegenerateDirectionalLaw (Measure.dirac (1 : ℝ)) := by
  refine isNondegenerateDirectionalLaw_iff.mpr fun v hv ↦ ?_
  simp [Set.indicator, hv]

end Nondegenerate

/-- **Avoidance probabilities** (Calka, (1.14); Schneider–Weil (4.60)): for `γ ≥ 0` a bounded
convex set `K` is hit by no hyperplane of a Poisson hyperplane process with probability
`exp (-γ ∫ w_K dφ)`, with `w_K(v) = h_K(v) + h_K(-v)` the width; for the ball `B(0, r)` this is
`exp (-2 γ r)` for every directional law, and for the uniform law it is `exp (-γ w(K))`, with
`w(K)` the mean width. -/
theorem poissonHyperplane_avoid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (E × ℝ)} {γ : ℝ} {φ : Measure E} {K : Set E} (hγ : 0 ≤ γ)
    (hφ : IsDirectionalLaw φ) (hN : IsPoissonRandomMeasure P N (hyperplaneIntensity γ φ))
    (hK : Bornology.IsBounded K) (hKc : Convex ℝ K) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | N ω {p | (hyperplane p ∩ K).Nonempty} = 0} =
        ENNReal.ofReal (Real.exp (-(γ * ∫ v, widthFunction K v ∂φ))) ∧
      P {ω | N ω {p | (hyperplane p ∩ closedBall 0 r).Nonempty} = 0} =
        ENNReal.ofReal (Real.exp (-(2 * γ * r))) ∧
      (φ = (uniformSphereMeasure E).map Subtype.val →
        P {ω | N ω {p | (hyperplane p ∩ K).Nonempty} = 0} =
          ENNReal.ofReal (Real.exp (-(γ * meanWidth K)))) := by
  have hgen {L : Set E} (hL : Bornology.IsBounded L) (hLc : Convex ℝ L) :
      P {ω | N ω {p | (hyperplane p ∩ L).Nonempty} = 0} =
        ENNReal.ofReal (Real.exp (-(γ * ∫ v, widthFunction L v ∂φ))) := by
    rw [poissonHyperplane_avoid_eq_expNeg hN hL hLc,
      hφ.lintegral_ofReal_widthFunction hL, ← ENNReal.ofReal_mul hγ,
      ENNReal.coe_expNeg_ofReal (mul_nonneg hγ
        (integral_nonneg (widthFunction_nonneg hL)))]
  refine ⟨hgen hK hKc, ?_, fun hu ↦ ?_⟩
  · have := hφ.isProbabilityMeasure
    have hw : ∫ v, widthFunction (closedBall (0 : E) r) v ∂φ = 2 * r := by
      rw [integral_congr_ae (g := fun _ ↦ 2 * r)]
      · simp
      filter_upwards [hφ.ae_norm_eq_one] with v hv
      simp only [widthFunction_def, realSupportFunction_closedBall _ _ hr, inner_zero_left,
        norm_neg, hv]
      ring
    rw [hgen isBounded_closedBall (convex_closedBall 0 r), hw, ← mul_assoc,
      mul_comm γ 2]
  · rw [hgen hK hKc, hu, integral_map measurable_subtypeVal.aemeasurable
      (continuous_widthFunction hK).aestronglyMeasurable, meanWidth_def]

end TauCeti
