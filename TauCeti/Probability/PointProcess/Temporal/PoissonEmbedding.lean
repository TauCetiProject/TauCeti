/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Filtered
public import TauCeti.Probability.PointProcess.Temporal.Compensator
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.Probability.Kernel.Finite
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.Predictable.Field

/-!
# The Poisson embedding of a point process with a given intensity

Let `M` be a Poisson random measure on `ℝ≥0 × E × ℝ≥0` of intensity `dt ⊗ Q(dz) ⊗ du` relative to
a filtration `𝓕`, and let `f(t, ω, z) ≥ 0` be predictable with `∫_{(0, T]} ∫ f dQ dt < ∞` almost
surely for every `T`. Keep the points `(t, z, u)` of `M` with `u ≤ f(t, z)` and forget their height
`u`:

  `N(dt × dz) = M(dt × dz × [0, f(t, z)])`.

Then `N` is a temporal point process with stochastic intensity `f` relative to `Q` in `𝓕`. For a
constant `f = γ` this is the Poisson process of rate `γ`.

## Main results

* `TauCeti.hasStochasticIntensity_of_ae_eq_map_restrict`: every adapted temporal point process
  that is almost surely the thinned image of `M` has stochastic intensity `f`, if the integrals of
  `f` are finite on an almost sure event of `𝓕 0`.
* `TauCeti.exists_hasStochasticIntensity_ae_eq_map_restrict`: for a complete filtration such a
  process exists.

## Implementation notes

A stochastic intensity is a statement about a process with locally finite paths, while the thinned
image of `M` is a locally finite integer-valued measure only almost surely. If the exceptional
null set lies in `𝓕 0`, the process can be set to zero there without losing adaptedness. This is
why the first theorem takes the process as given, and the second one assumes that `𝓕` is complete.

The number of points of `N` in `(0, T] × E` need not have a finite mean. It is almost surely finite
since the mean number of points of `N` at times `t` with `∫_{(0, t]} ∫ f dQ ds ≤ n` is at most `n`.

## References

For compensators and stochastic intensities:

* P. Brémaud, *Point Process Calculus in Time and Space: An Introduction with Applications*,
  Springer, 2020, Theorem 5.1.20, p. 173, and Definition 5.1.23, p. 174.
* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. II,
  2nd ed., Springer, 2008, Definition 14.1.I, p. 358, and Definition 14.3.I, p. 390.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti

open Probability

variable {E : Type*} [mE : MeasurableSpace E] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {Q : Measure E}
  {M : Ω → Measure (ℝ≥0 × (E × ℝ≥0))} {f : ℝ≥0 × Ω × E → ℝ≥0∞}

/-! ### The compensator with density `f` -/

/-- A measure on `ℝ≥0 × E` without mass at time `0` and finite on every `(0, T] × E` is finite on
`K × E` for compact `K`. -/
private theorem measure_prod_univ_lt_top_of_forall_Ioc {μ : Measure (ℝ≥0 × E)}
    (h0 : μ ({0} ×ˢ univ) = 0) (h : ∀ T : ℝ≥0, μ (Ioc 0 T ×ˢ univ) < ∞) {K : Set ℝ≥0}
    (hK : IsCompact K) : μ (K ×ˢ univ) < ∞ := by
  obtain ⟨T, hT⟩ := hK.bddAbove
  have hsub : (K ×ˢ univ : Set (ℝ≥0 × E)) ⊆ ({0} ×ˢ univ) ∪ (Ioc 0 T ×ˢ univ) := fun p hp ↦ by
    rcases eq_or_ne p.1 0 with hp0 | hp0
    · exact .inl ⟨hp0, trivial⟩
    · exact .inr ⟨⟨pos_iff_ne_zero.2 hp0, hT hp.1⟩, trivial⟩
  refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
  rw [h0, zero_add]
  exact h T

/-- The section of a predictable integrand at a sample point is measurable. -/
private theorem measurable_section (hf : IsPredictableIntegrand 𝓕 f) (ω : Ω) :
    Measurable fun p : ℝ≥0 × E ↦ f (p.1, ω, p.2) :=
  hf.measurable.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

/-- The integral of a predictable `f ≥ 0` over `(0, t] × B` is predictable in `(t, ω)`. -/
private theorem measurable_setLIntegral_Ioc_prod [SFinite Q]
    (hf : IsPredictableIntegrand 𝓕 f) (B : Set E) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦
      ∫⁻ q in Ioc 0 p.1 ×ˢ B, f (q.1, p.2, q.2) ∂(nnvolume.prod Q) := by
  have hF : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ ∫⁻ z in B, f (p.1, p.2, z) ∂Q := by
    have h := isPredictableIntegrand_iff.1 hf
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact h.lintegral_prod_right' (ν := Q.restrict B)
  have hprog : IsProgressive 𝓕 fun s ω ↦ ∫⁻ z in B, f (s, ω, z) ∂Q :=
    𝓕.measurable_progressive_iff.1 (hF.mono 𝓕.predictable_le_progressive le_rfl)
  have heq (p : ℝ≥0 × Ω) : ∫⁻ q in Ioc 0 p.1 ×ˢ B, f (q.1, p.2, q.2) ∂(nnvolume.prod Q) =
      ∫⁻ s in Iic p.1, ∫⁻ z in B, f (s, p.2, z) ∂Q ∂nnvolume := by
    have hae : (Ioc 0 p.1 : Set ℝ≥0) =ᵐ[nnvolume] Iic p.1 := by
      rw [← Icc_bot, bot_eq_zero']
      exact Ioc_ae_eq_Icc
    rw [← Measure.prod_restrict, lintegral_prod _ (measurable_section hf p.2).aemeasurable,
      Measure.restrict_congr_set hae]
  simp only [heq]
  exact (hprog.isStronglyPredictable_setLIntegral_Iic nnvolume).measurable

/-- If all the integrals of a predictable `f ≥ 0` over the sets `(0, T] × E` are finite, then the
measures with density `f` form a random marked locally finite measure with predictable masses. -/
private theorem exists_markedLocallyFiniteMeasure_eq_withDensity [SFinite Q]
    (hf : IsPredictableIntegrand 𝓕 f)
    (hfin : ∀ ω, ∀ T : ℝ≥0, ∫⁻ p in Ioc 0 T ×ˢ univ, f (p.1, ω, p.2) ∂(nnvolume.prod Q) < ∞) :
    ∃ A : Ω → MarkedLocallyFiniteMeasure ℝ≥0 E, Measurable A ∧
      (∀ B : Set E, MeasurableSet B → Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦
        (A p.2 : Measure (ℝ≥0 × E)) (Ioc 0 p.1 ×ˢ B)) ∧
      ∀ ω, (A ω : Measure (ℝ≥0 × E)) =
        (nnvolume.prod Q).withDensity fun p ↦ f (p.1, ω, p.2) := by
  have hm (ω : Ω) (K : Set ℝ≥0) (hK : IsCompact K) :
      (nnvolume.prod Q).withDensity (fun p ↦ f (p.1, ω, p.2)) (K ×ˢ univ) < ∞ := by
    refine measure_prod_univ_lt_top_of_forall_Ioc ?_ (fun T ↦ ?_) hK
    · refine withDensity_absolutelyContinuous _ _ ?_
      rw [Measure.prod_prod, measure_singleton, zero_mul]
    · rw [withDensity_apply _ (measurableSet_Ioc.prod .univ)]
      exact hfin ω T
  refine ⟨fun ω ↦ .mk' _ (hm ω), ?_, fun B hB ↦ ?_, fun ω ↦
    MarkedLocallyFiniteMeasure.toMeasure_mk' _ _⟩
  · refine MarkedLocallyFiniteMeasure.measurable_iff.2
      (Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_)
    simp only [MarkedLocallyFiniteMeasure.toMeasure_mk', withDensity_apply _ hS]
    have h : Measurable fun q : Ω × (ℝ≥0 × E) ↦ f (q.2.1, q.1, q.2.2) :=
      hf.measurable.comp (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
    exact h.lintegral_prod_right' (ν := (nnvolume.prod Q).restrict S)
  · simp only [MarkedLocallyFiniteMeasure.toMeasure_mk',
      withDensity_apply _ (measurableSet_Ioc.prod hB)]
    exact measurable_setLIntegral_Ioc_prod hf B

/-! ### The thinned image -/

/-- The integral against the image of the points of `μ` below the graph of `φ`. -/
private theorem lintegral_map_restrict_le {μ : Measure (ℝ≥0 × (E × ℝ≥0))}
    {φ g : ℝ≥0 × E → ℝ≥0∞} (hφ : Measurable φ) (hg : Measurable g) :
    ∫⁻ p, g p ∂(μ.restrict {p | (p.2.2 : ℝ≥0∞) ≤ φ (p.1, p.2.1)}).map (fun p ↦ (p.1, p.2.1)) =
      ∫⁻ p, {p : ℝ≥0 × (E × ℝ≥0) | (p.2.2 : ℝ≥0∞) ≤ φ (p.1, p.2.1)}.indicator
        (fun p ↦ g (p.1, p.2.1)) p ∂μ := by
  have hπ : Measurable fun p : ℝ≥0 × (E × ℝ≥0) ↦ (p.1, p.2.1) := by fun_prop
  have hs : MeasurableSet {p : ℝ≥0 × (E × ℝ≥0) | (p.2.2 : ℝ≥0∞) ≤ φ (p.1, p.2.1)} :=
    measurableSet_le (by fun_prop) (hφ.comp hπ)
  rw [lintegral_map hg hπ, lintegral_indicator hs]

/-- The integrand of `M` that corresponds to the integrand `H` of the thinned image is
predictable. -/
private theorem measurable_indicator_le (hf : IsPredictableIntegrand 𝓕 f)
    {H : ℝ≥0 × Ω × E → ℝ≥0∞} (hH : IsPredictableIntegrand 𝓕 H) :
    Measurable[𝓕.predictable.prod inferInstance] fun q : (ℝ≥0 × Ω) × (E × ℝ≥0) ↦
      {p : ℝ≥0 × (E × ℝ≥0) | (p.2.2 : ℝ≥0∞) ≤ f (p.1, q.1.2, p.2.1)}.indicator
        (fun p ↦ H (p.1, q.1.2, p.2.1)) (q.1.1, q.2) := by
  have hf' := isPredictableIntegrand_iff.1 hf
  have hH' := isPredictableIntegrand_iff.1 hH
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hπ : Measurable fun q : (ℝ≥0 × Ω) × (E × ℝ≥0) ↦ (q.1, q.2.1) := by fun_prop
  exact (hH'.comp hπ).indicator (measurableSet_le
    (measurable_coe_nnreal_ennreal.comp (measurable_snd.comp measurable_snd)) (hf'.comp hπ))

/-- **The compensation formula for the thinned image**: the mean integral of a predictable `H ≥ 0`
is that of `f H` against `dt ⊗ Q(dz)`. -/
private theorem lintegral_lintegral_map_restrict_le [SigmaFinite Q]
    (hM : IsFilteredPoissonRandomMeasure 𝓕 P M (Q.prod nnvolume))
    (hf : IsPredictableIntegrand 𝓕 f) {H : ℝ≥0 × Ω × E → ℝ≥0∞}
    (hH : IsPredictableIntegrand 𝓕 H) :
    ∫⁻ ω, ∫⁻ p, H (p.1, ω, p.2) ∂((M ω).restrict
        {p | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}).map (fun p ↦ (p.1, p.2.1)) ∂P =
      ∫⁻ ω, ∫⁻ p, f (p.1, ω, p.2) * H (p.1, ω, p.2) ∂(nnvolume.prod Q) ∂P := by
  have hK := measurable_indicator_le hf hH
  simp only [fun ω ↦ lintegral_map_restrict_le (μ := M ω) (measurable_section hf ω)
    (measurable_section hH ω)]
  refine (hM.lintegral_lintegral_eq_of_measurable_predictable (H := fun t ω x ↦
    {p : ℝ≥0 × (E × ℝ≥0) | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}.indicator
      (fun p ↦ H (p.1, ω, p.2.1)) (t, x)) hK).trans (lintegral_congr fun ω ↦ ?_)
  have hKω : Measurable ({p : ℝ≥0 × (E × ℝ≥0) | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}.indicator
      fun p ↦ H (p.1, ω, p.2.1)) :=
    (hK.mono (MeasurableSpace.prod_mono 𝓕.predictable_le_prod le_rfl) le_rfl).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hfH : Measurable fun p : ℝ≥0 × E ↦ f (p.1, ω, p.2) * H (p.1, ω, p.2) :=
    (measurable_section hf ω).mul (measurable_section hH ω)
  rw [lintegral_prod _ hKω.aemeasurable, lintegral_prod _ hfH.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  have hKt : Measurable fun x : E × ℝ≥0 ↦ {p : ℝ≥0 × (E × ℝ≥0) |
      (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}.indicator (fun p ↦ H (p.1, ω, p.2.1)) (t, x) :=
    hKω.comp measurable_prodMk_left
  rw [lintegral_prod _ hKt.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  -- the heights `u ≤ f(t, z)` have length `f(t, z)`
  have hu : (fun u : ℝ≥0 ↦ {p : ℝ≥0 × (E × ℝ≥0) | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}.indicator
      (fun p ↦ H (p.1, ω, p.2.1)) (t, z, u)) =
      {u : ℝ≥0 | (u : ℝ≥0∞) ≤ f (t, ω, z)}.indicator fun _ ↦ H (t, ω, z) := rfl
  rw [hu, lintegral_indicator_const
    (measurableSet_le measurable_coe_nnreal_ennreal measurable_const),
    nnvolume_setOf_coe_le, mul_comm]

/-! ### The stochastic intensity -/

/-- **The Poisson embedding, for a given process.** Let `M` be a Poisson random measure of
intensity `dt ⊗ (Q ⊗ du)` relative to `𝓕`, with `Q` σ-finite, and let `f ≥ 0` be predictable with
`∫_{(0, T] × E} f dt dQ < ∞` for all `T` on an almost sure event `Ω₀` of `𝓕 0`. If `N` is a
temporal point process adapted to `𝓕` which is almost surely the image under `(t, z, u) ↦ (t, z)` of
the points of `M` with `u ≤ f(t, z)`, then `N` has stochastic intensity `f` relative to `Q`. -/
theorem hasStochasticIntensity_of_ae_eq_map_restrict [SigmaFinite Q]
    (hM : IsFilteredPoissonRandomMeasure 𝓕 P M (Q.prod nnvolume))
    (hf : IsPredictableIntegrand 𝓕 f) {Ω₀ : Set Ω} (hΩ₀ : MeasurableSet[𝓕 0] Ω₀)
    (hP : ∀ᵐ ω ∂P, ω ∈ Ω₀)
    (hfin : ∀ ω ∈ Ω₀, ∀ T : ℝ≥0,
      ∫⁻ p in Ioc 0 T ×ˢ univ, f (p.1, ω, p.2) ∂(nnvolume.prod Q) < ∞)
    {N : Ω → TemporalPointMeasure E}
    (hN : Adapted 𝓕 fun t ω ↦ (N ω : Measure (ℝ≥0 × E)).restrict (Iic t ×ˢ univ))
    (hNM : ∀ᵐ ω ∂P, (N ω : Measure (ℝ≥0 × E)) =
      ((M ω).restrict {p | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}).map fun p ↦ (p.1, p.2.1)) :
    HasStochasticIntensity P 𝓕 N Q f := by
  -- the compensator has the density `f` on `Ω₀` and `0` elsewhere
  let g : ℝ≥0 × Ω × E → ℝ≥0∞ := fun q ↦ Ω₀.indicator (fun ω ↦ f (q.1, ω, q.2.2)) q.2.1
  have hg : IsPredictableIntegrand 𝓕 g := by
    classical
    refine isPredictableIntegrand_iff.2 ?_
    convert (isPredictableIntegrand_iff.1 hf).indicator
      ((measurableSet_predictable_univ_prod hΩ₀).prod .univ) using 1
    ext q
    simp [g, indicator_apply]
  have hgf {ω : Ω} (hω : ω ∈ Ω₀) (p : ℝ≥0 × E) : g (p.1, ω, p.2) = f (p.1, ω, p.2) :=
    indicator_of_mem hω _
  obtain ⟨A, hA, hApred, hAg⟩ := exists_markedLocallyFiniteMeasure_eq_withDensity (Q := Q) hg
    fun ω T ↦ by
      by_cases hω : ω ∈ Ω₀
      · simpa only [hgf hω] using hfin ω hω T
      · simp [g, hω]
  have hAf : ∀ᵐ ω ∂P, (A ω : Measure (ℝ≥0 × E)) =
      (nnvolume.prod Q).withDensity fun p ↦ f (p.1, ω, p.2) :=
    hP.mono fun ω hω ↦ by simp only [hAg, hgf hω]
  refine hasStochasticIntensity_iff.2 ⟨‹_›, hf, A,
    isCompensator_iff.2 ⟨hN, hA, hApred, fun H hH ↦ ?_⟩, hAf⟩
  calc ∫⁻ ω, ∫⁻ p, H (p.1, ω, p.2) ∂(N ω : Measure (ℝ≥0 × E)) ∂P
      = ∫⁻ ω, ∫⁻ p, H (p.1, ω, p.2) ∂((M ω).restrict
          {p | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}).map (fun p ↦ (p.1, p.2.1)) ∂P :=
        lintegral_congr_ae (hNM.mono fun ω hω ↦ by simp only [hω])
    _ = ∫⁻ ω, ∫⁻ p, f (p.1, ω, p.2) * H (p.1, ω, p.2) ∂(nnvolume.prod Q) ∂P :=
        lintegral_lintegral_map_restrict_le hM hf hH
    _ = ∫⁻ ω, ∫⁻ p, H (p.1, ω, p.2) ∂(A ω : Measure (ℝ≥0 × E)) ∂P := by
        refine lintegral_congr_ae (hAf.mono fun ω hω ↦ ?_)
        simp only [hω]
        exact (lintegral_withDensity_eq_lintegral_mul _ (measurable_section hf ω)
          (measurable_section hH ω)).symm

/-! ### Existence for a complete filtration -/

/-- The integral of `φ` over the times `t > 0` with `∫_{(0, t] × E} φ ≤ c` is at most `c`. -/
private theorem setLIntegral_setOf_setLIntegral_Ioc_prod_le (φ : ℝ≥0 × E → ℝ≥0∞)
    (μ : Measure (ℝ≥0 × E)) (c : ℝ≥0∞) :
    ∫⁻ p in {t | 0 < t ∧ ∫⁻ q in Ioc 0 t ×ˢ univ, φ q ∂μ ≤ c} ×ˢ univ, φ p ∂μ ≤ c := by
  have hfst {T : Set ℝ≥0} (hT : MeasurableSet T) :
      ∫⁻ p in T ×ˢ univ, φ p ∂μ = ∫⁻ _ in T, 1 ∂(μ.withDensity φ).fst := by
    rw [setLIntegral_one, Measure.fst_apply hT, ← prod_univ, withDensity_apply _ (hT.prod .univ)]
  simp only [hfst measurableSet_Ioc]
  rw [hfst (measurableSet_setOf_setLIntegral_Ioc_le _ _ _ _)]
  exact setLIntegral_setOf_setLIntegral_Ioc_le _ _ _ _

/-- The integral of a predictable `H ≥ 0` against the thinned image is almost everywhere
measurable. -/
private theorem aemeasurable_lintegral_map_restrict_le [SigmaFinite Q]
    (hM : IsFilteredPoissonRandomMeasure 𝓕 P M (Q.prod nnvolume))
    (hf : IsPredictableIntegrand 𝓕 f) {H : ℝ≥0 × Ω × E → ℝ≥0∞}
    (hH : IsPredictableIntegrand 𝓕 H) :
    AEMeasurable (fun ω ↦ ∫⁻ p, H (p.1, ω, p.2) ∂((M ω).restrict
      {p | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}).map (fun p ↦ (p.1, p.2.1))) P := by
  simp only [fun ω ↦ lintegral_map_restrict_le (μ := M ω) (measurable_section hf ω)
    (measurable_section hH ω)]
  obtain ⟨κ, _, hκ⟩ := ProbabilityTheory.Kernel.exists_isSFiniteKernel_ae_eq
    hM.measurable.aemeasurable
    (measurableSet_spanningSets (nnvolume.prod (Q.prod nnvolume))) (iUnion_spanningSets _)
    (ae_all_iff.2 hM.isPoissonRandomMeasure.ae_ne_top_spanningSets)
  have hK := ((measurable_indicator_le hf hH).mono
    (MeasurableSpace.prod_mono 𝓕.predictable_le_prod le_rfl) le_rfl).comp
      (f := fun q : Ω × (ℝ≥0 × (E × ℝ≥0)) ↦ ((q.2.1, q.1), q.2.2)) (by fun_prop)
  refine ⟨_, hK.lintegral_kernel_prod_right' (κ := κ), ?_⟩
  filter_upwards [hκ] with ω hω
  rw [hω]
  rfl

/-- Almost surely the thinned image has finitely many points in every `(0, T] × E`. -/
private theorem ae_map_restrict_le_Ioc_lt_top [SigmaFinite Q]
    (hM : IsFilteredPoissonRandomMeasure 𝓕 P M (Q.prod nnvolume))
    (hf : IsPredictableIntegrand 𝓕 f)
    (hfin : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      ∫⁻ p in Ioc 0 T ×ˢ univ, f (p.1, ω, p.2) ∂(nnvolume.prod Q) < ∞) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ((M ω).restrict {p | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}).map
      (fun p ↦ (p.1, p.2.1)) (Ioc 0 T ×ˢ univ) < ∞ := by
  have := hM.isProbabilityMeasure
  -- `D n` consists of the times `t > 0` with `∫_{(0, t] × E} f ≤ n`
  let D (n : ℕ) : Set (ℝ≥0 × Ω) := {p | 0 < p.1 ∧
    ∫⁻ q in Ioc 0 p.1 ×ˢ univ, f (q.1, p.2, q.2) ∂(nnvolume.prod Q) ≤ n}
  let H (n : ℕ) : ℝ≥0 × Ω × E → ℝ≥0∞ := fun q ↦ (D n).indicator 1 (q.1, q.2.1)
  have hD (n : ℕ) : MeasurableSet[𝓕.predictable] (D n) :=
    (𝓕.measurable_fst_predictable measurableSet_Ioi).inter
      (measurable_setLIntegral_Ioc_prod hf univ measurableSet_Iic)
  have hH (n : ℕ) : IsPredictableIntegrand 𝓕 (H n) := by
    refine isPredictableIntegrand_iff.2 ?_
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact (measurable_one.indicator (hD n)).comp measurable_fst
  have hDω (n : ℕ) (ω : Ω) : MeasurableSet {t | (t, ω) ∈ D n} :=
    (𝓕.predictable_le_prod _ (hD n)).preimage measurable_prodMk_right
  have hint (n : ℕ) := lintegral_lintegral_map_restrict_le hM hf (hH n)
  have hle (n : ℕ) (ω : Ω) :
      ∫⁻ p, f (p.1, ω, p.2) * H n (p.1, ω, p.2) ∂(nnvolume.prod Q) ≤ n := by
    refine Eq.trans_le ?_ (setLIntegral_setOf_setLIntegral_Ioc_prod_le
      (fun p ↦ f (p.1, ω, p.2)) (nnvolume.prod Q) n)
    have hs : MeasurableSet ({t | 0 < t ∧ ∫⁻ q in Ioc 0 t ×ˢ univ, f (q.1, ω, q.2)
        ∂(nnvolume.prod Q) ≤ n} ×ˢ univ : Set (ℝ≥0 × E)) := (hDω n ω).prod .univ
    rw [← lintegral_indicator hs]
    classical
    exact lintegral_congr fun p ↦ by simp [H, D, indicator_apply]
  have hae (n : ℕ) := ae_lt_top' (aemeasurable_lintegral_map_restrict_le hM hf (hH n))
    ((hint n).trans_le ((lintegral_mono (hle n)).trans (by simp))|>.trans_lt
      (ENNReal.natCast_lt_top n)).ne
  filter_upwards [ae_all_iff.2 hae, hfin] with ω hω hfω T
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hfω T).ne
  refine (lintegral_indicator_one (measurableSet_Ioc.prod .univ)).symm.trans_lt
    ((lintegral_mono fun p ↦ ?_).trans_lt (hω n))
  by_cases hp : p ∈ (Ioc 0 T ×ˢ univ : Set (ℝ≥0 × E))
  swap
  · rw [indicator_of_notMem hp]
    exact zero_le
  rw [indicator_of_mem hp]
  have hpD : (p.1, ω) ∈ D n := ⟨hp.1.1, (lintegral_mono_set
    (prod_mono (Ioc_subset_Ioc_right hp.1.2) subset_rfl)).trans hn.le⟩
  simp only [H, indicator_of_mem hpD, Pi.one_apply, le_refl]

/-- The part of the thinned image up to the time `t` is almost surely equal to a random measure
known at the time `t`. -/
private theorem exists_measurable_ae_eq_restrict_map_restrict_le [SigmaFinite Q]
    (hM : IsFilteredPoissonRandomMeasure 𝓕 P M (Q.prod nnvolume))
    (hf : IsPredictableIntegrand 𝓕 f) (t : ℝ≥0) :
    ∃ g : Ω → Measure (ℝ≥0 × E), Measurable[𝓕 t] g ∧ ∀ᵐ ω ∂P, g ω =
      (((M ω).restrict {p | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}).map
        fun p ↦ (p.1, p.2.1)).restrict (Iic t ×ˢ univ) := by
  have hπ : Measurable fun p : ℝ≥0 × (E × ℝ≥0) ↦ (p.1, p.2.1) := by fun_prop
  have hS (ω : Ω) : MeasurableSet
      {p : ℝ≥0 × (E × ℝ≥0) | (p.2.2 : ℝ≥0∞) ≤ f (min p.1 t, ω, p.2.1)} :=
    measurableSet_le (by fun_prop) (hf.measurable.comp (by fun_prop :
      Measurable fun p : ℝ≥0 × (E × ℝ≥0) ↦ ((min p.1 t, ω), p.2.1)))
  have hs := measurableSet_spanningSets (nnvolume.prod (Q.prod nnvolume))
  have hR := hM.measurable_restrict_Iic t
  have hRfin (n : ℕ) : ∀ᵐ ω ∂P.trim (𝓕.le t), (M ω).restrict (Iic t ×ˢ univ)
      (spanningSets (nnvolume.prod (Q.prod nnvolume)) n) ≠ ∞ := by
    have hbad : MeasurableSet[𝓕 t] {ω | ¬(M ω).restrict (Iic t ×ˢ univ)
        (spanningSets (nnvolume.prod (Q.prod nnvolume)) n) ≠ ∞} :=
      (((Measure.measurable_coe (hs n)).comp hR) (measurableSet_singleton ∞).compl).compl
    rw [ae_iff, trim_measurableSet_eq _ hbad]
    exact ae_iff.1 ((hM.isPoissonRandomMeasure.ae_ne_top_spanningSets n).mono fun ω hω ↦
      ne_top_of_le_ne_top hω (Measure.restrict_apply_le _ _))
  obtain ⟨κ, _, hκ⟩ := ProbabilityTheory.Kernel.exists_isSFiniteKernel_ae_eq
    hR.aemeasurable hs (iUnion_spanningSets _) (ae_all_iff.2 hRfin)
  refine ⟨fun ω ↦ ((κ ω).restrict {p | (p.2.2 : ℝ≥0∞) ≤ f (min p.1 t, ω, p.2.1)}).map
    fun p ↦ (p.1, p.2.1), ?_, ?_⟩
  · have hi := measurable_inclusion_predictable (𝓕 := 𝓕) (i := t)
    have hf' := isPredictableIntegrand_iff.1 hf
    let _ : MeasurableSpace Ω := 𝓕 t
    refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
    have hm : Measurable fun q : Ω × (ℝ≥0 × (E × ℝ≥0)) ↦ f (min q.2.1 t, q.1, q.2.2.1) :=
      hf'.comp ((hi.comp ((((measurable_fst.comp measurable_snd).min
        measurable_const).subtype_mk (h := fun _ ↦ min_le_right _ _)).prodMk
          measurable_fst)).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have hT : MeasurableSet {q : Ω × (ℝ≥0 × (E × ℝ≥0)) | (q.2.1, q.2.2.1) ∈ C ∧
        (q.2.2.2 : ℝ≥0∞) ≤ f (min q.2.1 t, q.1, q.2.2.1)} :=
      (hC.preimage (hπ.comp measurable_snd)).inter (measurableSet_le (by fun_prop) hm)
    convert Kernel.measurable_kernel_prodMk_left (κ := κ) hT using 2 with ω
    rw [Measure.map_apply hπ hC, Measure.restrict_apply (hπ hC)]
    rfl
  · filter_upwards [ae_of_ae_trim (𝓕.le t) hκ] with ω hω
    rw [hω, Measure.restrict_map hπ (measurableSet_Iic.prod .univ),
      Measure.restrict_restrict (hS ω),
      Measure.restrict_restrict (hπ (measurableSet_Iic.prod .univ))]
    congr 2
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Iic, mem_univ, and_true, mem_preimage]
    exact ⟨fun h ↦ ⟨h.2, by simpa only [min_eq_left h.2] using h.1⟩,
      fun h ↦ ⟨by simpa only [min_eq_left h.1] using h.2, h.1⟩⟩

/-- Almost surely the thinned image is a temporal point measure. -/
private theorem ae_exists_eq_map_restrict_le [MeasurableSpace.CountablyGenerated E] [SigmaFinite Q]
    (hM : IsFilteredPoissonRandomMeasure 𝓕 P M (Q.prod nnvolume))
    (hf : IsPredictableIntegrand 𝓕 f)
    (hfin : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      ∫⁻ p in Ioc 0 T ×ˢ univ, f (p.1, ω, p.2) ∂(nnvolume.prod Q) < ∞) :
    ∀ᵐ ω ∂P, ∃ ν : TemporalPointMeasure E, (ν : Measure (ℝ≥0 × E)) =
      ((M ω).restrict {p | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}).map fun p ↦ (p.1, p.2.1) := by
  have h0 : (nnvolume.prod (Q.prod nnvolume)) ({0} ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  filter_upwards [ae_map_restrict_le_Ioc_lt_top hM hf hfin,
    hM.isPoissonRandomMeasure.ae_isIntegerValued, hM.isPoissonRandomMeasure.ae_eq_zero h0]
    with ω hω hint hzero
  have hz : ((M ω).restrict {p | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}).map
      (fun p ↦ (p.1, p.2.1)) ({0} ×ˢ univ) = 0 := by
    rw [Measure.map_apply (by fun_prop) ((measurableSet_singleton 0).prod .univ)]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
      (measure_mono_null (t := {0} ×ˢ univ) (fun p hp ↦ ⟨hp.1, trivial⟩) hzero)
  have hI := (hint.restrict (A := {p | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)})).map
    (f := fun p ↦ (p.1, p.2.1))
  generalize ((M ω).restrict {p | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}).map
    (fun p ↦ (p.1, p.2.1)) = I at hω hz hI ⊢
  have := Measure.isFiniteMeasureOnCompacts_fst_iff.2 fun K hK ↦
    measure_prod_univ_lt_top_of_forall_Ioc hz hω hK
  exact ⟨.mk (.mk I hI) (by simpa using hz), by simp⟩

/-- **The Poisson embedding.** Let `M` be a Poisson random measure of intensity `dt ⊗ (Q ⊗ du)`
relative to a complete filtration `𝓕`, with `Q` σ-finite on a countably generated mark space, and
let `f ≥ 0` be predictable with `∫_{(0, T] × E} f dt dQ < ∞` for all `T` almost surely. Then some
temporal point process `N` with stochastic intensity `f` relative to `Q` is almost surely the image
under `(t, z, u) ↦ (t, z)` of the points of `M` with `u ≤ f(t, z)`. -/
theorem exists_hasStochasticIntensity_ae_eq_map_restrict [MeasurableSpace.CountablyGenerated E]
    [SigmaFinite Q] [𝓕.IsComplete P]
    (hM : IsFilteredPoissonRandomMeasure 𝓕 P M (Q.prod nnvolume))
    (hf : IsPredictableIntegrand 𝓕 f)
    (hfin : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      ∫⁻ p in Ioc 0 T ×ˢ univ, f (p.1, ω, p.2) ∂(nnvolume.prod Q) < ∞) :
    ∃ N : Ω → TemporalPointMeasure E, HasStochasticIntensity P 𝓕 N Q f ∧
      ∀ᵐ ω ∂P, (N ω : Measure (ℝ≥0 × E)) =
        ((M ω).restrict {p | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}).map fun p ↦ (p.1, p.2.1) := by
  have hex := ae_exists_eq_map_restrict_le hM hf hfin
  have : Nonempty (TemporalPointMeasure E) := by
    have := hM.isProbabilityMeasure
    obtain ⟨_, ν, _⟩ := hex.exists
    exact ⟨ν⟩
  choose! N hN using fun ω (h : ∃ ν : TemporalPointMeasure E, (ν : Measure (ℝ≥0 × E)) =
    ((M ω).restrict {p | (p.2.2 : ℝ≥0∞) ≤ f (p.1, ω, p.2.1)}).map fun p ↦ (p.1, p.2.1)) ↦ h
  have hNae := hex.mono hN
  refine ⟨N, hasStochasticIntensity_of_ae_eq_map_restrict hM hf
    (Filtration.IsComplete.measurableSet_of_null (μ := P) hfin 0).of_compl hfin (fun _ h ↦ h)
    (fun t C hC ↦ ?_) hNae, hNae⟩
  obtain ⟨g, hg, hgN⟩ := exists_measurable_ae_eq_restrict_map_restrict_le hM hf t
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hg hC) ?_
  filter_upwards [hgN, hNae] with ω h₁ h₂
  exact iff_of_eq (congrArg (· ∈ C) ((congrArg (·.restrict (Iic t ×ˢ univ)) h₂).trans h₁.symm))

end TauCeti
