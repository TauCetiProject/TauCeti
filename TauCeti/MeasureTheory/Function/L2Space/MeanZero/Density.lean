/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L2Space.MeanZero
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.MeasureTheory.Function.Lp.Const

/-!
# Density of bounded continuous mean-zero functions in `L²₀`

Let `X` be a normal space with a σ-algebra that contains the open sets, and `P` a weakly regular
measure on `X`. Bounded continuous functions are dense in `Lᵖ(P)` for `p < ∞`: up to a set of
small measure, a measurable set lies between a closed set and an open set, and Urysohn's lemma gives
a continuous function between their indicators. If `P` is finite, centering this dense set for
`p = 2` along the orthogonal projection onto `MeasureTheory.Measure.meanZeroL2` shows that bounded
continuous mean-zero functions are dense in `L²₀(P)`.

Mathlib has the density in `Lᵖ` as `MeasureTheory.Lp.boundedContinuousFunction_dense`, for the Borel
σ-algebra and with a second-countability assumption on `X` or on the codomain.

## Main results

* `MeasureTheory.Lp.dense_setOfPred_ae_eq_boundedContinuousFunction`: density of the bounded
  continuous functions in `Lᵖ(P)`.
* `MeasureTheory.Measure.meanZeroL2_subset_closure_boundedContinuous`: density of bounded
  continuous mean-zero elements in `L²₀(P)`.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [NormalSpace X]
  [OpensMeasurableSpace X]

/-- The indicator function of a measurable set of finite measure, times a vector, is approximated in
`Lᵖ` by bounded continuous functions in `Lᵖ`. -/
private theorem exists_boundedContinuous_eLpNorm_sub_indicator_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} (hp : p ≠ ∞) (P : Measure X)
    [P.WeaklyRegular] (c : E) {t : Set X} (ht : MeasurableSet t) (htP : P t ≠ ∞) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ g : X →ᵇ E, MemLp g p P ∧ eLpNorm (⇑g - t.indicator fun _ ↦ c) p P ≤ ε := by
  obtain ⟨η, hη, h⟩ := exists_eLpNorm_indicator_le (μ := P) hp c hε
  have hη2 : (η : ℝ≥0∞) / 2 ≠ 0 := by simpa using hη.ne'
  obtain ⟨F, hFt, hF, hFη⟩ := ht.exists_isClosed_sdiff_lt htP hη2
  obtain ⟨V, htV, hV, hVP, hVη⟩ := ht.exists_isOpen_sdiff_lt htP hη2
  obtain ⟨u, hu0, hu1, hu⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hF
    (disjoint_compl_left_iff_subset.2 (hFt.trans htV))
  have hnorm (x : X) : ‖u x • c‖ ≤ ‖c‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hu x).1]
    exact mul_le_of_le_one_left (norm_nonneg c) (hu x).2
  have hmeas : AEStronglyMeasurable (fun x ↦ u x • c) P :=
    u.continuous.aestronglyMeasurable.smul_const c
  refine ⟨.ofNormedAddCommGroup (fun x ↦ u x • c) (by fun_prop) _ hnorm,
    (memLp_indicator_const p hV.measurableSet.nullMeasurableSet c (.inr hVP.ne)).mono hmeas
      (ae_of_all _ fun x ↦ ?_), ?_⟩
  · by_cases hxV : x ∈ V
    · simpa [hxV] using hnorm x
    · simp [hu0 hxV, hxV]
  refine (eLpNorm_mono (hmeas.sub (aestronglyMeasurable_const.indicator ht))
    (g := (V \ F).indicator fun _ ↦ c) fun x ↦ ?_).trans (h _ ?_ ?_)
  · by_cases hxF : x ∈ F
    · simp [hu1 hxF, hFt hxF]
    by_cases hxV : x ∈ V
    · by_cases hxt : x ∈ t
      · have hle : ‖u x • c - c‖ ≤ ‖c‖ := by
          rw [norm_sub_rev, show c - u x • c = (1 - u x) • c by rw [sub_smul, one_smul], norm_smul,
            Real.norm_of_nonneg (sub_nonneg.2 (hu x).2)]
          exact mul_le_of_le_one_left (norm_nonneg c) (sub_le_self _ (hu x).1)
        simpa [hxt, hxF, hxV] using hle
      · simpa [hxt, hxF, hxV] using hnorm x
    · have hxt : x ∉ t := fun hxt ↦ hxV (htV hxt)
      simp [hu0 hxV, hxV, hxt]
  · calc P (V \ F) ≤ P (V \ t) + P (t \ F) :=
          (measure_mono (sdiff_triangle V t F)).trans (measure_union_le _ _)
      _ ≤ η / 2 + η / 2 := add_le_add hVη.le hFη.le
      _ = η := ENNReal.add_halves _
  · exact (hV.measurableSet.diff hF.measurableSet).nullMeasurableSet

/-- **Density of bounded continuous functions in `Lᵖ`.** On a normal space whose σ-algebra contains
the open sets, and for a weakly regular measure, the bounded continuous functions in `Lᵖ` are dense
in `Lᵖ` for `p < ∞`. -/
theorem Lp.dense_setOfPred_ae_eq_boundedContinuousFunction (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (P : Measure X)
    [P.WeaklyRegular] : Dense {f : Lp E p P | ∃ g : X →ᵇ E, f =ᵐ[P] g} := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε ↦ ?_
  obtain ⟨_, hfg, hg, g, rfl⟩ := (Lp.memLp f).induction_dense hp
    (fun g ↦ MemLp g p P ∧ ∃ g' : X →ᵇ E, g = g')
    (fun c t ht htP ε hε ↦
      have ⟨g, hg, hgε⟩ := exists_boundedContinuous_eLpNorm_sub_indicator_le hp P c ht htP.ne hε
      ⟨g, hgε, hg, g, rfl⟩)
    (by
      rintro _ _ ⟨hg, g, rfl⟩ ⟨hg', g', rfl⟩
      exact ⟨hg.add hg', g + g', rfl⟩) hε.ne'
  refine ⟨hg.toLp g, ⟨g, hg.coeFn_toLp⟩, ?_⟩
  rwa [Metric.mem_closedEBall', ← Lp.toLp_coeFn f (Lp.memLp f), Lp.edist_toLp_toLp]

/-- On a normal space `X` whose σ-algebra contains the open sets, for a weakly regular finite
measure `P` and a Hilbert space `E`, bounded continuous mean-zero functions are dense in `L²₀(P)`,
obtained by centering `MeasureTheory.Lp.dense_setOfPred_ae_eq_boundedContinuousFunction`. -/
theorem Measure.meanZeroL2_subset_closure_boundedContinuous (P : Measure X) [IsFiniteMeasure P]
    (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [NormedSpace ℝ E] [P.WeaklyRegular] :
    (P.meanZeroL2 𝕜 (E := E) : Set (Lp E 2 P)) ⊆
      closure {u | u ∈ P.meanZeroL2 𝕜 ∧ ∃ g : X →ᵇ E, (u : X → E) =ᵐ[P] g} := by
  rw [← (P.meanZeroL2 𝕜 (E := E)).closure_image_starProjection_of_dense
    (Lp.dense_setOfPred_ae_eq_boundedContinuousFunction E (p := 2) (by norm_num) P)]
  refine closure_mono ?_
  rintro _ ⟨f, ⟨g, hfg⟩, rfl⟩
  refine ⟨Submodule.starProjection_apply_mem _ _, ?_⟩
  refine ⟨g - BoundedContinuousFunction.const X (⨍ x, f x ∂P), ?_⟩
  rw [Measure.starProjection_meanZeroL2_eq_sub_const_average]
  filter_upwards [Lp.coeFn_sub_const f (⨍ x, f x ∂P), hfg] with x hsub hg
  rw [hsub, hg]
  simp only [FunLike.coe_sub, BoundedContinuousFunction.const_apply, Pi.sub_apply]

end MeasureTheory
