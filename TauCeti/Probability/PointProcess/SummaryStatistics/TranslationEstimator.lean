/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.SummaryStatistics.ReducedSecondMoment
public import TauCeti.MeasureTheory.Group.StandardBorel
import TauCeti.MeasureTheory.Group.Measure

/-!
# The translation-corrected estimator of the reduced second moment measure

From the points of a point process `N` observed in a window `W`, the reduced second moment
measure `𝒦` of a second-order intensity-reweighted stationary process is estimated by
`𝒦̂(B) = ∑^{≠}_{x, y ∈ N ∩ W} 1[y - x ∈ B] / (ρ(x) ρ(y) |W ∩ (W + y - x)|)`
(`Set.translationEstimator`). The edge correction `1/|W ∩ (W + h)|`, read as `0` where the
overlap vanishes, is `Set.translationWeight`. On an additive commutative group with a
translation-invariant reference measure `μ`, a pair at offset `h` can be observed only when
its first point lies in `W ∩ (W - h)`, a set of the same measure as `W ∩ (W + h)`.

In this setting, if the measurable window has finite measure, the
estimator is unbiased for every measurable `B` all of whose offsets `h` have an overlap of
positive measure: `𝔼 𝒦̂(B) = 𝒦(B)` (`TauCeti.lintegral_translationEstimator`).

## Main definitions

* `Set.translationWeight W μ h`: the edge correction `1/μ(W ∩ (W + h))`, with `a/0 = 0`.
* `Set.translationEstimator W μ ρ B ν`: the translation-corrected estimate of `𝒦(B)` from
  the observed measure `ν`.

## Main results

* `TauCeti.lintegral_translationEstimator`: the translation-corrected estimator is unbiased.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, (4.14) and Lemma 4.2.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, p. 212.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal

open TauCeti MeasureTheory.Measure

namespace Set

section Definitions

variable {G : Type*} [MeasurableSpace G]

/-- The **translation edge correction** `1/μ(W ∩ (W + h))`, read as `0` where the overlap of `W`
with its translate by `h` has measure zero. -/
def translationWeight [Add G] (W : Set G) (μ : Measure G) (h : G) : ℝ≥0∞ :=
  if μ (W ∩ (· + h) '' W) = 0 then 0 else (μ (W ∩ (· + h) '' W))⁻¹

theorem translationWeight_def [Add G] (W : Set G) (μ : Measure G) (h : G) :
    translationWeight W μ h =
      if μ (W ∩ (· + h) '' W) = 0 then 0 else (μ (W ∩ (· + h) '' W))⁻¹ :=
  (rfl)

/-- Where the overlap `W ∩ (W + h)` has positive measure, the translation weight is its
reciprocal. -/
theorem translationWeight_of_ne_zero [Add G] {W : Set G} {μ : Measure G} {h : G}
    (hW : μ (W ∩ (· + h) '' W) ≠ 0) : translationWeight W μ h = (μ (W ∩ (· + h) '' W))⁻¹ := by
  simp [translationWeight_def, hW]

/-- Where the overlap `W ∩ (W + h)` has measure zero, the translation weight is `0`. -/
@[simp]
theorem translationWeight_of_eq_zero [Add G] {W : Set G} {μ : Measure G} {h : G}
    (hW : μ (W ∩ (· + h) '' W) = 0) : translationWeight W μ h = 0 := by
  simp [translationWeight_def, hW]

/-- The translation weight is finite even when the overlap has measure zero. -/
@[simp]
theorem translationWeight_ne_top [Add G] (W : Set G) (μ : Measure G) (h : G) :
    translationWeight W μ h ≠ ∞ := by
  rw [translationWeight_def]
  split
  · exact ENNReal.zero_ne_top
  · exact ENNReal.inv_ne_top.mpr ‹_›

/-- Reversing the offset preserves the weight for a right-invariant reference measure. -/
@[simp]
theorem translationWeight_neg [AddGroup G] [MeasurableAdd G] (W : Set G)
    (μ : Measure G) [μ.IsAddRightInvariant] (h : G) :
    translationWeight W μ (-h) = translationWeight W μ h := by
  rw [translationWeight_def, translationWeight_def, ← measure_preimage_add_right_inter μ h W W,
    image_add_right, neg_neg, inter_comm W]

/-- The translation weight of a measurable window on which `μ` is s-finite, for example one of
finite measure, is a measurable function of the offset. -/
theorem measurable_translationWeight [AddGroup G] [MeasurableSub₂ G] {W : Set G}
    (hW : MeasurableSet W) (μ : Measure G) [SFinite (μ.restrict W)] :
    Measurable (translationWeight W μ) := by
  -- The overlap at `h` is the `μ|_W`-measure of the section at `h` of `{(x, h) | x - h ∈ W}`.
  have hm : Measurable fun h ↦ μ (W ∩ (· + h) '' W) := by
    simp_rw [inter_comm W, ← Measure.restrict_apply' hW, image_add_right, ← sub_eq_add_neg]
    exact measurable_measure_prodMk_right (measurable_sub hW)
  exact Measurable.ite (hm (measurableSet_singleton 0)) measurable_const hm.inv

variable [Add G] [Sub G]

/-- The **translation-corrected estimator**
`𝒦̂(B) = ∑^{≠}_{x, y ∈ ν ∩ W} 1[y - x ∈ B] / (ρ(x) ρ(y) μ(W ∩ (W + y - x)))` of the reduced second
moment measure from the observed measure `ν`, with the conventions `a/0 = 0` of
`TauCeti.pairWeight` and `Set.translationWeight`. -/
def translationEstimator (W : Set G) (μ : Measure G) (ρ : G → ℝ≥0) (B : Set G)
    (ν : Measure G) : ℝ≥0∞ :=
  pairSum ν fun x y ↦ W.indicator 1 x * W.indicator 1 y * B.indicator 1 (y - x) *
    pairWeight ρ x y * translationWeight W μ (y - x)

theorem translationEstimator_def (W : Set G) (μ : Measure G) (ρ : G → ℝ≥0) (B : Set G)
    (ν : Measure G) :
    translationEstimator W μ ρ B ν = pairSum ν fun x y ↦ W.indicator 1 x * W.indicator 1 y *
      B.indicator 1 (y - x) * pairWeight ρ x y * translationWeight W μ (y - x) :=
  (rfl)

/-- No pair contributes to the estimate for the empty offset set. -/
@[simp]
theorem translationEstimator_empty (W : Set G) (μ : Measure G) (ρ : G → ℝ≥0) (ν : Measure G) :
    translationEstimator W μ ρ ∅ ν = 0 := by
  simp [translationEstimator_def]

/-- With no observations the translation-corrected estimate is zero. -/
@[simp]
theorem translationEstimator_zero_measure (W : Set G) (μ : Measure G) (ρ : G → ℝ≥0) (B : Set G) :
    translationEstimator W μ ρ B 0 = 0 := by
  simp [translationEstimator_def]

/-- The estimator depends only on the observations inside the measurable window. -/
@[simp]
theorem translationEstimator_restrict {W : Set G} (hW : MeasurableSet W) (μ : Measure G)
    (ρ : G → ℝ≥0) (B : Set G) (ν : Measure G) :
    translationEstimator W μ ρ B (ν.restrict W) = translationEstimator W μ ρ B ν := by
  rw [translationEstimator_def, translationEstimator_def, pairSum_restrict ν hW]
  congr 1
  funext x y
  by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> simp [hx, hy]

/-- Enlarging the offset set increases the translation-corrected estimator. -/
@[gcongr]
theorem translationEstimator_mono (W : Set G) (μ : Measure G) (ρ : G → ℝ≥0)
    {B B' : Set G} (h : B ⊆ B') (ν : Measure G) :
    translationEstimator W μ ρ B ν ≤ translationEstimator W μ ρ B' ν := by
  unfold translationEstimator
  gcongr

end Definitions

end Set

namespace TauCeti

/-- For measurable windows, offset sets and weights, the translation-corrected estimator
is measurable in the observed point measure when the restricted reference measure is s-finite. -/
theorem measurable_translationEstimator {G : Type*} [TopologicalSpace G] [R1Space G]
    [SigmaCompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [StandardBorelSpace G]
    [AddGroup G] [MeasurableSub₂ G] {W B : Set G} (hW : MeasurableSet W)
    (μ : Measure G) [SFinite (μ.restrict W)] {ρ : G → ℝ≥0} (hρ : Measurable ρ)
    (hB : MeasurableSet B) :
    Measurable fun ξ : PointMeasure G ↦ translationEstimator W μ ρ B (ξ : Measure G) := by
  unfold translationEstimator
  apply PointMeasure.measurable_pairSum
  have hoff : Measurable fun p : G × G ↦ p.2 - p.1 := measurable_snd.sub measurable_fst
  have hw : Measurable (W.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator hW
  exact ((((hw.comp measurable_fst).mul (hw.comp measurable_snd)).mul
    ((measurable_one.indicator hB).comp hoff)).mul (measurable_pairWeight hρ)).mul
      ((measurable_translationWeight hW μ).comp hoff)


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {G : Type*} [TopologicalSpace G] [R1Space G] [SigmaCompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [StandardBorelSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G]

/-- **Unbiasedness of the translation-corrected estimator.** On an additive commutative
group, let `N` be second-order intensity-reweighted stationary with respect to a
translation-invariant measure `μ`, let the
window `W` be measurable of finite measure, and let `B` be measurable with
`μ(W ∩ (W + h)) > 0` for every `h ∈ B`. Then the mean of the estimate `𝒦̂(B)` is the reduced
second moment `𝒦_A(B)`, for every measurable window `A` with `0 < μ(A) < ∞`. -/
theorem lintegral_translationEstimator {μ : Measure G} [μ.IsAddLeftInvariant]
    {N : Ω → PointMeasure G} (hN : AEMeasurable N P) {ρ : G → ℝ≥0} (hρ : Measurable ρ)
    (hrs : IsReweightedStationary P N μ ρ) {W B : Set G} (hW : MeasurableSet W) (hWf : μ W < ∞)
    (hB : MeasurableSet B) (hWB : ∀ h ∈ B, 0 < μ (W ∩ (· + h) '' W)) {A : Set G}
    (hA : MeasurableSet A) (hA0 : 0 < μ A) (hAf : μ A < ∞) :
    ∫⁻ ω, translationEstimator W μ ρ B (N ω : Measure G) ∂P = reducedSecondMoment P N μ ρ A B := by
  have : MeasurableNeg G := measurableNeg_of_measurableAdd₂
  obtain ⟨𝒦, h𝒦σ, h𝒦⟩ := isReweightedStationary_iff.1 hrs
  rw [h𝒦 A hA hA0 hAf B hB]
  rcases eq_or_ne (μ W) 0 with hW0 | hW0
  · -- A null window has null overlaps, so there are no offsets to estimate.
    have hB0 : B = ∅ := eq_empty_of_forall_notMem fun h hh ↦
      (hWB h hh).ne' (measure_mono_null inter_subset_left hW0)
    simp [hB0]
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hWf.ne
  -- The estimator is the reweighted pair sum of a function of the first point and the offset.
  set F : G → G → ℝ≥0∞ := fun x h ↦
    W.indicator 1 (x + h) * (B.indicator 1 h * translationWeight W μ h)
  have hF : Measurable (uncurry F) :=
    ((measurable_one.indicator hW).comp measurable_add).mul
      (((measurable_one.indicator hB).mul (measurable_translationWeight hW μ)).comp measurable_snd)
  have hest (ω : Ω) : translationEstimator W μ ρ B (N ω : Measure G) =
      pairSum (N ω : Measure G) fun x y ↦
        W.indicator 1 x * F x (y - x) * pairWeight ρ x y := by
    rw [translationEstimator_def]
    congr 1
    funext x y
    simp only [F, add_sub_cancel]
    ring
  simp_rw [hest]
  rw [lintegral_pairSum_indicator_mul_pairWeight hN hρ h𝒦 hW hW0 hF,
    lintegral_lintegral_swap hF.aemeasurable, ← lintegral_indicator_one hB]
  refine lintegral_congr fun h ↦ ?_
  -- The integral over the first point is `1_B(h) μ(W ∩ (W + h)) / μ(W ∩ (W + h))`.
  have hWh : MeasurableSet ((· + h) ⁻¹' W) := measurable_add_const h hW
  have hind (x : G) : W.indicator (1 : G → ℝ≥0∞) (x + h) = ((· + h) ⁻¹' W).indicator 1 x :=
    (indicator_comp_right (g := 1) (· + h)).symm
  simp only [F, hind]
  rw [lintegral_mul_const _ (measurable_one.indicator hWh), lintegral_indicator_one hWh,
    Measure.restrict_apply hWh, measure_preimage_add_right_inter]
  by_cases hh : h ∈ B
  · have h0 := hWB h hh
    have hf : μ (W ∩ (· + h) '' W) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hWf.ne
    rw [indicator_of_mem hh, translationWeight_of_ne_zero h0.ne', Pi.one_apply, one_mul,
      ENNReal.mul_inv_cancel h0.ne' hf]
  · simp [hh]

end TauCeti
