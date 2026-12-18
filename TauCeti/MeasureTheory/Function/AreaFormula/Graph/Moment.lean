/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Graph.Basic
import TauCeti.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Comparing graph height moments with moments on the base

On a Lipschitz normal graph, the signed height moment differs from the base moment
by the surface factor minus one. Its absolute error is bounded by the squared
derivative energy times the height and test-function bounds.
-/

public noncomputable section

open Filter MeasureTheory Module Set
open scoped ENNReal NNReal Real

namespace TauCeti

private theorem measurable_sqrt_one_add_norm_fderiv_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u : E → ℝ) :
    Measurable fun x ↦ √(1 + ‖fderiv ℝ u x‖ ^ 2) :=
  (measurable_const.add ((measurable_fderiv ℝ u).norm.pow_const 2)).sqrt

private theorem norm_mul_le_of_abs_le {a b q M : ℝ} (ha : |a| ≤ q) (hb : |b| ≤ M)
    (hq : 0 ≤ q) : ‖a * b‖ ≤ q * M := by
  simpa only [Real.norm_eq_abs, abs_mul] using mul_le_mul ha hb (abs_nonneg _) hq

private theorem integrable_norm_fderiv_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) μ := by
  refine Integrable.of_bound ((measurable_fderiv ℝ u).norm.pow_const 2).aestronglyMeasurable
    ((K : ℝ) ^ 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hu) 2

private theorem integrable_sqrt_one_add_norm_fderiv_sq_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    {μ : Measure E} [IsFiniteMeasure μ] {w : E → ℝ} (hw : Measurable w)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, ‖w x‖ ≤ B) :
    Integrable (fun x ↦ √(1 + ‖fderiv ℝ u x‖ ^ 2) * w x) μ := by
  refine Integrable.of_bound
    ((measurable_sqrt_one_add_norm_fderiv_sq u).mul hw).aestronglyMeasurable
    ((1 + (K : ℝ) ^ 2 / 2) * B) ?_
  filter_upwards [hB] with x hx
  have hd : ‖fderiv ℝ u x‖ ^ 2 ≤ (K : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hu) 2
  have hj : √(1 + ‖fderiv ℝ u x‖ ^ 2) ≤ 1 + (K : ℝ) ^ 2 / 2 := by
    linarith [Real.sqrt_one_add_sq_sub_one_le_sq_div_two (‖fderiv ℝ u x‖)]
  rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul hj hx (norm_nonneg _) (by positivity)

private theorem norm_sqrt_one_add_sq_mul_sub_le {t w B : ℝ} (hw : ‖w‖ ≤ B) :
    ‖√(1 + t ^ 2) * w - w‖ ≤ (B / 2) * t ^ 2 := by
  rw [← sub_one_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_sqrt_one_add_sq t))]
  calc
    _ ≤ (t ^ 2 / 2) * B :=
      mul_le_mul (Real.sqrt_one_add_sq_sub_one_le_sq_div_two t) hw
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem integral_normalGraph_signedHeight
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    {D : Set E} (hD : MeasurableSet D) {ψ : E → ℝ} (hψ : Measurable ψ) :
    ∫ z in normalGraphEmbedding u '' D, z.fst * ψ z.snd ∂μHE[finrank ℝ E] =
      ∫ x in D, √(1 + ‖fderiv ℝ u x‖ ^ 2) * (u x * ψ x) := by
  set g : WithLp 2 (ℝ × E) → ℝ := fun z ↦ z.fst * ψ z.snd with hg_def
  have hg : Measurable g :=
    (WithLp.continuous_fst (p := 2) (α := ℝ) (β := E)).measurable.mul
      (hψ.comp (WithLp.continuous_snd (p := 2) (α := ℝ) (β := E)).measurable)
  rw [hu.restrict_euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_map_withDensity hD,
    integral_map hu.normalGraphEmbedding.continuous.measurable.aemeasurable
      hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_sqrt_one_add_norm_fderiv_sq u).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul, hg_def,
    normalGraphEmbedding_fst, normalGraphEmbedding_snd]

/-- On a Lipschitz normal graph over a measurable finite-volume base, replacing its
Hausdorff measure by base volume changes a bounded signed height moment by at most
half the squared derivative energy times the height and test bounds. -/
theorem _root_.LipschitzWith.abs_setIntegral_normalGraphEmbedding_image_sub_setIntegral_le_integral_norm_fderiv_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    {D : Set E} (hD : MeasurableSet D) (hvol : volume D ≠ ∞)
    {q M : ℝ} (hq : 0 ≤ q) (huq : ∀ x ∈ D, |u x| ≤ q)
    {ψ : E → ℝ} (hψ : Measurable ψ) (hψM : ∀ x ∈ D, |ψ x| ≤ M) :
    |(∫ z in normalGraphEmbedding u '' D, z.fst * ψ z.snd
        ∂μHE[finrank ℝ E]) - ∫ x in D, u x * ψ x| ≤
      (q * M / 2) * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by
    simpa only [Measure.restrict_apply_univ, lt_top_iff_ne_top] using hvol⟩
  set w : E → ℝ := fun x ↦ u x * ψ x with hw_def
  have hw : Measurable w := hu.continuous.measurable.mul hψ
  have hwB : ∀ᵐ x ∂volume.restrict D, ‖w x‖ ≤ q * M := by
    filter_upwards [ae_restrict_mem hD] with x hx
    simpa only [hw_def] using norm_mul_le_of_abs_le (huq x hx) (hψM x hx) hq
  have hwInt := Integrable.of_bound hw.aestronglyMeasurable (q * M) hwB
  have hjInt := integrable_sqrt_one_add_norm_fderiv_sq_mul hu hw hwB
  have hdInt := integrable_norm_fderiv_sq hu (volume.restrict D)
  have heq : (∫ z in normalGraphEmbedding u '' D, z.fst * ψ z.snd ∂μHE[finrank ℝ E]) =
      ∫ x in D, √(1 + ‖fderiv ℝ u x‖ ^ 2) * w x := integral_normalGraph_signedHeight hu hD hψ
  rw [heq, ← integral_sub hjInt hwInt, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (hdInt.const_mul _) ?_
  filter_upwards [hwB] with x hx
  exact norm_sqrt_one_add_sq_mul_sub_le hx

/-- Transporting a normal graph by an isometric equivalence preserves the comparison
between its signed surface moment and the base moment. -/
theorem _root_.LipschitzWith.abs_setIntegral_sub_setIntegral_le_integral_norm_fderiv_sq_of_isometryEquiv
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) (e : WithLp 2 (ℝ × E) ≃ᵢ V)
    {D : Set E} (hD : MeasurableSet D) (hvol : volume D ≠ ∞)
    {q M : ℝ} (hq : 0 ≤ q) (huq : ∀ x ∈ D, |u x| ≤ q)
    {ψ : E → ℝ} (hψ : Measurable ψ) (hψM : ∀ x ∈ D, |ψ x| ≤ M) :
    |(∫ z in e '' (normalGraphEmbedding u '' D), (e.symm z).fst * ψ (e.symm z).snd
        ∂μHE[finrank ℝ E]) - ∫ x in D, u x * ψ x| ≤
      (q * M / 2) * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
  have he : MeasurableEmbedding (e : WithLp 2 (ℝ × E) → V) :=
    e.toHomeomorph.measurableEmbedding
  rw [← e.isometry.map_euclideanHausdorffMeasure_restrict, he.integral_map]
  simpa only [e.symm_apply_apply] using
    hu.abs_setIntegral_normalGraphEmbedding_image_sub_setIntegral_le_integral_norm_fderiv_sq hD hvol hq huq hψ hψM

/-- Compare the height moment of a finite carrier with the moment of a Lipschitz height on
its base. On the selected multiplicity-one graph the error is the Jacobian defect. The two
omitted pieces contribute their measures times the height and test bounds. The test function
only needs to be bounded on the base and the projection of the carrier. -/
theorem _root_.LipschitzWith.abs_setIntegral_sub_setIntegral_le_integral_norm_fderiv_sq_add_measureReal_sdiff
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) (e : WithLp 2 (ℝ × E) ≃ᵢ V)
    {D B : Set E} (hD : MeasurableSet D) (hB : MeasurableSet B) (hDB : D ⊆ B)
    (hvol : volume B < ∞) (μ : Measure V) {A C : Set V}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hAC : A ⊆ C) (hμ : μ C < ∞)
    (hgraph : A = e '' (normalGraphEmbedding u '' D))
    (hθ : μ.restrict A = (μHE[finrank ℝ E] : Measure V).restrict A)
    {q M : ℝ} (hq : 0 ≤ q) (huq : ∀ x ∈ B, |u x| ≤ q)
    (hheight : ∀ z ∈ C, |(e.symm z).fst| ≤ q)
    {ψ : E → ℝ} (hψ : Measurable ψ) (hψM : ∀ x ∈ B, |ψ x| ≤ M)
    (hψC : ∀ z ∈ C, |ψ (e.symm z).snd| ≤ M) :
    |(∫ z in C, (e.symm z).fst * ψ (e.symm z).snd ∂μ) - ∫ x in B, u x * ψ x| ≤
      (q * M / 2) * (∫ x in D, ‖fderiv ℝ u x‖ ^ 2) +
        q * M * (μ.real (C \ A) + volume.real (B \ D)) := by
  set g : V → ℝ := fun z ↦ (e.symm z).fst * ψ (e.symm z).snd with hg_def
  set w : E → ℝ := fun x ↦ u x * ψ x with hw_def
  have hg : Measurable g :=
    (WithLp.continuous_fst (p := 2) (α := ℝ) (β := E) |>.comp e.symm.continuous).measurable.mul
      (hψ.comp (WithLp.continuous_snd (p := 2) (α := ℝ) (β := E) |>.comp
        e.symm.continuous).measurable)
  have hw : Measurable w := hu.continuous.measurable.mul hψ
  have h₁ := norm_setIntegral_sub_setIntegral_le_of_norm_le_const hA hC hAC hμ
    hg.aestronglyMeasurable (c := q * M) (fun z hz ↦ by
      simpa only [hg_def] using norm_mul_le_of_abs_le (hheight z hz) (hψC z hz) hq)
  have h₂ : |(∫ z in A, g z ∂μ) - ∫ x in D, w x| ≤
      (q * M / 2) * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
    rw [hθ, hgraph]
    exact hu.abs_setIntegral_sub_setIntegral_le_integral_norm_fderiv_sq_of_isometryEquiv e hD
      ((measure_mono hDB).trans_lt hvol).ne hq (fun _ hx ↦ huq _ (hDB hx)) hψ
      (fun x hx ↦ hψM x (hDB hx))
  have h₃ := norm_setIntegral_sub_setIntegral_le_of_norm_le_const hD hB hDB hvol
    hw.aestronglyMeasurable (c := q * M) (fun x hx ↦ by
      simpa only [hw_def] using norm_mul_le_of_abs_le (huq x hx) (hψM x hx) hq)
  rw [Real.norm_eq_abs] at h₁ h₃
  calc
    _ = |((∫ z in C, g z ∂μ) - ∫ z in A, g z ∂μ) +
        ((∫ z in A, g z ∂μ) - ∫ x in D, w x) -
        ((∫ x in B, w x) - ∫ x in D, w x)| := by ring_nf
    _ ≤ |(∫ z in C, g z ∂μ) - ∫ z in A, g z ∂μ| +
        |(∫ z in A, g z ∂μ) - ∫ x in D, w x| +
        |(∫ x in B, w x) - ∫ x in D, w x| := by
      rw [sub_eq_add_neg, ← abs_neg ((∫ x in B, w x) - ∫ x in D, w x)]
      exact (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := by linarith

end TauCeti
