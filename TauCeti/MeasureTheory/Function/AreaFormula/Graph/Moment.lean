/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Graph.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Basic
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

namespace LipschitzWith

open TauCeti

private theorem integral_normalGraph_signedHeight
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    {D : Set E} (hD : MeasurableSet D) {ψ : E → ℝ} (hψ : Measurable ψ) :
    ∫ z in TauCeti.normalGraphEmbedding u '' D, z.fst * ψ z.snd ∂μHE[finrank ℝ E] =
      ∫ x in D, √(1 + ‖fderiv ℝ u x‖ ^ 2) * (u x * ψ x) := by
  set g : WithLp 2 (ℝ × E) → ℝ := fun z ↦ z.fst * ψ z.snd with hg_def
  have hg : Measurable g :=
    (WithLp.continuous_fst (p := 2) (α := ℝ) (β := E)).measurable.mul
      (hψ.comp (WithLp.continuous_snd (p := 2) (α := ℝ) (β := E)).measurable)
  rw [hu.restrict_euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_map_withDensity hD,
    integral_map hu.normalGraphEmbedding.continuous.measurable.aemeasurable
      hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_sqrt_one_add_norm_fderiv_sq u).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul, hg_def,
    normalGraphEmbedding_fst, normalGraphEmbedding_snd]

/-- On a Lipschitz normal graph over a measurable finite-volume base, replacing its
Hausdorff measure by base volume changes a bounded signed height moment by at most
half the squared derivative energy times the height and test bounds. -/
theorem abs_setIntegral_normalGraphEmbedding_image_sub_setIntegral_le_integral_norm_fderiv_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    {D : Set E} (hD : MeasurableSet D) (hvol : volume D ≠ ∞)
    {q M : ℝ} (huq : ∀ x ∈ D, |u x| ≤ q)
    {ψ : E → ℝ} (hψ : Measurable ψ) (hψM : ∀ x ∈ D, |ψ x| ≤ M) :
    |(∫ z in TauCeti.normalGraphEmbedding u '' D, z.fst * ψ z.snd
        ∂μHE[finrank ℝ E]) - ∫ x in D, u x * ψ x| ≤
      (q * M / 2) * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by
    simpa only [Measure.restrict_apply_univ, lt_top_iff_ne_top] using hvol⟩
  set w : E → ℝ := fun x ↦ u x * ψ x with hw_def
  have hw : Measurable w := hu.continuous.measurable.mul hψ
  have hwB : ∀ᵐ x ∂volume.restrict D, ‖w x‖ ≤ q * M := by
    filter_upwards [ae_restrict_mem hD] with x hx
    simpa only [hw_def] using norm_mul_le_of_le (a₁ := u x) (a₂ := ψ x)
      (by simpa only [Real.norm_eq_abs] using huq x hx)
      (by simpa only [Real.norm_eq_abs] using hψM x hx)
  have hwInt := Integrable.of_bound hw.aestronglyMeasurable (q * M) hwB
  have hjInt := integrable_sqrt_one_add_norm_fderiv_sq_mul hu hw hwB
  have hdInt := hu.integrable_norm_fderiv_sq_of_isFiniteMeasure (𝕜 := ℝ) (μ := volume.restrict D)
  have heq : (∫ z in TauCeti.normalGraphEmbedding u '' D, z.fst * ψ z.snd
      ∂μHE[finrank ℝ E]) =
      ∫ x in D, √(1 + ‖fderiv ℝ u x‖ ^ 2) * w x := integral_normalGraph_signedHeight hu hD hψ
  rw [heq, ← integral_sub hjInt hwInt, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (hdInt.const_mul _) ?_
  filter_upwards [hwB] with x hx
  exact Real.norm_sqrt_one_add_sq_mul_sub_le hx

/-- Transporting a normal graph by an isometric equivalence preserves the comparison
between its signed surface moment and the base moment. -/
theorem abs_setIntegral_sub_setIntegral_le_integral_norm_fderiv_sq_of_isometryEquiv
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) (e : WithLp 2 (ℝ × E) ≃ᵢ V)
    {D : Set E} (hD : MeasurableSet D) (hvol : volume D ≠ ∞)
    {q M : ℝ} (huq : ∀ x ∈ D, |u x| ≤ q)
    {ψ : E → ℝ} (hψ : Measurable ψ) (hψM : ∀ x ∈ D, |ψ x| ≤ M) :
    |(∫ z in e '' (TauCeti.normalGraphEmbedding u '' D), (e.symm z).fst * ψ (e.symm z).snd
        ∂μHE[finrank ℝ E]) - ∫ x in D, u x * ψ x| ≤
      (q * M / 2) * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
  have he : MeasurableEmbedding (e : WithLp 2 (ℝ × E) → V) :=
    e.toHomeomorph.measurableEmbedding
  rw [← e.isometry.map_euclideanHausdorffMeasure_restrict, he.integral_map]
  simpa only [e.symm_apply_apply] using
    hu.abs_setIntegral_normalGraphEmbedding_image_sub_setIntegral_le_integral_norm_fderiv_sq
      hD hvol huq hψ hψM

/-- Compare the height moment of a finite carrier with the moment of a Lipschitz height on
its base. On the selected multiplicity-one graph the error is the Jacobian defect. The two
omitted pieces contribute their measures times the height and test bounds. The test function
only needs to be bounded on the base and the projection of the carrier. -/
theorem abs_setIntegral_sub_setIntegral_le_integral_norm_fderiv_sq_add_measureReal_sdiff
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) (e : WithLp 2 (ℝ × E) ≃ᵢ V)
    {D B : Set E} (hD : MeasurableSet D) (hB : MeasurableSet B) (hDB : D ⊆ B)
    (hvol : volume B < ∞) (μ : Measure V) {A C : Set V}
    (hC : MeasurableSet C) (hAC : A ⊆ C) (hμ : μ C < ∞)
    (hgraph : A = e '' (TauCeti.normalGraphEmbedding u '' D))
    (hθ : μ.restrict A = (μHE[finrank ℝ E] : Measure V).restrict A)
    {q M : ℝ} (huq : ∀ x ∈ B, |u x| ≤ q)
    (hheight : ∀ z ∈ C, |(e.symm z).fst| ≤ q)
    {ψ : E → ℝ} (hψ : Measurable ψ) (hψM : ∀ x ∈ B, |ψ x| ≤ M)
    (hψC : ∀ z ∈ C, |ψ (e.symm z).snd| ≤ M) :
    |(∫ z in C, (e.symm z).fst * ψ (e.symm z).snd ∂μ) - ∫ x in B, u x * ψ x| ≤
      (q * M / 2) * (∫ x in D, ‖fderiv ℝ u x‖ ^ 2) +
        q * M * (μ.real (C \ A) + volume.real (B \ D)) := by
  have hA : MeasurableSet A := by
    rw [hgraph]
    exact e.toHomeomorph.measurableEmbedding.measurableSet_image' <|
      (hu.normalGraphEmbedding.continuous.measurableEmbedding
        (injective_normalGraphEmbedding u)).measurableSet_image' hD
  set g : V → ℝ := fun z ↦ (e.symm z).fst * ψ (e.symm z).snd with hg_def
  set w : E → ℝ := fun x ↦ u x * ψ x with hw_def
  have hg : Measurable g :=
    (WithLp.continuous_fst (p := 2) (α := ℝ) (β := E) |>.comp e.symm.continuous).measurable.mul
      (hψ.comp (WithLp.continuous_snd (p := 2) (α := ℝ) (β := E) |>.comp
        e.symm.continuous).measurable)
  have hw : Measurable w := hu.continuous.measurable.mul hψ
  have h₁ := norm_setIntegral_sub_setIntegral_le_of_norm_le_const hA hAC hμ
    hg.aestronglyMeasurable (c := q * M) ((ae_restrict_iff' hC).mpr (ae_of_all _ fun z hz ↦ by
      simpa only [hg_def] using
        norm_mul_le_of_le (a₁ := (e.symm z).fst) (a₂ := ψ (e.symm z).snd)
          (by simpa only [Real.norm_eq_abs] using hheight z hz)
          (by simpa only [Real.norm_eq_abs] using hψC z hz)))
  have h₂ : |(∫ z in A, g z ∂μ) - ∫ x in D, w x| ≤
      (q * M / 2) * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
    rw [hθ, hgraph]
    exact hu.abs_setIntegral_sub_setIntegral_le_integral_norm_fderiv_sq_of_isometryEquiv e hD
      ((measure_mono hDB).trans_lt hvol).ne (fun _ hx ↦ huq _ (hDB hx)) hψ
      (fun x hx ↦ hψM x (hDB hx))
  have h₃ := norm_setIntegral_sub_setIntegral_le_of_norm_le_const hD hDB hvol
    hw.aestronglyMeasurable (c := q * M) ((ae_restrict_iff' hB).mpr (ae_of_all _ fun x hx ↦ by
      simpa only [hw_def] using norm_mul_le_of_le (a₁ := u x) (a₂ := ψ x)
        (by simpa only [Real.norm_eq_abs] using huq x hx)
        (by simpa only [Real.norm_eq_abs] using hψM x hx)))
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

end LipschitzWith
