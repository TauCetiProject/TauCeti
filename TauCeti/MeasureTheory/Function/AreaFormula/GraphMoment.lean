/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Geometry.Euclidean.Volume.Measure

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

private theorem sqrt_one_add_sq_sub_one_bounds (t : ℝ) :
    0 ≤ √(1 + t ^ 2) - 1 ∧ √(1 + t ^ 2) - 1 ≤ t ^ 2 / 2 := by
  have ht : 0 ≤ 1 + t ^ 2 := by positivity
  have h₁ : 1 ≤ √(1 + t ^ 2) := (Real.le_sqrt (by norm_num) ht).mpr (by nlinarith)
  refine ⟨sub_nonneg.mpr h₁, ?_⟩
  nlinarith [sq_nonneg (√(1 + t ^ 2) - 1), Real.sq_sqrt ht]

private theorem integral_normalGraph_signedHeight
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    {D : Set E} (hD : MeasurableSet D) {ψ : E → ℝ} (hψ : Measurable ψ) :
    ∫ z in normalGraphEmbedding u '' D, z.fst * ψ z.snd ∂μHE[finrank ℝ E] =
      ∫ x in D, √(1 + ‖fderiv ℝ u x‖ ^ 2) * (u x * ψ x) := by
  let j (x : E) := √(1 + ‖fderiv ℝ u x‖ ^ 2)
  let g (z : WithLp 2 (ℝ × E)) := z.fst * ψ z.snd
  have hg : Measurable g :=
    (WithLp.continuous_fst (p := 2) (α := ℝ) (β := E)).measurable.mul
      (hψ.comp (WithLp.continuous_snd (p := 2) (α := ℝ) (β := E)).measurable)
  have hj : Measurable j :=
    (measurable_const.add ((measurable_fderiv ℝ u).norm.pow_const 2)).sqrt
  have hj' : Measurable fun x ↦ (j x).toNNReal := hj.real_toNNReal
  change (∫ z in normalGraphEmbedding u '' D, g z ∂μHE[finrank ℝ E]) = _
  rw [hu.restrict_euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_map_withDensity hD,
    show (fun x ↦ ENNReal.ofReal (√(1 + ‖fderiv ℝ u x‖ ^ 2))) =
      (fun x ↦ ((j x).toNNReal : ℝ≥0∞)) from rfl,
    integral_map hu.normalGraphEmbedding.continuous.measurable.aemeasurable
      hg.aestronglyMeasurable, integral_withDensity_eq_integral_smul hj']
  apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  simp only [g, normalGraphEmbedding_fst, normalGraphEmbedding_snd]

/-- On a Lipschitz normal graph over a measurable finite-volume base, replacing its
Hausdorff measure by base volume changes a bounded signed height moment by at most
half the squared derivative energy times the height and test bounds. -/
theorem abs_sub_normalGraph_heightMoment_le_sq_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    {D : Set E} (hD : MeasurableSet D) (hvol : volume D ≠ ∞)
    {q M : ℝ} (hq : 0 ≤ q) (huq : ∀ x ∈ D, |u x| ≤ q)
    {ψ : E → ℝ} (hψ : Measurable ψ) (hψM : ∀ x ∈ D, |ψ x| ≤ M) :
    |(∫ z in normalGraphEmbedding u '' D, z.fst * ψ z.snd
        ∂μHE[finrank ℝ E]) - ∫ x in D, u x * ψ x| ≤
      (q * M / 2) * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
  let μ : Measure E := volume.restrict D
  have : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ, lt_top_iff_ne_top] using hvol⟩
  let j (x : E) := √(1 + ‖fderiv ℝ u x‖ ^ 2)
  let w (x : E) := u x * ψ x
  have hj : Measurable j :=
    (measurable_const.add ((measurable_fderiv ℝ u).norm.pow_const 2)).sqrt
  have hJ (x : E) : 0 ≤ j x := Real.sqrt_nonneg _
  have hw : Measurable w := hu.continuous.measurable.mul hψ
  have heq : (∫ z in normalGraphEmbedding u '' D, z.fst * ψ z.snd ∂μHE[finrank ℝ E]) =
      ∫ x, j x * w x ∂μ := integral_normalGraph_signedHeight hu hD hψ
  have hwB : ∀ᵐ x ∂μ, ‖w x‖ ≤ q * M := by
    filter_upwards [ae_restrict_mem hD] with x hx
    simpa only [w, Real.norm_eq_abs, abs_mul] using
      mul_le_mul (huq x hx) (hψM x hx) (abs_nonneg _) hq
  have hdBound (x : E) : ‖fderiv ℝ u x‖ ^ 2 ≤ (K : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hu) 2
  have hwInt := Integrable.of_bound hw.aestronglyMeasurable (q * M) hwB
  have hjInt : Integrable (fun x ↦ j x * w x) μ := by
    refine Integrable.of_bound (hj.mul hw).aestronglyMeasurable
      ((1 + (K : ℝ) ^ 2 / 2) * (q * M)) ?_
    filter_upwards [hwB] with x hx
    have hJb : j x ≤ 1 + (K : ℝ) ^ 2 / 2 := by
      have hh := (sqrt_one_add_sq_sub_one_bounds (‖fderiv ℝ u x‖)).2
      change j x - 1 ≤ ‖fderiv ℝ u x‖ ^ 2 / 2 at hh
      linarith [hdBound x]
    rw [norm_mul, Real.norm_of_nonneg (hJ x)]
    exact mul_le_mul hJb hx (norm_nonneg _) (by positivity)
  have hdInt : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) μ := by
    refine Integrable.of_bound
      ((measurable_fderiv ℝ u).norm.pow_const 2).aestronglyMeasurable ((K : ℝ) ^ 2) ?_
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hdBound x
  change |(∫ z in normalGraphEmbedding u '' D, z.fst * ψ z.snd ∂μHE[finrank ℝ E]) -
      ∫ x, w x ∂μ| ≤ (q * M / 2) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ
  rw [heq, ← integral_sub hjInt hwInt, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (hdInt.const_mul _) ?_
  filter_upwards [hwB] with x hx
  have h := sqrt_one_add_sq_sub_one_bounds (‖fderiv ℝ u x‖)
  change 0 ≤ j x - 1 ∧ j x - 1 ≤ ‖fderiv ℝ u x‖ ^ 2 / 2 at h
  change ‖j x * w x - w x‖ ≤ _
  rw [← sub_one_mul, norm_mul, Real.norm_of_nonneg h.1]
  calc
    _ ≤ (‖fderiv ℝ u x‖ ^ 2 / 2) * (q * M) :=
      mul_le_mul h.2 hx (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Transporting a normal graph by a linear isometric equivalence preserves the comparison
between its signed surface moment and the base moment. -/
theorem abs_sub_isometric_normalGraph_heightMoment_le_sq_fderiv
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (e : WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] V)
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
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
    abs_sub_normalGraph_heightMoment_le_sq_fderiv hu hD hvol hq huq hψ hψM

private theorem abs_sub_setIntegral_le_of_bounded {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {A C : Set X} (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hAC : A ⊆ C) (hν : μ C < ∞) {f : X → ℝ} (hf : Measurable f) {c : ℝ}
    (hfc : ∀ x ∈ C, ‖f x‖ ≤ c) :
    |(∫ x in C, f x ∂μ) - ∫ x in A, f x ∂μ| ≤ c * μ.real (C \ A) := by
  have hi : IntegrableOn f C μ := IntegrableOn.of_bound hν hf.aestronglyMeasurable c
    (ae_restrict_iff' hC |>.mpr (ae_of_all _ hfc))
  rw [← setIntegral_sdiff hA hi hAC, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const ((measure_mono sdiff_subset).trans_lt hν)
    (fun x hx ↦ hfc x hx.1)

/-- Compare the height moment of a finite carrier with the moment of a Lipschitz height on
its base. On the selected multiplicity-one graph the error is the Jacobian defect. The two
omitted pieces contribute their measures times the height and test bounds. -/
theorem abs_sub_carrier_heightMoment_le_sq_fderiv_add_omission
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (e : WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] V)
    {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    {D B : Set E} (hD : MeasurableSet D) (hB : MeasurableSet B) (hDB : D ⊆ B)
    (hvol : volume B < ∞) (μ : Measure V) {A C : Set V}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hAC : A ⊆ C) (hμ : μ C < ∞)
    (hgraph : A = e '' (normalGraphEmbedding u '' D))
    (hθ : μ.restrict A = (μHE[finrank ℝ E] : Measure V).restrict A)
    {q M : ℝ} (hq : 0 ≤ q) (huq : ∀ x ∈ B, |u x| ≤ q)
    (hheight : ∀ z ∈ C, |(e.symm z).fst| ≤ q)
    {ψ : E → ℝ} (hψ : Measurable ψ) (hψM : ∀ x, |ψ x| ≤ M) :
    |(∫ z in C, (e.symm z).fst * ψ (e.symm z).snd ∂μ) - ∫ x in B, u x * ψ x| ≤
      (q * M / 2) * (∫ x in D, ‖fderiv ℝ u x‖ ^ 2) +
        q * M * (μ.real (C \ A) + volume.real (B \ D)) := by
  let g (z : V) := (e.symm z).fst * ψ (e.symm z).snd
  let w (x : E) := u x * ψ x
  have hg : Measurable g :=
    (WithLp.continuous_fst (p := 2) (α := ℝ) (β := E) |>.comp e.symm.continuous).measurable.mul
      (hψ.comp (WithLp.continuous_snd (p := 2) (α := ℝ) (β := E) |>.comp
        e.symm.continuous).measurable)
  have hw : Measurable w := hu.continuous.measurable.mul hψ
  have h₁ := abs_sub_setIntegral_le_of_bounded μ hA hC hAC hμ hg (c := q * M) (by
    intro z hz
    simpa only [g, Real.norm_eq_abs, abs_mul] using
      mul_le_mul (hheight z hz) (hψM _) (abs_nonneg _) hq)
  have h₂ : |(∫ z in A, g z ∂μ) - ∫ x in D, w x| ≤
      (q * M / 2) * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
    rw [hθ, hgraph]
    exact abs_sub_isometric_normalGraph_heightMoment_le_sq_fderiv e hu hD
      ((measure_mono hDB).trans_lt hvol).ne hq (fun _ hx ↦ huq _ (hDB hx)) hψ
      (fun x _ ↦ hψM x)
  have h₃ := abs_sub_setIntegral_le_of_bounded volume hD hB hDB hvol hw (c := q * M) (by
    intro x hx
    simpa only [w, Real.norm_eq_abs, abs_mul] using
      mul_le_mul (huq x hx) (hψM x) (abs_nonneg _) hq)
  change |(∫ z in C, g z ∂μ) - ∫ x in B, w x| ≤ _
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
