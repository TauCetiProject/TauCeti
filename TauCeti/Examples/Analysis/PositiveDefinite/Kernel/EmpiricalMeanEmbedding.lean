/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.EmpiricalMeanEmbedding
public import TauCeti.Analysis.PositiveDefinite.Kernel.Gaussian
public import TauCeti.Analysis.PositiveDefinite.Kernel.Polynomial
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Checks for empirical mean embeddings

* **The Gaussian kernel.** It is continuous with `k(x, x) = 1`, so the tail bound and the
  consistency of the two-sample MMD hold for every probability measure on `ℝᵈ` and every `σ`, with
  bounds that do not depend on `d`
  (`measureReal_sqrt_add_le_mmd_gaussianKernel_le`, `ae_tendsto_mmd_gaussianKernel`).
* **Three atoms.** For the law on `0, 1, 3` with the weights `1/2, 3/10, 1/5`, the Gaussian kernel
  with `σ = 1` and two sample points, the mean square error is
  `(1 - (19/50 + 3/10 e^{-1/2} + 3/25 e^{-2} + 1/5 e^{-9/2})) / 2 ≈ 0.20979`, below the bound `1/2`
  (`integral_mmd_threeAtoms_sq`).
* **The bound `C / n` is attained.** For the kernel `k(x, y) = x y` on `ℝ` and random signs,
  `k(x, x) = 1` almost surely and the mean embedding is `0`, so the mean square error is `1 / n`
  (`integral_mmd_linear_rademacherMeasure_sq`).
* **Empty samples are excluded.** The empirical law of an empty sample is `0`, so the error is
  `‖m P‖`, which is `1` for the constant kernel `1`; the formula, with its division by zero, would
  give `0` (`mmd_empiricalFiniteMeasure_of_isEmpty`).
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.EmpiricalMeanEmbedding

section Gaussian

variable {d : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}

/-- The tail bound for the Gaussian kernel, for every law on `ℝᵈ` and `t ≥ 0`. -/
theorem measureReal_sqrt_add_le_mmd_gaussianKernel_le (σ : ℝ) [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ P).real {x | √(1 / Fintype.card ι) + t ≤
        (posSemidef_gaussianKernel σ).mmd (empiricalFiniteMeasure x : Measure _) P} ≤
      Real.exp (-(Fintype.card ι * t ^ 2) / 2) := by
  simpa using (posSemidef_gaussianKernel σ).measureReal_sqrt_add_le_mmd_empiricalFiniteMeasure_le
    (ι := ι) (P := P) ((posSemidef_gaussianKernel σ).continuous_kolmogorovFeature
      (continuous_gaussianKernel σ)).aestronglyMeasurable
      (.of_forall fun x ↦ (gaussianKernel_self σ x).le) ht

/-- The two-sample MMD is consistent for the Gaussian kernel and all laws on `ℝᵈ`. The terms of each
sequence need only be pairwise independent. -/
theorem ae_tendsto_mmd_gaussianKernel (σ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    [IsFiniteMeasure μ] (hx : ∀ i, HasLaw (x i) P μ) (hxi : Pairwise fun i j ↦ x i ⟂ᵢ[μ] x j)
    (hy : ∀ i, HasLaw (y i) Q μ) (hyi : Pairwise fun i j ↦ y i ⟂ᵢ[μ] y j) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ × ℕ ↦ (posSemidef_gaussianKernel σ).mmd
        (empiricalFiniteMeasure fun i : Fin n.1 ↦ x i ω : Measure _)
        (empiricalFiniteMeasure fun i : Fin n.2 ↦ y i ω :
          Measure (EuclideanSpace ℝ (Fin d)))) atTop
      (𝓝 ((posSemidef_gaussianKernel σ).mmd P Q)) := by
  have : IsFiniteMeasure P := (hx 0).map_eq ▸ inferInstance
  have : IsFiniteMeasure Q := (hy 0).map_eq ▸ inferInstance
  have hint := (posSemidef_gaussianKernel (d := d) σ).integrable_kolmogorovFeature_of_le
    (continuous_gaussianKernel σ) (C := 1) fun x ↦ by simp
  exact (posSemidef_gaussianKernel σ).ae_tendsto_mmd_empiricalFiniteMeasure_empiricalFiniteMeasure
    hx hxi hy hyi (hint P) (hint Q)

end Gaussian

section ThreeAtoms

/-- The point `a` of the line `ℝ¹`. -/
noncomputable def linePoint (a : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 a

/-- The defining formula of `linePoint`. -/
theorem linePoint_def (a : ℝ) : linePoint a = EuclideanSpace.single 0 a := (rfl)

/-- The law on the points `0, 1, 3` with the weights `1/2, 3/10, 1/5`. -/
noncomputable def threeAtoms : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (1 / 2 : ℝ≥0) • Measure.dirac (linePoint 0) + (3 / 10 : ℝ≥0) • Measure.dirac (linePoint 1) +
    (1 / 5 : ℝ≥0) • Measure.dirac (linePoint 3)

/-- The defining formula of `threeAtoms`. -/
theorem threeAtoms_def : threeAtoms =
    (1 / 2 : ℝ≥0) • Measure.dirac (linePoint 0) + (3 / 10 : ℝ≥0) • Measure.dirac (linePoint 1) +
      (1 / 5 : ℝ≥0) • Measure.dirac (linePoint 3) := (rfl)

instance : IsProbabilityMeasure threeAtoms where
  measure_univ := by
    simp only [threeAtoms, add_apply, smul_apply, measure_univ, ENNReal.smul_def,
      smul_eq_mul, mul_one, ← ENNReal.coe_add]
    norm_cast
    ext
    norm_num

private theorem integral_threeAtoms (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x, f x ∂threeAtoms =
      1 / 2 * f (linePoint 0) + 3 / 10 * f (linePoint 1) + 1 / 5 * f (linePoint 3) := by
  have h (c : ℝ≥0) (a : ℝ) : Integrable f (c • Measure.dirac (linePoint a)) :=
    (integrable_dirac (by simp)).smul_measure_nnreal
  rw [threeAtoms, integral_add_measure ((h _ _).add_measure (h _ _)) (h _ _),
    integral_add_measure (h _ _) (h _ _)]
  simp [integral_smul_nnreal_measure, NNReal.smul_def]

private theorem gaussianKernel_one_linePoint (a b : ℝ) :
    gaussianKernel 1 (linePoint a) (linePoint b) = Real.exp (-(a - b) ^ 2 / 2) := by
  simp [gaussianKernel_def, linePoint, EuclideanSpace.norm_sq_eq]

/-- The mean square error for the law on three atoms, the Gaussian kernel with `σ = 1` and samples
of two points; its value is about `0.20979`. -/
theorem integral_mmd_threeAtoms_sq :
    ∫ x : Fin 2 → EuclideanSpace ℝ (Fin 1), (posSemidef_gaussianKernel 1).mmd
        (empiricalFiniteMeasure x : Measure _) threeAtoms ^ 2 ∂Measure.pi (fun _ ↦ threeAtoms) =
      (1 - (19 / 50 + 3 / 10 * Real.exp (-1 / 2) + 3 / 25 * Real.exp (-2) +
        1 / 5 * Real.exp (-9 / 2))) / 2 := by
  have hΦ := (posSemidef_gaussianKernel (d := 1) 1).memLp_kolmogorovFeature_of_ae_le
    (μ := threeAtoms) ((posSemidef_gaussianKernel 1).continuous_kolmogorovFeature
      (continuous_gaussianKernel 1)).aestronglyMeasurable (C := 1) (.of_forall fun x ↦ by simp) 2
  rw [(posSemidef_gaussianKernel 1).integral_mmd_empiricalFiniteMeasure_sq hΦ,
    ← real_inner_self_eq_norm_sq, (posSemidef_gaussianKernel 1).inner_kernelMeanEmbedding
      (hΦ.integrable one_le_two) (hΦ.integrable one_le_two)]
  simp only [integral_threeAtoms, gaussianKernel_one_linePoint]
  norm_num
  ring

end ThreeAtoms

/-- The bound `C / n` is attained: for the kernel `k(x, y) = x y` on `ℝ` and `n ≥ 1` independent
random signs the mean square error is `1 / n`. -/
theorem integral_mmd_linear_rademacherMeasure_sq {ι : Type*} [Fintype ι] [Nonempty ι] :
    ∫ x : ι → ℝ, (posSemidef_polynomialKernel (E := ℝ) le_rfl 1).mmd
        (empiricalFiniteMeasure x : Measure ℝ) rademacherMeasure ^ 2
          ∂Measure.pi (fun _ ↦ rademacherMeasure) = 1 / Fintype.card ι := by
  have hk := posSemidef_polynomialKernel (E := ℝ) le_rfl 1
  have hm := (hk.continuous_kolmogorovFeature
    (continuous_polynomialKernel 0 1)).aestronglyMeasurable (μ := rademacherMeasure)
  have hΦ : MemLp hk.kolmogorovFeature 2 rademacherMeasure :=
    (memLp_two_iff_integrable_sq_norm hm).2 (integrable_rademacherMeasure _)
  rw [hk.integral_mmd_empiricalFiniteMeasure_sq hΦ, ← real_inner_self_eq_norm_sq,
    hk.inner_kernelMeanEmbedding (hΦ.integrable one_le_two) (hΦ.integrable one_le_two)]
  norm_num [integral_rademacherMeasure, polynomialKernel_def]

/-- For an empty sample the error is the norm of the mean embedding. For the constant kernel `1`,
which is the Gaussian kernel with `σ = 0`, that is `1`. -/
theorem mmd_empiricalFiniteMeasure_of_isEmpty {d : ℕ} {ι : Type*} [Fintype ι] [IsEmpty ι]
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    (posSemidef_gaussianKernel 0).mmd (empiricalFiniteMeasure x : Measure _) P = 1 := by
  have hint := (posSemidef_gaussianKernel (d := d) 0).integrable_kolmogorovFeature_of_le
    (continuous_gaussianKernel 0) (C := 1) (fun x ↦ by simp) P
  rw [empiricalFiniteMeasure_of_isEmpty, FiniteMeasure.toMeasure_zero,
    Matrix.PosSemidef.mmd_zero_left, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    ← real_inner_self_eq_norm_sq, (posSemidef_gaussianKernel 0).inner_kernelMeanEmbedding hint hint]
  simp [gaussianKernel_zero]

end TauCeti.Examples.EmpiricalMeanEmbedding
