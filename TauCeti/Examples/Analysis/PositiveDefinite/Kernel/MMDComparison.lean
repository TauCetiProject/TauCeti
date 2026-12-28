/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Analysis.PositiveDefinite.Kernel.MMD.Bounds
public import TauCeti.Analysis.PositiveDefinite.Kernel.MMD.WeakConvergence
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Bernoulli
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Checks for the comparison of the maximum mean discrepancy with other distances

* **Point masses.** For the Gaussian kernel, `MMD(δ x, δ y) ≤ |σ|⁻¹ ‖x - y‖`
  (`ofReal_mmd_gaussianKernel_dirac_le`), so the MMD tends to `0` along point masses at distinct
  points that converge (`tendsto_mmd_gaussianKernel_dirac`), whose total variation distance is `2`.
* **Mass far away.** For the two-point law `μ = (1 - 1/n) δ 0 + (1/n) δ x` with `‖x‖ = n`, the total
  variation bound gives `MMD(μ, δ 0) ≤ 2 / n` for the Gaussian kernel
  (`mmd_gaussianKernel_bernoulliMeasure_le`), while `W₁(μ, δ 0) = 1`
  (`wassersteinEDist_bernoulliMeasure_eq_one`).
* **Equal masses are needed** in the bound by the Wasserstein distance: the feature map of the
  constant kernel `1` is `0`-Lipschitz, and `MMD(δ x, 0) = 1` (`mmd_one_dirac_zero`).
* **Injectivity is needed** for the converse: the constant kernel does not separate probability
  measures (`Matrix.PosSemidef.mmd_one_eq_zero`).
* **Tightness is needed** for the converse: on `ℕ`, the kernel `1 + 𝟙[m = n] / n²` is bounded and
  has an injective mean embedding, and `MMD(δ n, δ 0) = 1 / n → 0`, while the point masses `δ n` do
  not converge weakly (`tendsto_mmd_escapingKernel`, `not_tendsto_diracProba_nat_atTop_zero`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace NNReal

namespace TauCeti.Examples.MMDComparison

/-! ### Point masses -/

section Gaussian

variable {d : ℕ}

/-- The Gaussian MMD of two point masses is at most `|σ|⁻¹` times their distance. -/
theorem ofReal_mmd_gaussianKernel_dirac_le (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal ((posSemidef_gaussianKernel σ).mmd (Measure.dirac x) (Measure.dirac y)) ≤
      (‖σ‖₊⁻¹ : ℝ≥0) * edist x y := by
  simpa using ofReal_mmd_gaussianKernel_le σ (μ := .dirac x) (ν := .dirac y) (by simp)

/-- The Gaussian MMD tends to `0` along point masses that converge. -/
theorem tendsto_mmd_gaussianKernel_dirac (σ : ℝ) {ι : Type*} {l : Filter ι}
    {x : ι → EuclideanSpace ℝ (Fin d)} {a : EuclideanSpace ℝ (Fin d)} (h : Tendsto x l (𝓝 a)) :
    Tendsto (fun i ↦ (posSemidef_gaussianKernel σ).mmd (Measure.dirac (x i)) (Measure.dirac a)) l
      (𝓝 0) :=
  (posSemidef_gaussianKernel σ).tendsto_mmd_of_tendsto (continuous_gaussianKernel σ) (C := 1)
    (by simp) ((continuous_diracProba.tendsto a).comp h)

/-- The total variation bound: `MMD((1 - p) δ 0 + p δ x, δ 0) ≤ 2 p` for the Gaussian kernel,
however far away `x` is. With `p = 1 / n` and `‖x‖ = n` the MMD tends to `0`. -/
theorem mmd_gaussianKernel_bernoulliMeasure_le (σ : ℝ) (p : unitInterval)
    (x : EuclideanSpace ℝ (Fin d)) :
    (posSemidef_gaussianKernel σ).mmd (bernoulliMeasure x 0 p) (Measure.dirac 0) ≤ 2 * p := by
  have hL := (lipschitzWith_kolmogorovFeature_gaussianKernel (d := d) σ).continuous
  have h := (posSemidef_gaussianKernel σ).mmd_le_sqrt_mul_tvDist (μ := bernoulliMeasure x 0 p)
    (ν := .dirac 0) hL.aestronglyMeasurable hL.aestronglyMeasurable (C := 1) (by simp) (by simp)
  refine h.trans ?_
  have h0 : 1 - (p : ℝ) ≤ (bernoulliMeasure x 0 p).real {0} := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [bernoulliMeasure_self_eq_dirac]
      simpa using p.property.1
    · exact (bernoulliMeasure_real_apply_singleton_right p hx).ge
  rw [Real.sqrt_one, one_mul, tvDist_comm, tvDist_dirac_left]
  linarith

/-- With `p = 1 / n` and `‖x‖ = n` the `1`-Wasserstein distance of `(1 - p) δ 0 + p δ x` and `δ 0`
is `1`, so no bound of `W₁` by the MMD holds. -/
theorem wassersteinEDist_bernoulliMeasure_eq_one (p : unitInterval) (x : EuclideanSpace ℝ (Fin d))
    (h : p * ‖x‖ = 1) : wassersteinEDist 1 (bernoulliMeasure x 0 p) (Measure.dirac 0) = 1 := by
  rw [wassersteinEDist_one_bernoulliMeasure_dirac_right measurable_edist, edist_zero_right,
    ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    unitInterval.coe_toNNReal, h, ENNReal.ofReal_one]

end Gaussian

/-! ### The constant kernel -/

section Constant

variable {X : Type*} [MeasurableSpace X]

/-- A point mass and the measure `0` have the MMD `1` for the constant kernel `1`, although its
feature map is `0`-Lipschitz. -/
theorem mmd_one_dirac_zero (x : X) :
    (posSemidef_const_one (α := X) (R := ℝ)).mmd (Measure.dirac x) 0 = 1 := by
  simp [Matrix.PosSemidef.mmd_one]

end Constant

/-! ### Mass that escapes -/

/-- The kernel `1 + 𝟙[m = n] / n²` on `ℕ`, with the value `1` at `m = n = 0`. -/
noncomputable def escapingKernel (m n : ℕ) : ℝ := 1 + if m = n then ((m : ℝ)⁻¹) ^ 2 else 0

/-- The kernel `escapingKernel`, unfolded. -/
theorem escapingKernel_def (m n : ℕ) :
    escapingKernel m n = 1 + if m = n then ((m : ℝ)⁻¹) ^ 2 else 0 :=
  (rfl)

/-- The kernel `escapingKernel` is positive semidefinite. -/
theorem posSemidef_escapingKernel : Matrix.PosSemidef escapingKernel := by
  let A : Matrix ℕ ℕ ℝ := fun _ _ ↦ 1
  have hA : A.PosSemidef := posSemidef_const_one
  have hA_apply (m n : ℕ) : A m n = 1 := by simp only [A]
  have h : escapingKernel = A + Matrix.diagonal fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2 := by
    ext m n
    rw [escapingKernel_def, Matrix.add_apply, Matrix.diagonal_apply, hA_apply m n]
  rw [h]
  exact hA.add (.diagonal fun _ ↦ sq_nonneg _)

/-- The diagonal of `escapingKernel` is bounded. -/
theorem escapingKernel_self_le (n : ℕ) : escapingKernel n n ≤ 2 := by
  have h : ((n : ℝ)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (Nat.cast_inv_le_one n)
  rw [escapingKernel_def, ite_eq_left rfl]
  linarith

/-- The mean embedding of `escapingKernel` is injective on probability measures. -/
theorem kernelMeanEmbedding_escapingKernel_inj {μ ν : Measure ℕ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    posSemidef_escapingKernel.kernelMeanEmbedding μ =
      posSemidef_escapingKernel.kernelMeanEmbedding ν ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hi (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (m : ℕ) :
      ∫ n, escapingKernel m n ∂ρ = 1 + ρ.real {m} * ((m : ℝ)⁻¹) ^ 2 := by
    have he : escapingKernel m =
        fun n ↦ 1 + ({m} : Set ℕ).indicator (fun _ ↦ ((m : ℝ)⁻¹) ^ 2) n := by
      ext n
      simp [escapingKernel_def, Set.indicator_apply, eq_comm]
    rw [he, integral_add (integrable_const _)
      ((integrable_const _).indicator (measurableSet_singleton m)),
      integral_indicator_const _ (measurableSet_singleton m)]
    simp
  have hint (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :=
    posSemidef_escapingKernel.integrable_kolmogorovFeature_of_le (by fun_prop) (C := 2)
      escapingKernel_self_le ρ
  -- The sections give the masses of all points but `0`.
  have hpos (m : ℕ) (hm : m ≠ 0) : μ.real {m} = ν.real {m} := by
    have h₁ := posSemidef_escapingKernel.inner_kolmogorovFeature_kernelMeanEmbedding (hint μ) m
    rw [h, posSemidef_escapingKernel.inner_kolmogorovFeature_kernelMeanEmbedding (hint ν) m,
      hi, hi] at h₁
    have hm' : ((m : ℝ)⁻¹) ^ 2 ≠ 0 := by positivity
    exact (mul_right_cancel₀ hm' (add_left_cancel h₁)).symm
  exact Measure.ext_of_singleton_of_ne 0 fun m hm ↦ (measureReal_eq_measureReal_iff).mp (hpos m hm)

/-- `MMD(δ n, δ 0) → 0` for the kernel `escapingKernel`. -/
theorem tendsto_mmd_escapingKernel :
    Tendsto (fun n : ℕ ↦ posSemidef_escapingKernel.mmd (Measure.dirac n) (Measure.dirac 0)) atTop
      (𝓝 0) := by
  refine tendsto_inv_atTop_nhds_zero_nat.congr fun n ↦ ?_
  rw [Matrix.PosSemidef.mmd_dirac_dirac, ← abs_norm,
    ← abs_of_nonneg (a := (n : ℝ)⁻¹) (by positivity),
    ← sq_eq_sq_iff_abs_eq_abs, Matrix.PosSemidef.norm_kolmogorovFeature_sub_sq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [escapingKernel_def]
    norm_num
  · simp [escapingKernel_def, hn]
    ring

/-- The point masses at `n` do not converge weakly to the point mass at `0`. -/
theorem not_tendsto_diracProba_nat_atTop_zero :
    ¬Tendsto (fun n : ℕ ↦ diracProba n) atTop (𝓝 (diracProba 0)) :=
  not_tendsto_diracProba_of_not_tendsto atTop (not_tendsto_nhds_of_tendsto_atTop tendsto_id 0)

end TauCeti.Examples.MMDComparison
