/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.Analysis.PositiveDefinite.Kernel.MMD.Bounds
public import TauCeti.Analysis.PositiveDefinite.Kernel.MMD.WeakConvergence
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Checks for the comparison of the maximum mean discrepancy with other distances

* **Point masses.** For the Gaussian kernel, `MMD(δ x, δ y) ≤ |σ|⁻¹ ‖x - y‖`
  (`ofReal_mmd_gaussianKernel_dirac_le`), so the MMD tends to `0` along point masses at distinct
  points that converge (`tendsto_mmd_gaussianKernel_dirac`), whose total variation distance is `2`.
* **Mass far away.** For `μ = (1 - 1/n) δ 0 + (1/n) δ x` with `‖x‖ = n`, the total variation bound
  gives `MMD(μ, δ 0) ≤ 2 / n` for the Gaussian kernel (`mmd_gaussianKernel_mixture_le`), while
  `W₁(μ, δ 0) = 1` (`wassersteinEDist_mixture`).
* **Equal masses are needed** in the bound by the Wasserstein distance: the feature map of the
  constant kernel `1` is `0`-Lipschitz, and `MMD(δ x, 0) = 1` (`mmd_one_dirac_zero`).
* **Injectivity is needed** for the converse: the constant kernel does not separate probability
  measures (`mmd_one_eq_zero`).
* **Tightness is needed** for the converse: on `ℕ`, the kernel `1 + 𝟙[m = n] / n²` is bounded and
  has an injective mean embedding, and `MMD(δ n, δ 0) = 1 / n → 0`, while the point masses `δ n` do
  not converge weakly (`tendsto_mmd_escapingKernel`, `not_tendsto_diracProba_natCast`).
-/

public section

open Filter MeasureTheory Topology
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

/-- The mixture `(1 - t) δ 0 + t δ x`, for `t ≤ 1`. -/
noncomputable def mixture (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (1 - t) • Measure.dirac 0 + t • Measure.dirac x

/-- The definition of `mixture`. -/
theorem mixture_def (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    mixture t x = (1 - t) • Measure.dirac 0 + t • Measure.dirac x :=
  (rfl)

/-- The mixture is a probability measure. -/
theorem isProbabilityMeasure_mixture {t : ℝ≥0} (ht : t ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (mixture t x) := by
  constructor
  simp only [mixture_def, add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one]
  exact_mod_cast tsub_add_cancel_of_le ht

/-- The total variation bound: `MMD((1 - t) δ 0 + t δ x, δ 0) ≤ 2 t` for the Gaussian kernel,
however far away `x` is. With `t = 1 / n` and `‖x‖ = n` the MMD tends to `0`. -/
theorem mmd_gaussianKernel_mixture_le (σ : ℝ) {t : ℝ≥0} (ht : t ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    (posSemidef_gaussianKernel σ).mmd (mixture t x) (Measure.dirac 0) ≤ 2 * t := by
  have := isProbabilityMeasure_mixture ht x
  have hL := (lipschitzWith_kolmogorovFeature_gaussianKernel (d := d) σ).continuous
  have h := (posSemidef_gaussianKernel σ).mmd_le_sqrt_mul_tvDist (μ := mixture t x)
    (ν := .dirac 0) hL.aestronglyMeasurable hL.aestronglyMeasurable (C := 1) (by simp) (by simp)
  refine h.trans ?_
  have h0 : 1 - (t : ℝ) ≤ (mixture t x).real {0} := by
    have hle : ((1 - t : ℝ≥0) : ENNReal) ≤ mixture t x {0} := by
      rw [mixture_def, add_apply, Measure.coe_nnreal_smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_singleton 0), mul_one]
      exact le_self_add
    have := ENNReal.toReal_mono (measure_ne_top _ _) hle
    rwa [ENNReal.coe_toReal, NNReal.coe_sub ht, NNReal.coe_one] at this
  rw [Real.sqrt_one, one_mul, tvDist_comm, tvDist_dirac_left]
  linarith

/-- The `1`-Wasserstein distance of `(1 - t) δ 0 + t δ x` and `δ 0` is `t ‖x‖`, for `t ≤ 1`.
With `t = 1 / n` and `‖x‖ = n` it is `1`, so no bound of `W₁` by the MMD holds. -/
theorem wassersteinEDist_mixture {t : ℝ≥0} (ht : t ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    wassersteinEDist 1 (mixture t x) (Measure.dirac 0) = t * ‖x‖ₑ := by
  have := isProbabilityMeasure_mixture ht x
  rw [wassersteinEDist_dirac_right (by fun_prop), eLpNorm_one_eq_lintegral_eNorm (by fun_prop)]
  rw [mixture_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  simp [edist_zero_right, ENNReal.smul_def]

end Gaussian

/-! ### The constant kernel -/

section Constant

variable {X : Type*} [MeasurableSpace X]

/-- The MMD of the constant kernel `1` is the difference of the masses. -/
theorem mmd_one (hk : Matrix.PosSemidef fun _ _ : X ↦ (1 : ℝ)) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : hk.mmd μ ν = |μ.real Set.univ - ν.real Set.univ| := by
  -- The feature map is constant: `‖Φ x - Φ y‖² = 1 - 2 + 1`.
  have hc (x y : X) : hk.kolmogorovFeature x = hk.kolmogorovFeature y := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, hk.norm_kolmogorovFeature_sub_sq]
    norm_num
  rcases isEmpty_or_nonempty X with hX | ⟨⟨a⟩⟩
  · simp [Measure.eq_zero_of_isEmpty]
  have hm (ρ : Measure X) [IsFiniteMeasure ρ] :
      hk.kernelMeanEmbedding ρ = ρ.real Set.univ • hk.kolmogorovFeature a := by
    simp only [Matrix.PosSemidef.kernelMeanEmbedding_def, hc _ a, integral_const]
  rw [Matrix.PosSemidef.mmd_def, hm, hm, ← sub_smul, norm_smul, hk.norm_kolmogorovFeature]
  simp

/-- The constant kernel does not separate probability measures. -/
theorem mmd_one_eq_zero (hk : Matrix.PosSemidef fun _ _ : X ↦ (1 : ℝ)) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : hk.mmd μ ν = 0 := by
  simp [mmd_one hk]

/-- Measures of different masses have a positive MMD for the constant kernel, although its feature
map is `0`-Lipschitz. -/
theorem mmd_one_dirac_zero (hk : Matrix.PosSemidef fun _ _ : X ↦ (1 : ℝ)) (x : X) :
    hk.mmd (Measure.dirac x) 0 = 1 := by
  simp [mmd_one hk]

end Constant

/-! ### Mass that escapes -/

/-- The kernel `1 + 𝟙[m = n] / n²` on `ℕ`, with the value `1` at `m = n = 0`. -/
noncomputable def escapingKernel (m n : ℕ) : ℝ := 1 + if m = n then ((m : ℝ)⁻¹) ^ 2 else 0

/-- The kernel `escapingKernel`, unfolded. -/
theorem escapingKernel_def (m n : ℕ) :
    escapingKernel m n = 1 + if m = n then ((m : ℝ)⁻¹) ^ 2 else 0 :=
  (rfl)

/-- The kernel `escapingKernel` is positive semidefinite. -/
theorem posSemidef_escapingKernel : Matrix.PosSemidef escapingKernel :=
  (posSemidef_const_one (α := ℕ) (R := ℝ)).add
    (Matrix.PosSemidef.diagonal (d := fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) fun _ ↦ sq_nonneg _)

/-- The diagonal of `escapingKernel` is bounded. -/
theorem escapingKernel_self_le (n : ℕ) : escapingKernel n n ≤ 2 := by
  have h : ((n : ℝ)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (Nat.cast_inv_le_one n)
  rw [escapingKernel_def, ite_eq_left rfl]
  linarith

/-- The mean embedding of `escapingKernel` is injective on probability measures. -/
theorem kernelMeanEmbedding_escapingKernel_inj {μ ν : Measure ℕ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : posSemidef_escapingKernel.kernelMeanEmbedding μ =
      posSemidef_escapingKernel.kernelMeanEmbedding ν) : μ = ν := by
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
  -- The mass of `0` is what is left to the total mass `1`.
  have hr : μ.restrict {0}ᶜ = ν.restrict {0}ᶜ := by
    refine Measure.ext_iff_singleton.mpr fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp [Measure.restrict_apply]
    · have hs : ({m} : Set ℕ) ⊆ {0}ᶜ := by simpa [eq_comm] using hm
      rw [Measure.restrict_eq_self _ hs, Measure.restrict_eq_self _ hs]
      exact (measureReal_eq_measureReal_iff).mp (hpos m hm)
  have hz : μ.real {0} = ν.real {0} := by
    have h₀ := congrArg (fun ρ : Measure ℕ ↦ ρ.real Set.univ) hr
    simp only [measureReal_restrict_apply_univ,
      probReal_compl_eq_one_sub (measurableSet_singleton (0 : ℕ))] at h₀
    linarith
  refine Measure.ext_iff_singleton.mpr fun m ↦ (measureReal_eq_measureReal_iff).mp ?_
  rcases eq_or_ne m 0 with rfl | hm
  exacts [hz, hpos m hm]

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
theorem not_tendsto_diracProba_natCast :
    ¬Tendsto (fun n : ℕ ↦ diracProba n) atTop (𝓝 (diracProba 0)) := by
  rw [tendsto_diracProba_iff_tendsto]
  intro h
  obtain ⟨n, hn, h0⟩ := ((h.eventually (isOpen_discrete {0} |>.mem_nhds rfl)).and
    (eventually_gt_atTop 0)).exists
  exact h0.ne' hn

end TauCeti.Examples.MMDComparison
