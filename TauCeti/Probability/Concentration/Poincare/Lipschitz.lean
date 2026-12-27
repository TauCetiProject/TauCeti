/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
public import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.Moments.Variance

/-!
# The Poincaré variance bound for Lipschitz functions

On a finite-dimensional real normed space, the smooth-test Poincaré inequality with a
nonnegative constant `C` implies `Var_μ(f) ≤ C * K²` for every `K`-Lipschitz function `f`, and
`E|g - E g|² ≤ 2 C * K²` for a complex-valued one. The measure is finite and may be singular. No
integrability is assumed: when the function is not square-integrable, the left-hand side is `0` by
Mathlib's conventions for the variance and the integral.

For a square-integrable function, smooth uniform approximation preserves the Lipschitz constant and
converges in `L²`, so continuity of the variance under `L²` convergence passes the bound to the
limit.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni,
  *An Introduction to Random Matrices*, §2.3.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology NNReal

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {C : ℝ} {K : ℝ≥0} {f : E → ℝ}

/-- `PoincareInequality.variance_le_of_lipschitzWith` for a square-integrable function and a
probability measure, by smooth approximation. -/
private theorem PoincareInequality.variance_le_of_lipschitzWith_of_memLp [IsProbabilityMeasure μ]
    (hP : PoincareInequality μ C) (hC : 0 ≤ C) (hf : LipschitzWith K f)
    (hfL : MemLp f 2 μ) : variance f μ ≤ C * (K : ℝ) ^ 2 := by
  classical
  have hε (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose g hgs hgK hgf using fun n ↦ hf.exists_contDiff_lipschitzWith_dist_lt (hε n)
  have hε_le (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbound (n : ℕ) (x : E) : ‖g n x‖ ≤ ‖f x‖ + 1 :=
    norm_le_norm_add_const_of_dist_le ((hgf n x).le.trans (hε_le n))
  have hbL : MemLp (fun x ↦ ‖f x‖ + 1) 2 μ := hfL.norm.add (memLp_const 1)
  have hgL (n : ℕ) : MemLp (g n) 2 μ :=
    hbL.mono' (hgs n).continuous.aestronglyMeasurable (.of_forall (hbound n))
  have hL2 : Tendsto (fun n ↦ eLpNorm (g n - f) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun _ ↦ zero_le) fun n ↦ ?_
    simpa using eLpNorm_le_of_ae_bound (p := 2) ((hgL n).sub hfL).aestronglyMeasurable
      (.of_forall fun x ↦ (dist_eq_norm (g n x) (f x)).symm.trans_le (hgf n x).le)
  apply le_of_tendsto (tendsto_variance_of_tendsto_eLpNorm_sub hfL hgL hL2)
  exact .of_forall fun n ↦ by
    have hgrad (x : E) : ‖fderiv ℝ (g n) x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ (hgK n)
    have hgradL : MemLp (fun x ↦ ‖fderiv ℝ (g n) x‖) 2 μ :=
      MemLp.of_bound ((hgs n).continuous_fderiv (by simp)).norm.aestronglyMeasurable K
        (.of_forall fun x ↦ by simpa only [norm_norm] using hgrad x)
    calc
      variance (g n) μ ≤ C * ∫ x, ‖fderiv ℝ (g n) x‖ ^ 2 ∂μ :=
        hP.apply _ (hgs n) (hgL n) hgradL
      _ ≤ C * ∫ _ : E, (K : ℝ) ^ 2 ∂μ := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact integral_mono hgradL.integrable_sq (integrable_const _) fun x ↦
          (sq_le_sq₀ (norm_nonneg _) K.coe_nonneg).2 (hgrad x)
      _ = C * (K : ℝ) ^ 2 := by simp

/-- A nonnegative Poincaré constant bounds the variance of a Lipschitz function by the constant
times the square of its Lipschitz bound. If the function is not square-integrable, its variance is
`0` by convention. -/
theorem PoincareInequality.variance_le_of_lipschitzWith [IsFiniteMeasure μ]
    (hP : PoincareInequality μ C) (hC : 0 ≤ C) (hf : LipschitzWith K f) :
    variance f μ ≤ C * (K : ℝ) ^ 2 := by
  by_cases hfL : MemLp f 2 μ
  · rcases hP.eq_zero_or_measure_univ_eq_one with rfl | hμ
    · rw [variance_zero_measure]
      positivity
    have : IsProbabilityMeasure μ := ⟨hμ⟩
    exact hP.variance_le_of_lipschitzWith_of_memLp hC hf hfL
  · rw [variance_of_not_memLp hf.continuous.aestronglyMeasurable hfL]
    positivity

/-- A nonnegative Poincaré constant bounds the mean square deviation of a complex-valued Lipschitz
function by twice the constant times the square of its Lipschitz bound, one contribution coming from
the real and one from the imaginary part. If the function is not square-integrable, the integral on
the left is `0` by convention. -/
theorem PoincareInequality.integral_norm_sub_integral_sq_le_of_lipschitzWith [IsFiniteMeasure μ]
    {g : E → ℂ} (hP : PoincareInequality μ C) (hC : 0 ≤ C) (hg : LipschitzWith K g) :
    ∫ x, ‖g x - ∫ y, g y ∂μ‖ ^ 2 ∂μ ≤ 2 * C * (K : ℝ) ^ 2 := by
  by_cases hgL : MemLp g 2 μ
  swap
  · have hsq : ¬ Integrable (fun x ↦ ‖g x - ∫ y, g y ∂μ‖ ^ 2) μ := fun h ↦ hgL <|
      (memLp_sub_iff_memLp_left' (memLp_const _)).1 ((memLp_two_iff_integrable_sq_norm
        (hg.continuous.sub continuous_const).aestronglyMeasurable).2 h)
    rw [integral_undef hsq]
    positivity
  have hgi : Integrable g μ := hgL.integrable one_le_two
  have hreL : MemLp (fun x ↦ (g x).re) 2 μ := hgL.re
  have himL : MemLp (fun x ↦ (g x).im) 2 μ := hgL.im
  have hre := hP.variance_le_of_lipschitzWith (f := fun x ↦ (g x).re) hC
    (lipschitzWith_iff_norm_sub_le.2 fun x y ↦ (Complex.abs_re_le_norm (g x - g y)).trans
      (lipschitzWith_iff_norm_sub_le.1 hg x y))
  have him := hP.variance_le_of_lipschitzWith (f := fun x ↦ (g x).im) hC
    (lipschitzWith_iff_norm_sub_le.2 fun x y ↦ (Complex.abs_im_le_norm (g x - g y)).trans
      (lipschitzWith_iff_norm_sub_le.1 hg x y))
  rw [variance_eq_integral hreL.aestronglyMeasurable.aemeasurable] at hre
  rw [variance_eq_integral himL.aestronglyMeasurable.aemeasurable] at him
  have hsplit (x : E) : ‖g x - ∫ y, g y ∂μ‖ ^ 2 =
      ((g x).re - ∫ y, (g y).re ∂μ) ^ 2 + ((g x).im - ∫ y, (g y).im ∂μ) ^ 2 := by
    have h₁ : ∫ y, (g y).re ∂μ = (∫ y, g y ∂μ).re := integral_re hgi
    have h₂ : ∫ y, (g y).im ∂μ = (∫ y, g y ∂μ).im := integral_im hgi
    rw [h₁, h₂, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq, sq]
  simp_rw [hsplit]
  refine (integral_add (hreL.sub (memLp_const _)).integrable_sq
    (himL.sub (memLp_const _)).integrable_sq).trans_le ?_
  simp only [Pi.sub_apply]
  linarith

end MeasureTheory.Measure
