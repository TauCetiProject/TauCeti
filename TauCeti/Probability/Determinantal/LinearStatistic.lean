/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Correlation
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
import TauCeti.Data.Fin.Tuple.Embedding

/-!
# Linear statistics of finite determinantal ensembles

Let `φ₁, …, φₙ` be orthonormal in `L²(μ)`, `K = finiteRankKernel φ` the kernel of the orthogonal
projection onto their span, and `x` the labelled determinantal ensemble with density
`det [K (xᵢ, xⱼ)] / n!` with respect to `μ^⊗n`. A linear statistic of the ensemble is a sum
`∑ᵢ f (xᵢ)` over its particles. This file computes the mean, covariance and variance of linear
statistics in terms of the kernel:

* `𝔼 ∑ᵢ f (xᵢ) = ∫ f(x) K x x dμ(x)`;
* `Cov (∑ᵢ f (xᵢ), ∑ᵢ g (xᵢ)) = ∫ f(x) g(x) K x x dμ(x) - ∫∫ f(x) g(y) ‖K x y‖² dμ(x) dμ(y)`;
* `Var (∑ᵢ f (xᵢ)) = ∫ f(x)² K x x dμ(x) - ∫∫ f(x) f(y) ‖K x y‖² dμ(x) dμ(y)`,

for real `f, g` that are square-integrable with respect to the intensity `K x x μ(dx)`.

These follow from the correlation functions, through the identity
`𝔼 ∑ₐ F (x ∘ a) = ∫ F(y) det [K (yᵢ, yⱼ)] dμ^⊗k(y)` over the injective choices `a` of `k` labels
(`TauCeti.integral_sum_embedding_comp_determinantalEnsemble`). The case `k = 1` is the mean, and
the case `k = 2`, with the two-point determinant `K x x K y y - ‖K x y‖²`
(`TauCeti.re_det_submatrix_finiteRankKernel_fin_two`), gives the off-diagonal part
`∑_{i ≠ j} f (xᵢ) g (xⱼ)` of the product of two linear statistics.

## Main statements

* `TauCeti.integral_sum_apply_determinantalEnsemble`: the mean of a linear statistic.
* `TauCeti.memLp_sum_apply_determinantalEnsemble`: a linear statistic of a function that is
  square-integrable against the intensity is square-integrable.
* `TauCeti.covariance_sum_apply_determinantalEnsemble`: the covariance of two linear statistics.
* `TauCeti.variance_sum_apply_determinantalEnsemble`: the variance of a linear statistic.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Lemma 3.2.2 and §4.2.
* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), §4.2.
* A. Soshnikov, *Determinantal random point fields*, Russian Math. Surveys 55 (2000), §2.
-/

public section

noncomputable section

open MeasureTheory Matrix Finset Function ProbabilityTheory
open scoped ENNReal ComplexOrder

namespace TauCeti

variable {ι E 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [MeasurableSpace E]
  {μ : Measure E} [SigmaFinite μ] {φ : ι → E → 𝕜}

section LinearStatistic

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [DecidableEq ι] [SigmaFinite μ] in
private theorem integrable_one_point {f : E → G}
    (hf : Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) • f x) μ) :
    Integrable (fun y : Fin 1 → E ↦
      RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det • f (y 0))
        (Measure.pi fun _ ↦ μ) := by
  refine (((measurePreserving_piUnique fun _ : Fin 1 ↦ μ).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 hf).congr (.of_forall fun y ↦ ?_)
  simp [Matrix.det_unique]

/-- Each particle of a finite determinantal ensemble has integrable `f`-value as soon as `f` is
integrable against the intensity `K x x μ(dx)`. -/
theorem integrable_apply_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {f : E → G}
    (hf : Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) • f x) μ) (i : ι) :
    Integrable (fun x ↦ f (x i)) (determinantalEnsemble μ φ) :=
  integrable_comp_determinantalEnsemble hφ horth (integrable_one_point hf)
    (Equiv.embeddingUnique.symm i)

/-- **Campbell's formula for a finite determinantal ensemble**: the mean of the linear statistic
`∑ᵢ f (xᵢ)` is `∫ f(x) K x x dμ(x)`, for every `f` integrable against the intensity. -/
theorem integral_sum_apply_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {f : E → G}
    (hf : Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) • f x) μ) :
    ∫ x, ∑ i, f (x i) ∂determinantalEnsemble μ φ =
      ∫ x, RCLike.re (finiteRankKernel φ x x) • f x ∂μ := by
  have hsum (x : ι → E) : ∑ i, f (x i) = ∑ a : Fin 1 ↪ ι, f ((x ∘ a) 0) :=
    (Fintype.sum_equiv Equiv.embeddingUnique _ _ fun _ ↦ rfl).symm
  simp_rw [hsum]
  rw [integral_sum_embedding_comp_determinantalEnsemble hφ horth (integrable_one_point hf),
    ← (measurePreserving_piUnique fun _ : Fin 1 ↦ μ).integral_comp']
  simp [Matrix.det_unique]

omit [DecidableEq ι] [SigmaFinite μ] in
/-- A function that is square-integrable against the intensity is integrable against it. -/
private theorem integrable_re_finiteRankKernel_self_mul (hφ : ∀ i, MemLp (φ i) 2 μ) {f : E → ℝ}
    (hfm : AEStronglyMeasurable f μ)
    (hf : Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) * f x ^ 2) μ) :
    Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) * f x) μ := by
  have hK := (integrable_finiteRankKernel_self hφ).re
  refine (hK.add hf).mono' (hK.aestronglyMeasurable.mul hfm) (.of_forall fun x ↦ ?_)
  have h0 := re_finiteRankKernel_self_nonneg φ x
  rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  have : |f x| ≤ 1 + f x ^ 2 := by nlinarith [abs_nonneg (f x), sq_abs (f x)]
  nlinarith [mul_le_mul_of_nonneg_left this h0]

omit [DecidableEq ι] [SigmaFinite μ] in
/-- The product of two functions that are square-integrable against the intensity is integrable
against it. -/
private theorem integrable_re_finiteRankKernel_self_mul_mul (hφ : ∀ i, MemLp (φ i) 2 μ)
    {f g : E → ℝ} (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) * f x ^ 2) μ)
    (hg : Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) * g x ^ 2) μ) :
    Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) * (f x * g x)) μ := by
  refine (hf.add hg).mono' ((integrable_finiteRankKernel_self hφ).re.aestronglyMeasurable.mul
    (hfm.mul hgm)) (.of_forall fun x ↦ ?_)
  have h0 := re_finiteRankKernel_self_nonneg φ x
  rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_mul]
  have : |f x| * |g x| ≤ f x ^ 2 + g x ^ 2 := by
    nlinarith [abs_nonneg (f x), abs_nonneg (g x), sq_abs (f x), sq_abs (g x)]
  nlinarith [mul_le_mul_of_nonneg_left this h0]

omit [DecidableEq ι] in
/-- Transfer of the two-point integrability hypothesis from `μ ⊗ μ` to `μ^⊗2`. -/
private theorem integrable_two_point {f g : E → ℝ}
    (hfg : Integrable (fun p : E × E ↦ (RCLike.re (finiteRankKernel φ p.1 p.1) *
      RCLike.re (finiteRankKernel φ p.2 p.2) - ‖finiteRankKernel φ p.1 p.2‖ ^ 2) *
        (f p.1 * g p.2)) (μ.prod μ)) :
    Integrable (fun y : Fin 2 → E ↦
      RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det • (f (y 0) * g (y 1)))
        (Measure.pi fun _ ↦ μ) := by
  refine (((measurePreserving_piFinTwo fun _ : Fin 2 ↦ μ).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 hfg).congr (.of_forall fun y ↦ ?_)
  simp [re_det_submatrix_finiteRankKernel_fin_two]

/-- The two-point identity for products: the expected off-diagonal sum `∑_{i ≠ j} f (xᵢ) g (xⱼ)` is
`∫ f(p.1) g(p.2) (K x x K y y - ‖K x y‖²) d(μ ⊗ μ)(p)`. -/
private theorem integral_sum_embedding_two_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {f g : E → ℝ}
    (hfg : Integrable (fun p : E × E ↦ (RCLike.re (finiteRankKernel φ p.1 p.1) *
      RCLike.re (finiteRankKernel φ p.2 p.2) - ‖finiteRankKernel φ p.1 p.2‖ ^ 2) *
        (f p.1 * g p.2)) (μ.prod μ)) :
    ∫ x, ∑ a : Fin 2 ↪ ι, f (x (a 0)) * g (x (a 1)) ∂determinantalEnsemble μ φ =
      ∫ p, (RCLike.re (finiteRankKernel φ p.1 p.1) * RCLike.re (finiteRankKernel φ p.2 p.2) -
        ‖finiteRankKernel φ p.1 p.2‖ ^ 2) * (f p.1 * g p.2) ∂μ.prod μ := by
  have h := integral_sum_embedding_comp_determinantalEnsemble hφ horth
    (integrable_two_point (φ := φ) hfg)
  simp only [Function.comp_apply] at h
  rw [h, ← (measurePreserving_piFinTwo fun _ : Fin 2 ↦ μ).integral_comp']
  simp [re_det_submatrix_finiteRankKernel_fin_two]

/-- A linear statistic `∑ᵢ f (xᵢ)` of a finite determinantal ensemble is square-integrable as soon
as `f` is square-integrable against the intensity `K x x μ(dx)`. -/
theorem memLp_sum_apply_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {f : E → ℝ}
    (hfm : AEStronglyMeasurable f μ)
    (hf : Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) * f x ^ 2) μ) :
    MemLp (fun x : ι → E ↦ ∑ i, f (x i)) 2 (determinantalEnsemble μ φ) := by
  refine memLp_finsetSum _ fun i _ ↦ ?_
  have h1 := integrable_apply_determinantalEnsemble hφ horth
    (integrable_re_finiteRankKernel_self_mul hφ hfm hf) i
  exact (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).2
    (integrable_apply_determinantalEnsemble hφ horth hf i)

omit [DecidableEq ι] [SigmaFinite μ] in
/-- The off-diagonal two-point integrand `f x g y ‖K x y‖²` is integrable on `μ ⊗ μ`, dominated
by `|f x| K x x · |g y| K y y` through `‖K x y‖² ≤ K x x K y y`. -/
private theorem integrable_mul_mul_norm_finiteRankKernel_sq (hφ : ∀ i, MemLp (φ i) 2 μ)
    {f g : E → ℝ} (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf1 : Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) * f x) μ)
    (hg1 : Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) * g x) μ) :
    Integrable (fun p : E × E ↦ f p.1 * g p.2 * ‖finiteRankKernel φ p.1 p.2‖ ^ 2)
      (μ.prod μ) := by
  have hKm : AEStronglyMeasurable (fun p : E × E ↦ ‖finiteRankKernel φ p.1 p.2‖ ^ 2)
      (μ.prod μ) := by
    simp only [finiteRankKernel_def]
    exact ((Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hφ i).aestronglyMeasurable.comp_fst.mul
        (hφ i).star.aestronglyMeasurable.comp_snd).norm).pow 2
  refine (hf1.mul_prod hg1).norm.mono' ((hfm.comp_fst.mul hgm.comp_snd).mul hKm)
    (.of_forall fun p ↦ ?_)
  have h0 := re_finiteRankKernel_self_nonneg φ p.1
  have h1 := re_finiteRankKernel_self_nonneg φ p.2
  have hle := norm_finiteRankKernel_sq_le φ p.1 p.2
  simp only [norm_mul, Real.norm_eq_abs, abs_pow, abs_norm, abs_of_nonneg h0, abs_of_nonneg h1]
  calc |f p.1| * |g p.2| * ‖finiteRankKernel φ p.1 p.2‖ ^ 2
      ≤ |f p.1| * |g p.2| *
          (RCLike.re (finiteRankKernel φ p.1 p.1) * RCLike.re (finiteRankKernel φ p.2 p.2)) := by
        gcongr
    _ = RCLike.re (finiteRankKernel φ p.1 p.1) * |f p.1| *
          (RCLike.re (finiteRankKernel φ p.2 p.2) * |g p.2|) := by ring

/-- **The covariance of two linear statistics of a finite determinantal ensemble.** For real
`f, g` square-integrable against the intensity `K x x μ(dx)`, where `K = finiteRankKernel φ`,
`Cov (∑ᵢ f (xᵢ), ∑ᵢ g (xᵢ)) = ∫ f(x) g(x) K x x dμ(x) - ∫∫ f(x) g(y) ‖K x y‖² dμ(y) dμ(x)`. -/
theorem covariance_sum_apply_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {f g : E → ℝ}
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) * f x ^ 2) μ)
    (hg : Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) * g x ^ 2) μ) :
    cov[fun x ↦ ∑ i, f (x i), fun x ↦ ∑ i, g (x i); determinantalEnsemble μ φ] =
      ∫ x, RCLike.re (finiteRankKernel φ x x) * (f x * g x) ∂μ -
        ∫ x, ∫ y, f x * g y * ‖finiteRankKernel φ x y‖ ^ 2 ∂μ ∂μ := by
  have := isProbabilityMeasure_determinantalEnsemble hφ horth
  set K := finiteRankKernel φ
  have hf1 := integrable_re_finiteRankKernel_self_mul hφ hfm hf
  have hg1 := integrable_re_finiteRankKernel_self_mul hφ hgm hg
  have hfg1 := integrable_re_finiteRankKernel_self_mul_mul hφ hfm hgm hf hg
  have hprod : Integrable (fun p : E × E ↦
      RCLike.re (K p.1 p.1) * f p.1 * (RCLike.re (K p.2 p.2) * g p.2)) (μ.prod μ) :=
    hf1.mul_prod hg1
  have hoff := integrable_mul_mul_norm_finiteRankKernel_sq hφ hfm hgm hf1 hg1
  have hdiff : Integrable (fun p : E × E ↦ (RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2) -
      ‖K p.1 p.2‖ ^ 2) * (f p.1 * g p.2)) (μ.prod μ) :=
    (hprod.sub hoff).congr (.of_forall fun p ↦ by simp only [Pi.sub_apply]; ring)
  -- Split the product of the two statistics into its diagonal and off-diagonal sums, and
  -- evaluate them with the one-point and two-point correlation functions.
  rw [covariance_eq_sub (memLp_sum_apply_determinantalEnsemble hφ horth hfm hf)
    (memLp_sum_apply_determinantalEnsemble hφ horth hgm hg)]
  have hsplit (x : ι → E) : ((fun x : ι → E ↦ ∑ i, f (x i)) * fun x : ι → E ↦ ∑ i, g (x i)) x =
      ∑ i, f (x i) * g (x i) + ∑ a : Fin 2 ↪ ι, f (x (a 0)) * g (x (a 1)) :=
    sum_mul_sum_eq_sum_add_sum_embedding _ _
  -- The mean formula is stated with `•`, which is multiplication on `ℝ`.
  have hfgR : Integrable (fun x ↦ RCLike.re (K x x) • (f x * g x)) μ := by
    simpa only [smul_eq_mul] using hfg1
  have hfR : Integrable (fun x ↦ RCLike.re (K x x) • f x) μ := by simpa only [smul_eq_mul] using hf1
  have hgR : Integrable (fun x ↦ RCLike.re (K x x) • g x) μ := by simpa only [smul_eq_mul] using hg1
  rw [integral_congr_ae (.of_forall hsplit), integral_add, integral_sum_apply_determinantalEnsemble
      hφ horth hfgR, integral_sum_embedding_two_determinantalEnsemble hφ horth hdiff,
    integral_sum_apply_determinantalEnsemble hφ horth hfR,
    integral_sum_apply_determinantalEnsemble hφ horth hgR, ← integral_prod _ hoff]
  · have hsub : ∫ p, (RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2) - ‖K p.1 p.2‖ ^ 2) *
        (f p.1 * g p.2) ∂μ.prod μ = (∫ x, RCLike.re (K x x) * f x ∂μ) *
          (∫ y, RCLike.re (K y y) * g y ∂μ) - ∫ p, f p.1 * g p.2 * ‖K p.1 p.2‖ ^ 2 ∂μ.prod μ := by
      rw [← integral_prod_mul, ← integral_sub hprod hoff]
      exact integral_congr_ae (.of_forall fun p ↦ by ring)
    simp only [smul_eq_mul] at hsub ⊢
    rw [hsub]
    ring
  · exact integrable_finsetSum _ fun i _ ↦ integrable_apply_determinantalEnsemble hφ horth hfgR i
  · exact integrable_finsetSum _ fun a _ ↦ integrable_comp_determinantalEnsemble hφ horth
      (F := fun y ↦ f (y 0) * g (y 1)) (integrable_two_point hdiff) a

/-- **The variance of a linear statistic of a finite determinantal ensemble.** For real `f`
square-integrable against the intensity `K x x μ(dx)`, where `K = finiteRankKernel φ`,
`Var (∑ᵢ f (xᵢ)) = ∫ f(x)² K x x dμ(x) - ∫∫ f(x) f(y) ‖K x y‖² dμ(y) dμ(x)`. -/
theorem variance_sum_apply_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) {f : E → ℝ}
    (hfm : AEStronglyMeasurable f μ)
    (hf : Integrable (fun x ↦ RCLike.re (finiteRankKernel φ x x) * f x ^ 2) μ) :
    variance (fun x ↦ ∑ i, f (x i)) (determinantalEnsemble μ φ) =
      ∫ x, RCLike.re (finiteRankKernel φ x x) * f x ^ 2 ∂μ -
        ∫ x, ∫ y, f x * f y * ‖finiteRankKernel φ x y‖ ^ 2 ∂μ ∂μ := by
  have hf1 := integrable_apply_determinantalEnsemble hφ horth
    (integrable_re_finiteRankKernel_self_mul hφ hfm hf)
  rw [← covariance_self (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hf1 i).aemeasurable),
    covariance_sum_apply_determinantalEnsemble hφ horth hfm hfm hf hf]
  simp_rw [sq]

end LinearStatistic

end TauCeti
