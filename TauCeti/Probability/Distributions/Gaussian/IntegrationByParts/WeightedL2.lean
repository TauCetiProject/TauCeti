/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# The weight `‖x‖` in `L²` of a Gaussian law

Let `γ = N(0, v I)` on `EuclideanSpace ℝ ι`. If `f` and its gradient are square-integrable for `γ`,
then so is `‖x‖ f`, and for `v ≥ 0`, with `d` the dimension,

`∫ (‖x‖ f)² dγ ≤ 2 v d ∫ f² dγ + 4 v² ∫ ‖∇ f‖² dγ`.

So multiplication by the coordinates is bounded from the Gaussian Sobolev space to `L²`, and an
estimate in that space needs no separate condition on the growth of `f`.

For `f` with compact support, Stein's identity for the function `xᵢ f²` gives
`∫ (xᵢ f)² = v ∫ f² + 2 v ∫ (xᵢ f) ∂ᵢ f`, and Young's inequality absorbs `xᵢ f` on the left. The
general case follows by cutting `f` off and Fatou's lemma. The constants do not depend on `f`, so
the statement also holds for functions on a product whose second factor is `γ`, with the gradient in
the second variable only.

## Main results

* `TauCeti.Probability.integral_norm_mul_sq_le_multivariateGaussian`: the inequality.
* `TauCeti.Probability.memLp_norm_mul_multivariateGaussian`: `‖x‖ f ∈ L²(γ)`, for every real `v`.
* `TauCeti.Probability.memLp_norm_snd_mul_prod_multivariateGaussian`: the same for
  `(x, w) ↦ ‖w‖ f (x, w)` and a product measure `μ.prod γ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Gradient Topology

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℝ}

/-- The inequality for one coordinate and a function with compact support. -/
private theorem integral_apply_mul_sq_le (hv : 0 ≤ v) {g : EuclideanSpace ℝ ι → ℝ}
    (hg : Differentiable ℝ g) (hgc : HasCompactSupport g) (i : ι)
    (hD : MemLp (fun x ↦ ∇ g x i) 2 (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, (x i * g x) ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) ≤
      2 * v * ∫ x, g x ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) +
        4 * v ^ 2 * ∫ x, ∇ g x i ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) := by
  set γ := multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))
  have hxi : Differentiable ℝ fun x : EuclideanSpace ℝ ι ↦ x i :=
    (contDiff_piLp_apply 2).differentiable one_ne_zero
  have hxg : MemLp (fun x ↦ x i * g x) 2 γ :=
    (hxi.continuous.mul hg.continuous).memLp_of_hasCompactSupport hgc.mul_left
  have hg2 : MemLp g 2 γ := hg.continuous.memLp_of_hasCompactSupport hgc
  have hcross : Integrable (fun x ↦ x i * g x * ∇ g x i) γ := hxg.integrable_mul hD
  -- The derivative of `xᵢ g²` in the direction `eᵢ`.
  have hderiv (x : EuclideanSpace ℝ ι) :
      fderiv ℝ (fun y ↦ y i * g y ^ 2) x (EuclideanSpace.single i 1) =
        g x ^ 2 + 2 * (x i * g x * ∇ g x i) := by
    have hx : fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ y i) x (EuclideanSpace.single i 1) = 1 := by
      rw [← gradient_apply_eq_fderiv_apply_single, gradient_euclideanSpace_apply]
      simp
    rw [fderiv_fun_mul (hxi x) ((hg x).fun_pow 2), fderiv_fun_pow 2 (hg x)]
    simp only [add_apply, smul_apply, smul_eq_mul, hx, gradient_apply_eq_fderiv_apply_single]
    ring
  have hstein := integral_sub_mul_eq_mul_integral_fderiv_multivariateGaussian hv (θ := 0)
    (f := fun y ↦ y i * g y ^ 2) (hxi.fun_mul (hg.fun_pow 2)) i
    ((hxg.integrable_sq).congr (.of_forall fun x ↦ by simp; ring))
    ((hg2.integrable_sq.add (hcross.const_mul 2)).congr (.of_forall fun x ↦ (hderiv x).symm))
  have hleft : ∫ x, (x i * g x) ^ 2 ∂γ = v * ∫ x, (g x ^ 2 + 2 * (x i * g x * ∇ g x i)) ∂γ := by
    simp_rw [← hderiv]
    rw [← hstein]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp
    ring
  -- Young's inequality.
  have h₁ : Integrable (fun x ↦ v * g x ^ 2) γ := hg2.integrable_sq.const_mul v
  have h₂ : Integrable (fun x ↦ 1 / 2 * (x i * g x) ^ 2) γ := hxg.integrable_sq.const_mul _
  have h₁₂ : Integrable (fun x ↦ v * g x ^ 2 + 1 / 2 * (x i * g x) ^ 2) γ := h₁.add h₂
  have h₃ : Integrable (fun x ↦ 2 * v ^ 2 * ∇ g x i ^ 2) γ := hD.integrable_sq.const_mul _
  have hle : v * ∫ x, (g x ^ 2 + 2 * (x i * g x * ∇ g x i)) ∂γ ≤
      ∫ x, (v * g x ^ 2 + 1 / 2 * (x i * g x) ^ 2 + 2 * v ^ 2 * ∇ g x i ^ 2) ∂γ := by
    rw [← integral_const_mul]
    refine integral_mono ((hg2.integrable_sq.add (hcross.const_mul 2)).const_mul v)
      (h₁₂.add h₃) fun x ↦ ?_
    dsimp only
    linarith [sq_nonneg (x i * g x - 2 * v * ∇ g x i)]
  have hsplit : ∫ x, (v * g x ^ 2 + 1 / 2 * (x i * g x) ^ 2 + 2 * v ^ 2 * ∇ g x i ^ 2) ∂γ =
      v * ∫ x, g x ^ 2 ∂γ + 1 / 2 * ∫ x, (x i * g x) ^ 2 ∂γ +
        2 * v ^ 2 * ∫ x, ∇ g x i ^ 2 ∂γ := by
    rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul, integral_const_mul,
      integral_const_mul]
  linarith

/-- The inequality for a function with compact support. -/
private theorem integral_norm_mul_sq_le_of_hasCompactSupport (hv : 0 ≤ v)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Differentiable ℝ g) (hgc : HasCompactSupport g)
    (hD : MemLp (∇ g) 2 (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, (‖x‖ * g x) ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) ≤
      2 * v * Fintype.card ι * ∫ x, g x ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) +
        4 * v ^ 2 * ∫ x, ‖∇ g x‖ ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) := by
  have hDi (i : ι) := hD.eval_piLp i
  have hxg (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i * g x) 2
      (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))) :=
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ ι ↦ x i).mul
      hg.continuous).memLp_of_hasCompactSupport hgc.mul_left
  simp_rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, ← mul_pow]
  rw [integral_finsetSum _ fun i _ ↦ (hxg i).integrable_sq,
    integral_finsetSum _ fun i _ ↦ (hDi i).integrable_sq]
  refine (Finset.sum_le_sum fun i _ ↦ integral_apply_mul_sq_le hv hg hgc i (hDi i)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- Cutting off a differentiable function `f`: for every measure `μ` with `f` and `∇ f` in `L²(μ)`,
there are differentiable functions `g n` with compact support, bounded by `f`, that agree with `f`
at each point for large `n`, and whose gradients converge to `∇ f` in `L²` norm. -/
private theorem exists_seq_hasCompactSupport {μ : Measure (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) (hf2 : MemLp f 2 μ)
    (hD : MemLp (∇ f) 2 μ) :
    ∃ g : ℕ → EuclideanSpace ℝ ι → ℝ, (∀ n, Differentiable ℝ (g n)) ∧
      (∀ n, HasCompactSupport (g n)) ∧ (∀ n x, |g n x| ≤ |f x|) ∧
      (∀ x, ∀ᶠ n in atTop, g n x = f x) ∧ (∀ n, MemLp (∇ (g n)) 2 μ) ∧
      Tendsto (fun n ↦ ∫ x, ‖∇ (g n) x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖∇ f x‖ ^ 2 ∂μ)) := by
  obtain ⟨C, hC⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := EuclideanSpace ℝ ι)
  have hn (n : ℕ) : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  choose χ hχ hχc hχ1 _ hχd _ hχI using fun n : ℕ ↦ hC (n + 1) (by linarith [hn n])
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hχd 0 0)
  have hχ' (n x) : |χ n x| ≤ 1 := abs_le.2 ⟨by linarith [(hχI n x).1], (hχI n x).2⟩
  have hχdiff (n) : Differentiable ℝ (χ n) := (hχ n).differentiable (by simp)
  -- Near each point, `χ n f` agrees with `f` for large `n`.
  have hev (x) : ∀ᶠ n in atTop, (fun x ↦ χ n x * f x) =ᶠ[𝓝 x] f := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖x‖] with n hx
    filter_upwards [hχ1 n x (by linarith)] with y hy
    rw [hy, one_mul]
  have hleD (n x) : ‖∇ (fun x ↦ χ n x * f x) x‖ ≤ ‖∇ f x‖ + C * ‖f x‖ := by
    rw [gradient_fun_mul (hχdiff n x) (hf x)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, RCLike.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ' n x)
    · rw [norm_smul, RCLike.norm_conj, mul_comm, norm_gradient_eq_norm_fderiv]
      gcongr
      exact (hχd n x).trans (div_le_self hC0 (hn n))
  have hB : MemLp (fun x ↦ ‖∇ f x‖ + C * ‖f x‖) 2 μ := hD.norm.add (hf2.norm.const_mul C)
  have hDn (n) : MemLp (∇ fun x ↦ χ n x * f x) 2 μ :=
    hB.mono' (measurable_gradient _).aestronglyMeasurable (.of_forall (hleD n))
  refine ⟨fun n x ↦ χ n x * f x, fun n ↦ (hχdiff n).mul hf, fun n ↦ (hχc n).mul_right,
    fun n x ↦ ?_, fun x ↦ (hev x).mono fun n h ↦ h.self_of_nhds, hDn,
    tendsto_integral_of_dominated_convergence _
      (fun n ↦ (hDn n).norm.integrable_sq.aestronglyMeasurable) hB.integrable_sq
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)⟩
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ' n x)
  · rw [norm_pow, norm_norm]
    gcongr
    exact hleD n x
  · refine tendsto_const_nhds.congr' ((hev x).mono fun n h ↦ ?_)
    simp only [gradient, h.fderiv_eq]

/-- Both conclusions for `v ≥ 0`, by cutting `f` off. -/
private theorem integrable_and_integral_norm_mul_sq_le (hv : 0 ≤ v)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hf2 : MemLp f 2 (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))))
    (hD : MemLp (∇ f) 2 (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)))) :
    Integrable (fun x ↦ (‖x‖ * f x) ^ 2) (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))) ∧
      ∫ x, (‖x‖ * f x) ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) ≤
        2 * v * Fintype.card ι * ∫ x, f x ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) +
          4 * v ^ 2 * ∫ x, ‖∇ f x‖ ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) := by
  set γ := multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))
  obtain ⟨g, hg, hgc, hle, hev, hDg, hlimD⟩ := exists_seq_hasCompactSupport hf hf2 hD
  have hbound (n) : ∫ x, (‖x‖ * g n x) ^ 2 ∂γ ≤
      2 * v * Fintype.card ι * ∫ x, f x ^ 2 ∂γ + 4 * v ^ 2 * ∫ x, ‖∇ (g n) x‖ ^ 2 ∂γ := by
    refine (integral_norm_mul_sq_le_of_hasCompactSupport hv (hg n) (hgc n) (hDg n)).trans ?_
    gcongr 2 * v * _ * ?_ + _
    exact integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _) hf2.integrable_sq
      (.of_forall fun x ↦ sq_le_sq.2 (hle n x))
  have hint (n) : Integrable (fun x ↦ (‖x‖ * g n x) ^ 2) γ :=
    ((continuous_norm.mul (hg n).continuous).memLp_of_hasCompactSupport
      (hgc n).mul_left).integrable_sq
  have hlim (x) : Tendsto (fun n ↦ (‖x‖ * g n x) ^ 2) atTop (𝓝 ((‖x‖ * f x) ^ 2)) :=
    tendsto_const_nhds.congr' ((hev x).mono fun n h ↦ by simp only [h])
  -- Fatou's lemma, with every bound larger than the limit of the bounds for `g n`.
  have hfreq {ε : ℝ} (hε : 0 < ε) := ((((hlimD.const_mul (4 * v ^ 2)).const_add
    (2 * v * Fintype.card ι * ∫ x, f x ^ 2 ∂γ)).eventually_le_const
      (lt_add_of_pos_right _ hε)).mono fun n h ↦ (hbound n).trans h).frequently
  have hnonneg : ∀ᶠ n in atTop, 0 ≤ᵐ[γ] fun x ↦ (‖x‖ * g n x) ^ 2 :=
    .of_forall fun n ↦ .of_forall fun x ↦ sq_nonneg _
  exact ⟨integrable_of_tendsto_of_integral_le (.of_forall hint) hnonneg (.of_forall hlim)
    (hfreq one_pos), le_of_forall_pos_le_add fun ε hε ↦ integral_le_of_tendsto_of_integral_le
      (.of_forall hint) hnonneg (.of_forall hlim) (hfreq hε)⟩

/-- For `v < 0` the matrix `v I` is not a covariance matrix, and Mathlib's `N(0, v I)` is the Dirac
mass at `0`. -/
private theorem ae_eq_zero_of_neg (hv : v < 0) :
    ∀ᵐ x ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)), x = 0 := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact .of_forall fun x ↦ Subsingleton.elim _ _
  · rw [multivariateGaussian_of_not_posSemidef 0 fun h ↦ hv.not_ge ?_]
    · simp [ae_dirac_eq]
    · simpa using h.diag_nonneg (i := i)

/-- **The weight `‖x‖` in `L²` of a Gaussian law.** Let `γ = N(0, v I)`, `v ≥ 0`, in dimension `d`.
If `f` is differentiable, and `f` and `∇ f` are square-integrable, then
`∫ (‖x‖ f)² dγ ≤ 2 v d ∫ f² dγ + 4 v² ∫ ‖∇ f‖² dγ`. The left side is an integral of an integrable
function by `TauCeti.Probability.memLp_norm_mul_multivariateGaussian`. -/
theorem integral_norm_mul_sq_le_multivariateGaussian (hv : 0 ≤ v)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hf2 : MemLp f 2 (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))))
    (hD : MemLp (∇ f) 2 (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, (‖x‖ * f x) ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) ≤
      2 * v * Fintype.card ι * ∫ x, f x ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) +
        4 * v ^ 2 * ∫ x, ‖∇ f x‖ ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) :=
  (integrable_and_integral_norm_mul_sq_le hv hf hf2 hD).2

/-- If `f` is differentiable, and `f` and `∇ f` are square-integrable for `N(0, v I)`, then so is
`‖x‖ f`. For `v < 0` the law is the Dirac mass at `0`. -/
theorem memLp_norm_mul_multivariateGaussian {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f)
    (hf2 : MemLp f 2 (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))))
    (hD : MemLp (∇ f) 2 (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)))) :
    MemLp (fun x ↦ ‖x‖ * f x) 2 (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))) := by
  rcases lt_or_ge v 0 with hv | hv
  · refine MemLp.zero.ae_eq ?_
    filter_upwards [ae_eq_zero_of_neg hv] with x hx
    simp [hx]
  · exact (memLp_two_iff_integrable_sq
      (continuous_norm.mul hf.continuous).aestronglyMeasurable).2
        (integrable_and_integral_norm_mul_sq_le hv hf hf2 hD).1

/-- Let `γ = N(0, v I)`, and let `f (x, w)` be differentiable in `w` for almost every `x`. If `f`
and its gradient in `w` are square-integrable for the product measure `μ.prod γ`, then so is
`‖w‖ f (x, w)`. -/
theorem memLp_norm_snd_mul_prod_multivariateGaussian {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X × EuclideanSpace ℝ ι → ℝ}
    (hf : ∀ᵐ x ∂μ, Differentiable ℝ fun w ↦ f (x, w))
    (hf2 : MemLp f 2 (μ.prod (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)))))
    (hD : MemLp (fun z ↦ ∇ (fun w ↦ f (z.1, w)) z.2) 2
      (μ.prod (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))))) :
    MemLp (fun z ↦ ‖z.2‖ * f z) 2 (μ.prod (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)))) := by
  rcases lt_or_ge v 0 with hv | hv
  · refine MemLp.zero.ae_eq ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_eq_zero_of_neg hv)] with z hz
    simp [hz]
  have hm : AEStronglyMeasurable (fun z : X × EuclideanSpace ℝ ι ↦ ‖z.2‖ * f z)
      (μ.prod (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)))) :=
    measurable_snd.norm.aestronglyMeasurable.mul hf2.aestronglyMeasurable
  have hfi := hf2.integrable_sq
  have hDi := hD.norm.integrable_sq
  -- Almost every section satisfies the hypotheses, and the bound is integrable in `x`.
  have hsec : ∀ᵐ x ∂μ, Integrable (fun w ↦ (‖w‖ * f (x, w)) ^ 2)
      (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))) ∧
      ∫ w, (‖w‖ * f (x, w)) ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) ≤
        2 * v * Fintype.card ι * ∫ w, f (x, w) ^ 2
            ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) +
          4 * v ^ 2 * ∫ w, ‖∇ (fun w ↦ f (x, w)) w‖ ^ 2
            ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) := by
    filter_upwards [hf, hf2.ae_memLp_prod_right, hD.ae_memLp_prod_right] with x hx h₁ h₂
    exact integrable_and_integral_norm_mul_sq_le hv hx h₁ h₂
  refine (memLp_two_iff_integrable_sq hm).2 ((integrable_prod_iff (hm.pow 2)).2
    ⟨hsec.mono fun x hx ↦ hx.1, ?_⟩)
  refine ((hfi.integral_prod_left.const_mul (2 * v * Fintype.card ι)).add
    (hDi.integral_prod_left.const_mul (4 * v ^ 2))).mono'
      (hm.pow 2).norm.integral_prod_right' (hsec.mono fun x hx ↦ ?_)
  simp only [Pi.pow_apply, norm_pow, Real.norm_eq_abs, sq_abs]
  rw [abs_of_nonneg (integral_nonneg fun w ↦ sq_nonneg _)]
  exact hx.2

end TauCeti.Probability
