/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.BumpFunction.TruncatedIdentity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.MemLp
import TauCeti.Analysis.Sobolev.DifferentiableCutoff
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# The weight `‖x - θ‖` in `L²` of a Gaussian law

Let `γ = N(θ, v I)` on `EuclideanSpace ℝ ι`. If `f` is differentiable and its gradient is
square-integrable for `γ`, then `f` and `‖x - θ‖ f` are square-integrable, and for `v ≥ 0`, with `d`
the dimension,

`∫ (‖x - θ‖ f)² dγ ≤ 2 v d ∫ f² dγ + 4 v² ∫ ‖∇ f‖² dγ`.

So multiplication by the centred coordinates is bounded from the Gaussian Sobolev space to `L²`, and
an estimate in that space needs no separate condition on the growth of `f`.

For `f` with compact support, Stein's identity for the function `(xᵢ - θᵢ) f²` gives
`∫ ((xᵢ - θᵢ) f)² = v ∫ f² + 2 v ∫ (xᵢ - θᵢ) f ∂ᵢ f`, and Young's inequality absorbs `(xᵢ - θᵢ) f`
on the left. If `f` and `∇ f` are square-integrable, the inequality follows by cutting `f` off and
Fatou's lemma. For a bounded function it also bounds the integral of `f²` over the outside of a
large ball by half of the whole integral and the gradient term. So `∫ f²` is bounded by the supremum
of `f²` on the ball and by `∫ ‖∇ f‖²`, and smooth truncations of the values of `f` give `f ∈ L²`
when only `∇ f` is known to be square-integrable.

The constants do not depend on `f`. So the statement about `‖x - θ‖ f` also holds on a product whose
second factor is `γ`, for functions that are square-integrable, and differentiable in the second
variable for almost every value of the first one, with a square-integrable gradient in the second
variable.

## Main results

* `TauCeti.Probability.memLp_of_memLp_gradient_multivariateGaussian`: `f ∈ L²(γ)` if
  `∇ f ∈ L²(γ)`, for every real `v`.
* `TauCeti.Probability.integral_norm_sub_mul_sq_le_multivariateGaussian`: the inequality.
* `TauCeti.Probability.memLp_norm_sub_mul_multivariateGaussian`: `‖x - θ‖ f ∈ L²(γ)`, for every
  real `v`.
* `TauCeti.Probability.memLp_norm_snd_sub_mul_prod_multivariateGaussian`: the same for
  `(x, w) ↦ ‖w - θ‖ f (x, w)` and a product measure `μ.prod γ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Gradient Topology

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℝ} {θ : EuclideanSpace ℝ ι}

/-- The inequality for one coordinate and a function with compact support. -/
private theorem integral_apply_sub_mul_sq_le (hv : 0 ≤ v) {g : EuclideanSpace ℝ ι → ℝ}
    (hg : Differentiable ℝ g) (hgc : HasCompactSupport g) (i : ι)
    (hD : MemLp (fun x ↦ ∇ g x i) 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, ((x i - θ i) * g x) ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) ≤
      2 * v * ∫ x, g x ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) +
        4 * v ^ 2 * ∫ x, ∇ g x i ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) := by
  set γ := multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))
  have hxi : Differentiable ℝ fun x : EuclideanSpace ℝ ι ↦ x i - θ i :=
    ((contDiff_piLp_apply 2).differentiable one_ne_zero).sub_const _
  have hxg : MemLp (fun x ↦ (x i - θ i) * g x) 2 γ :=
    (hxi.continuous.mul hg.continuous).memLp_of_hasCompactSupport hgc.mul_left
  have hg2 : MemLp g 2 γ := hg.continuous.memLp_of_hasCompactSupport hgc
  have hcross : Integrable (fun x ↦ (x i - θ i) * g x * ∇ g x i) γ := hxg.integrable_mul hD
  -- The derivative of `(xᵢ - θᵢ) g²` in the direction `eᵢ`.
  have hderiv (x : EuclideanSpace ℝ ι) :
      fderiv ℝ (fun y ↦ (y i - θ i) * g y ^ 2) x (EuclideanSpace.single i 1) =
        g x ^ 2 + 2 * ((x i - θ i) * g x * ∇ g x i) := by
    have hx : fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ y i - θ i) x
        (EuclideanSpace.single i 1) = 1 := by
      rw [fderiv_sub_const, ← gradient_apply_eq_fderiv_apply_single, gradient_euclideanSpace_apply]
      simp
    rw [fderiv_fun_mul (hxi x) ((hg x).fun_pow 2), fderiv_fun_pow 2 (hg x)]
    simp only [add_apply, smul_apply, smul_eq_mul, hx, gradient_apply_eq_fderiv_apply_single]
    ring
  have hstein := integral_sub_mul_eq_mul_integral_fderiv_multivariateGaussian hv (θ := θ)
    (f := fun y ↦ (y i - θ i) * g y ^ 2) (hxi.fun_mul (hg.fun_pow 2)) i
    ((hxg.integrable_sq).congr (.of_forall fun x ↦ by simp; ring))
    ((hg2.integrable_sq.add (hcross.const_mul 2)).congr (.of_forall fun x ↦ (hderiv x).symm))
  have hleft : ∫ x, ((x i - θ i) * g x) ^ 2 ∂γ =
      v * ∫ x, (g x ^ 2 + 2 * ((x i - θ i) * g x * ∇ g x i)) ∂γ := by
    simp_rw [← hderiv]
    rw [← hstein]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp
    ring
  -- Young's inequality.
  have h₁ : Integrable (fun x ↦ v * g x ^ 2) γ := hg2.integrable_sq.const_mul v
  have h₂ : Integrable (fun x ↦ 1 / 2 * ((x i - θ i) * g x) ^ 2) γ := hxg.integrable_sq.const_mul _
  have h₁₂ : Integrable (fun x ↦ v * g x ^ 2 + 1 / 2 * ((x i - θ i) * g x) ^ 2) γ := h₁.add h₂
  have h₃ : Integrable (fun x ↦ 2 * v ^ 2 * ∇ g x i ^ 2) γ := hD.integrable_sq.const_mul _
  have hle : v * ∫ x, (g x ^ 2 + 2 * ((x i - θ i) * g x * ∇ g x i)) ∂γ ≤
      ∫ x, (v * g x ^ 2 + 1 / 2 * ((x i - θ i) * g x) ^ 2 + 2 * v ^ 2 * ∇ g x i ^ 2) ∂γ := by
    rw [← integral_const_mul]
    refine integral_mono ((hg2.integrable_sq.add (hcross.const_mul 2)).const_mul v)
      (h₁₂.add h₃) fun x ↦ ?_
    dsimp only
    linarith [sq_nonneg ((x i - θ i) * g x - 2 * v * ∇ g x i)]
  have hsplit : ∫ x, (v * g x ^ 2 + 1 / 2 * ((x i - θ i) * g x) ^ 2 + 2 * v ^ 2 * ∇ g x i ^ 2) ∂γ =
      v * ∫ x, g x ^ 2 ∂γ + 1 / 2 * ∫ x, ((x i - θ i) * g x) ^ 2 ∂γ +
        2 * v ^ 2 * ∫ x, ∇ g x i ^ 2 ∂γ := by
    rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul, integral_const_mul,
      integral_const_mul]
  linarith

/-- The inequality for a function with compact support. -/
private theorem integral_norm_sub_mul_sq_le_of_hasCompactSupport (hv : 0 ≤ v)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Differentiable ℝ g) (hgc : HasCompactSupport g)
    (hD : MemLp (∇ g) 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, (‖x - θ‖ * g x) ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) ≤
      2 * v * Fintype.card ι * ∫ x, g x ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) +
        4 * v ^ 2 * ∫ x, ‖∇ g x‖ ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) := by
  have hDi (i : ι) := hD.eval_piLp i
  have hxg (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ (x i - θ i) * g x) 2
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))) :=
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ ι ↦ x i - θ i).mul
      hg.continuous).memLp_of_hasCompactSupport hgc.mul_left
  simp_rw [mul_pow, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Finset.sum_mul, ← mul_pow]
  rw [integral_finsetSum _ fun i _ ↦ (hxg i).integrable_sq,
    integral_finsetSum _ fun i _ ↦ (hDi i).integrable_sq]
  refine (Finset.sum_le_sum fun i _ ↦ integral_apply_sub_mul_sq_le hv hg hgc i (hDi i)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Both conclusions for `v ≥ 0` and `f` square-integrable, by cutting `f` off. -/
private theorem integrable_and_integral_norm_sub_mul_sq_le (hv : 0 ≤ v)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hf2 : MemLp f 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))))
    (hD : MemLp (∇ f) 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :
    Integrable (fun x ↦ (‖x - θ‖ * f x) ^ 2) (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))) ∧
      ∫ x, (‖x - θ‖ * f x) ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) ≤
        2 * v * Fintype.card ι * ∫ x, f x ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) +
          4 * v ^ 2 * ∫ x, ‖∇ f x‖ ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) := by
  set γ := multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))
  obtain ⟨g, hg, hle, hev, hDg, -, hlimD⟩ :=
    exists_differentiable_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub ENNReal.ofNat_ne_top hf
      hf2 (memLp_gradient_iff.1 hD)
  replace hlimD := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (memLp_gradient_iff.1 hD)
    hDg hlimD
  simp_rw [← norm_gradient_eq_norm_fderiv] at hlimD
  have hbound (n) : ∫ x, (‖x - θ‖ * g n x) ^ 2 ∂γ ≤
      2 * v * Fintype.card ι * ∫ x, f x ^ 2 ∂γ + 4 * v ^ 2 * ∫ x, ‖∇ (g n) x‖ ^ 2 ∂γ := by
    refine (integral_norm_sub_mul_sq_le_of_hasCompactSupport hv (hg n).1 (hg n).2
      (memLp_gradient_iff.2 (hDg n))).trans ?_
    gcongr 2 * v * _ * ?_ + _
    exact integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _) hf2.integrable_sq
      (.of_forall fun x ↦ sq_le_sq.2 (hle n x))
  have hint (n) : Integrable (fun x ↦ (‖x - θ‖ * g n x) ^ 2) γ :=
    (((continuous_norm.comp (continuous_sub_right θ)).mul
      (hg n).1.continuous).memLp_of_hasCompactSupport (hg n).2.mul_left).integrable_sq
  have hlim (x) : Tendsto (fun n ↦ (‖x - θ‖ * g n x) ^ 2) atTop (𝓝 ((‖x - θ‖ * f x) ^ 2)) :=
    ((hev x).const_mul _).pow 2
  -- Fatou's lemma, with every bound larger than the limit of the bounds for `g n`.
  have hfreq {ε : ℝ} (hε : 0 < ε) := ((((hlimD.const_mul (4 * v ^ 2)).const_add
    (2 * v * Fintype.card ι * ∫ x, f x ^ 2 ∂γ)).eventually_le_const
      (lt_add_of_pos_right _ hε)).mono fun n h ↦ (hbound n).trans h).frequently
  have hnonneg : ∀ᶠ n in atTop, 0 ≤ᵐ[γ] fun x ↦ (‖x - θ‖ * g n x) ^ 2 :=
    .of_forall fun n ↦ .of_forall fun x ↦ sq_nonneg _
  exact ⟨integrable_of_tendsto_of_integral_le (.of_forall hint) hnonneg (.of_forall hlim)
    (hfreq one_pos), le_of_forall_pos_le_add fun ε hε ↦ integral_le_of_tendsto_of_integral_le
      (.of_forall hint) hnonneg (.of_forall hlim) (hfreq hε)⟩

/-- For `v < 0` the matrix `v I` is not a covariance matrix, and Mathlib's `N(θ, v I)` is the Dirac
mass at `θ`. -/
private theorem ae_eq_of_neg (hv : v < 0) :
    ∀ᵐ x ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)), x = θ := by
  rw [← neg_neg v, neg_smul,
    multivariateGaussian_neg_right θ (Matrix.PosSemidef.one.smul (neg_nonneg.2 hv.le))]
  simp [ae_dirac_eq]

/-- A bound for `∫ h²` when `h` is bounded, by the size of `h` on a ball whose radius `R` depends on
`v` and the dimension only, and by the energy of `h`. -/
private theorem integral_sq_le_of_bounded (hv : 0 ≤ v) {h : EuclideanSpace ℝ ι → ℝ}
    (hh : Differentiable ℝ h) (hhb : MemLp h 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))))
    (hD : MemLp (∇ h) 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) {M : ℝ}
    (hM : ∀ x ∈ Metric.closedBall θ (4 * v * Fintype.card ι + 1), h x ^ 2 ≤ M) :
    ∫ x, h x ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) ≤
      2 * M + 8 * v ^ 2 * ∫ x, ‖∇ h x‖ ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) := by
  set γ := multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))
  set R : ℝ := 4 * v * Fintype.card ι + 1
  have hR1 : 1 ≤ R := by linarith [show 0 ≤ 4 * v * Fintype.card ι by positivity]
  obtain ⟨hint, hle⟩ := integrable_and_integral_norm_sub_mul_sq_le hv hh hhb hD
  have hM0 : 0 ≤ M := (sq_nonneg _).trans (hM θ (Metric.mem_closedBall_self (by linarith)))
  -- Outside the ball, `h²` is at most `R⁻¹ (‖x - θ‖ h)²`.
  have hpt (x : EuclideanSpace ℝ ι) : R * h x ^ 2 ≤ R * M + (‖x - θ‖ * h x) ^ 2 := by
    rcases le_or_gt ‖x - θ‖ R with hx | hx
    · have := mul_le_mul_of_nonneg_left (hM x (mem_closedBall_iff_norm.2 hx)) (by linarith : 0 ≤ R)
      linarith [sq_nonneg (‖x - θ‖ * h x)]
    · rw [mul_pow]
      have : R * h x ^ 2 ≤ ‖x - θ‖ ^ 2 * h x ^ 2 := by
        gcongr
        nlinarith
      linarith [mul_nonneg (by linarith : 0 ≤ R) hM0]
  have hI := integral_mono (hhb.integrable_sq.const_mul R)
    ((integrable_const (R * M)).add hint) hpt
  simp only [Pi.add_apply] at hI
  rw [integral_const_mul, integral_add (integrable_const _) hint, integral_const, probReal_univ,
    one_smul] at hI
  have hI0 : 0 ≤ ∫ x, h x ^ 2 ∂γ := integral_nonneg fun x ↦ sq_nonneg _
  have hE0 : 0 ≤ 4 * v ^ 2 * ∫ x, ‖∇ h x‖ ^ 2 ∂γ :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ sq_nonneg _)
  -- `2 v d ≤ R / 2`, so the weighted estimate absorbs half of `∫ h²`; then divide by `R ≥ 1`.
  have h₁ : R * ∫ x, h x ^ 2 ∂γ ≤ R * (2 * M + 2 * (4 * v ^ 2 * ∫ x, ‖∇ h x‖ ^ 2 ∂γ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hR1 hE0]
  linarith [le_of_mul_le_mul_left h₁ (by linarith)]

/-- **Functions with a square-integrable gradient are square-integrable for a Gaussian law.** Let
`f` be differentiable. If `∇ f` is square-integrable for `N(θ, v I)`, then so is `f`. For `v < 0`
the law is the Dirac mass at `θ`. -/
theorem memLp_of_memLp_gradient_multivariateGaussian {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f)
    (hD : MemLp (∇ f) 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :
    MemLp f 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))) := by
  rcases lt_or_ge v 0 with hv | hv
  · exact (memLp_const (f θ)).ae_eq ((ae_eq_of_neg hv).mono fun x hx ↦ by rw [hx])
  set γ := multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))
  -- Smooth truncations `Φ n ∘ f` of the values of `f`.
  obtain ⟨Φ, C, hΦ, hΦc, hΦle, hΦD, hΦlim⟩ :=
    exists_seq_contDiff_hasCompactSupport_eventuallyEq_id ℝ
  have hΦd (n) : Differentiable ℝ (Φ n) := (hΦ n).differentiable (by simp)
  have hd (n) : Differentiable ℝ fun x ↦ Φ n (f x) := (hΦd n).comp hf
  have hL (n) : MemLp (fun x ↦ Φ n (f x)) 2 γ := by
    obtain ⟨B, hB⟩ := (hΦc n).exists_bound_of_continuous (hΦ n).continuous
    exact .of_bound (hd n).continuous.aestronglyMeasurable B (.of_forall fun x ↦ hB _)
  have hgrad (n x) : ‖∇ (fun x ↦ Φ n (f x)) x‖ ≤ C * ‖∇ f x‖ := by
    rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv,
      fderiv_fun_comp x (hΦd n _) (hf x)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hΦD n _)
  have hDn (n) : MemLp (∇ fun x ↦ Φ n (f x)) 2 γ :=
    (hD.norm.const_mul C).mono' (measurable_gradient _).aestronglyMeasurable
      (.of_forall (hgrad n))
  obtain ⟨M, hM⟩ := (isCompact_closedBall θ (4 * v * Fintype.card ι + 1)).bddAbove_image
    (hf.continuous.pow 2).continuousOn
  have hbound (n) : ∫ x, Φ n (f x) ^ 2 ∂γ ≤ 2 * M + 8 * v ^ 2 * ∫ x, (C * ‖∇ f x‖) ^ 2 ∂γ := by
    refine (integral_sq_le_of_bounded hv (hd n) (hL n) (hDn n) (M := M) fun x hx ↦
      (sq_le_sq.2 (hΦle n (f x))).trans (hM (Set.mem_image_of_mem _ hx))).trans ?_
    gcongr 2 * M + 8 * v ^ 2 * ?_
    exact integral_mono (hDn n).norm.integrable_sq (hD.norm.const_mul C).integrable_sq fun x ↦
      pow_le_pow_left₀ (norm_nonneg _) (hgrad n x) 2
  exact (memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).2 <|
    integrable_of_tendsto_of_integral_le (.of_forall fun n ↦ (hL n).integrable_sq)
      (.of_forall fun n ↦ .of_forall fun x ↦ sq_nonneg _)
      (.of_forall fun x ↦ tendsto_const_nhds.congr'
        ((hΦlim (f x)).mono fun n h ↦ by simp only [h.eq_of_nhds, id]))
      (Frequently.of_forall hbound)

/-- **The weight `‖x - θ‖` in `L²` of a Gaussian law.** Let `γ = N(θ, v I)`, `v ≥ 0`, in dimension
`d`. If `f` is differentiable, and `∇ f` is square-integrable, then
`∫ (‖x - θ‖ f)² dγ ≤ 2 v d ∫ f² dγ + 4 v² ∫ ‖∇ f‖² dγ`. The integrands on both sides are integrable
by `TauCeti.Probability.memLp_norm_sub_mul_multivariateGaussian` and
`TauCeti.Probability.memLp_of_memLp_gradient_multivariateGaussian`. -/
theorem integral_norm_sub_mul_sq_le_multivariateGaussian (hv : 0 ≤ v)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hD : MemLp (∇ f) 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :
    ∫ x, (‖x - θ‖ * f x) ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) ≤
      2 * v * Fintype.card ι * ∫ x, f x ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) +
        4 * v ^ 2 * ∫ x, ‖∇ f x‖ ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) :=
  (integrable_and_integral_norm_sub_mul_sq_le hv hf
    (memLp_of_memLp_gradient_multivariateGaussian hf hD) hD).2

/-- If `f` is differentiable, and `∇ f` is square-integrable for `N(θ, v I)`, then so is
`‖x - θ‖ f`. For `v < 0` the law is the Dirac mass at `θ`. -/
theorem memLp_norm_sub_mul_multivariateGaussian {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ f)
    (hD : MemLp (∇ f) 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :
    MemLp (fun x ↦ ‖x - θ‖ * f x) 2 (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))) := by
  rcases lt_or_ge v 0 with hv | hv
  · refine MemLp.zero.ae_eq ?_
    filter_upwards [ae_eq_of_neg hv] with x hx
    simp [hx]
  · exact (memLp_two_iff_integrable_sq
      ((continuous_norm.comp (continuous_sub_right θ)).mul hf.continuous).aestronglyMeasurable).2
        (integrable_and_integral_norm_sub_mul_sq_le hv hf
          (memLp_of_memLp_gradient_multivariateGaussian hf hD) hD).1

/-- Let `γ = N(θ, v I)`, and let `f (x, w)` be differentiable in `w` for almost every `x`. If `f`
and its gradient in `w` are square-integrable for the product measure `μ.prod γ`, then so is
`‖w - θ‖ f (x, w)`. -/
theorem memLp_norm_snd_sub_mul_prod_multivariateGaussian {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X × EuclideanSpace ℝ ι → ℝ}
    (hf : ∀ᵐ x ∂μ, Differentiable ℝ fun w ↦ f (x, w))
    (hf2 : MemLp f 2 (μ.prod (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))))
    (hD : MemLp (fun z ↦ ∇ (fun w ↦ f (z.1, w)) z.2) 2
      (μ.prod (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))))) :
    MemLp (fun z ↦ ‖z.2 - θ‖ * f z) 2
      (μ.prod (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) := by
  rcases lt_or_ge v 0 with hv | hv
  · refine MemLp.zero.ae_eq ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_eq_of_neg hv)] with z hz
    simp [hz]
  have hm : AEStronglyMeasurable (fun z : X × EuclideanSpace ℝ ι ↦ ‖z.2 - θ‖ * f z)
      (μ.prod (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)))) :=
    (measurable_snd.sub_const θ).norm.aestronglyMeasurable.mul hf2.aestronglyMeasurable
  have hfi := hf2.integrable_sq
  have hDi := hD.norm.integrable_sq
  -- Almost every section satisfies the hypotheses, and the bound is integrable in `x`.
  have hsec : ∀ᵐ x ∂μ, Integrable (fun w ↦ (‖w - θ‖ * f (x, w)) ^ 2)
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))) ∧
      ∫ w, (‖w - θ‖ * f (x, w)) ^ 2 ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) ≤
        2 * v * Fintype.card ι * ∫ w, f (x, w) ^ 2
            ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) +
          4 * v ^ 2 * ∫ w, ‖∇ (fun w ↦ f (x, w)) w‖ ^ 2
            ∂multivariateGaussian θ (v • (1 : Matrix ι ι ℝ)) := by
    filter_upwards [hf, hf2.ae_memLp_prod_right, hD.ae_memLp_prod_right] with x hx h₁ h₂
    exact integrable_and_integral_norm_sub_mul_sq_le hv hx h₁ h₂
  refine (memLp_two_iff_integrable_sq hm).2 ((integrable_prod_iff (hm.pow 2)).2
    ⟨hsec.mono fun x hx ↦ hx.1, ?_⟩)
  refine ((hfi.integral_prod_left.const_mul (2 * v * Fintype.card ι)).add
    (hDi.integral_prod_left.const_mul (4 * v ^ 2))).mono'
      (hm.pow 2).norm.integral_prod_right' (hsec.mono fun x hx ↦ ?_)
  simp only [Pi.pow_apply, norm_pow, Real.norm_eq_abs, sq_abs]
  rw [abs_of_nonneg (integral_nonneg fun w ↦ sq_nonneg _)]
  exact hx.2

end TauCeti.Probability
