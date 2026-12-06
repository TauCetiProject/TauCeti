/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ScoreBasedDiffusion.FokkerPlanck
public import TauCeti.Probability.ScoreBasedDiffusion.TwoTimeLaw
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Probability.Distributions.Gaussian.HeatKernel

/-!
# Reverse-time generator of Gaussian noising paths

For a noising path `(c, s)` and drift and diffusion coefficients `a` and `G`, the reverse-time
generator acting on a smooth test function `f` at level `(c, s)` is
`(reverseGenerator μ₀ c s a G f)(x) = ⟪-a • x + G • ∇ log p(x), ∇ f(x)⟫ + (G / 2) Δ f(x)`,
where `p = smoothedDensity μ₀ c s`.

Differentiating `u ↦ ∫ f(z₁) g(z₂) d(twoTimeLaw μ₀ (c u) (s u) c₂ s₂)(z)` at time `r` where `c` and
`s` are differentiable with `c r ≠ 0`, `s r ≠ 0`, and nondegenerate transition kernel
`(c₂ / c r)^2 (s r)^2 < s₂^2` yields `-∫ (reverseGenerator μ₀ (c r) (s r) a G f)(z₁) g(z₂)`
against the two-time law, where `a = c' / c r` and `G = 2 (s r * s' - (s r)^2 c' / c r)`.
Specializing `g = 1` gives the weak reverse-time Fokker–Planck equation for the single-time
marginals, and reversing the time parameter yields the pointwise reverse-time PDE
`∂_t q = -div(q (-a y + G ∇ log q)) + (G / 2) Δ q`.

## Main definitions

* `TauCeti.Probability.reverseGenerator`: the generator of the reverse-time diffusion.

## Main results

* `TauCeti.Probability.hasDerivAt_integral_twoTimeLaw`: the time derivative of expectations of
  `f(X_u) g(X₂)` under the two-time law is minus the expectation of
  `(reverseGenerator f)(X_r) g(X₂)`.
* `TauCeti.Probability.hasDerivAt_integral_bind_gaussianKernel`: the weak reverse-time
  Fokker–Planck equation for the one-time law `μ₀.bind (gaussianKernel (c u) (s u ^ 2))`.
* `TauCeti.Probability.hasDerivAt_smoothedDensity_path_reverse`: the pointwise reverse-time
  Fokker–Planck equation in divergence form for `t ↦ smoothedDensity μ₀ (c (T - t)) (s (T - t)) y`.

## References

* Y. Song, J. Sohl-Dickstein, D. P. Kingma, A. Kumar, S. Ermon and B. Poole, *Score-based
  generative modeling through stochastic differential equations*, ICLR 2021, equation (6).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap Metric Real TauCeti
open scoped Laplacian Gradient RealInnerProductSpace Topology ContDiff Convolution

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Reverse generator -/

/-- The generator of the reverse-time diffusion at level `(c, s)` with linear coefficient `a`
and squared diffusion coefficient `G`:
`reverseGenerator μ₀ c s a G f x = ⟪(-a) • x + G • noisyScore μ₀ c s x, ∇ f x⟫ + (G / 2) Δ f x`. -/
def reverseGenerator (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s a G : ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪(-a) • x + G • noisyScore μ₀ c s x, ∇ f x⟫_ℝ + (G / 2) * Δ f x

theorem reverseGenerator_def (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s a G : ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    reverseGenerator μ₀ c s a G f x =
      ⟪(-a) • x + G • noisyScore μ₀ c s x, ∇ f x⟫_ℝ + (G / 2) * Δ f x :=
  (rfl)

@[simp]
theorem reverseGenerator_const (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s a G b : ℝ)
    (x : EuclideanSpace ℝ ι) :
    reverseGenerator μ₀ c s a G (fun _ ↦ b) x = 0 := by
  simp [reverseGenerator, gradient, laplacian_const]

@[simp]
theorem reverseGenerator_zero (c s a G : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    reverseGenerator (0 : Measure (EuclideanSpace ℝ ι)) c s a G f x =
      ⟪(-a) • x, ∇ f x⟫_ℝ + (G / 2) * Δ f x := by
  simp [reverseGenerator, noisyScore_zero]

/-- For a finite data measure and a `C²` test function `f`, the reverse generator applied to `f`
is continuous. -/
theorem continuous_reverseGenerator {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    (c s a G : ℝ) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (reverseGenerator μ₀ c s a G f) := by
  have hgrad : Continuous (∇ f) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hf.continuous_fderiv two_ne_zero)
  by_cases hs : s = 0
  · subst hs
    have h0 : reverseGenerator μ₀ c 0 a G f =
        fun x ↦ ⟪(-a) • x, ∇ f x⟫_ℝ + (G / 2) * Δ f x := by
      funext x; simp [reverseGenerator, noisyScore_zero_noise]
    rw [h0]
    exact ((continuous_id.const_smul (-a)).inner hgrad).add
      (hf.continuous_laplacian.const_mul (G / 2))
  by_cases hμ : μ₀ = 0
  · subst hμ
    have h0 : reverseGenerator (0 : Measure (EuclideanSpace ℝ ι)) c s a G f =
        fun x ↦ ⟪(-a) • x, ∇ f x⟫_ℝ + (G / 2) * Δ f x :=
      funext (reverseGenerator_zero c s a G f)
    rw [h0]
    exact ((continuous_id.const_smul (-a)).inner hgrad).add
      (hf.continuous_laplacian.const_mul (G / 2))
  · have : NeZero μ₀ := ⟨hμ⟩
    have hscore : Continuous (noisyScore μ₀ c s) :=
      continuous_iff_continuousAt.2 fun y ↦ (hasFDerivAt_noisyScore (μ₀ := μ₀) hs y).continuousAt
    exact (((continuous_id.const_smul (-a)).add (hscore.const_smul G)).inner hgrad).add
      (hf.continuous_laplacian.const_mul (G / 2))

/-- If `f` has compact support, then `reverseGenerator μ₀ c s a G f` has compact support contained
in `tsupport f`. -/
theorem hasCompactSupport_reverseGenerator (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s a G : ℝ)
    {f : EuclideanSpace ℝ ι → ℝ} (hfc : HasCompactSupport f) :
    HasCompactSupport (reverseGenerator μ₀ c s a G f) := by
  refine HasCompactSupport.of_support_subset_isCompact hfc.isCompact fun x hx ↦ ?_
  by_contra hx'
  apply hx
  simp [reverseGenerator, gradient, fderiv_of_notMem_tsupport ℝ hx',
    TauCeti.laplacian_of_notMem_tsupport hx']

/-! ### Smoothed density times score -/

private theorem smoothedDensity_smul_noisyScore {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] {c s : ℝ} (hs : s ≠ 0) (x : EuclideanSpace ℝ ι) :
    smoothedDensity μ₀ c s x • noisyScore μ₀ c s x = ∇ (smoothedDensity μ₀ c s) x := by
  by_cases hμ : μ₀ = 0
  · subst hμ
    simp [smoothedDensity_zero, noisyScore_zero, gradient]
  · have : NeZero μ₀ := ⟨hμ⟩
    rw [noisyScore_eq_inv_smul_gradient hs, smul_smul,
      mul_inv_cancel₀ (smoothedDensity_pos hs x).ne', one_smul]

/-! ### Conditional expectation at the second level -/

private def levelTransVar (c₂ s₂ : ℝ) (q : ℝ × ℝ) : ℝ :=
  s₂ ^ 2 - (c₂ / q.1) ^ 2 * q.2 ^ 2

private def backwardExp (c₂ s₂ : ℝ) (g : EuclideanSpace ℝ ι → ℝ) (q : ℝ × ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (heatKernel (levelTransVar c₂ s₂ q / 2) ⋆ g) ((c₂ / q.1) • x)

private theorem backwardExp_eq_integral_gaussianKernel {c₂ s₂ : ℝ}
    (g : EuclideanSpace ℝ ι → ℝ) {q : ℝ × ℝ} (hv : 0 < levelTransVar c₂ s₂ q)
    (x : EuclideanSpace ℝ ι) :
    backwardExp c₂ s₂ g q x =
      ∫ y, g y ∂(gaussianKernel (c₂ / q.1) (levelTransVar c₂ s₂ q) x) := by
  rw [gaussianKernel_apply, integral_multivariateGaussian_smul_one_eq_heatKernel_convolution hv]
  rfl

omit [DecidableEq ι] in
private theorem hasFDerivAt_backwardExp_space {c₂ s₂ M : ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) {q : ℝ × ℝ} (hv : 0 < levelTransVar c₂ s₂ q)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (backwardExp c₂ s₂ g q)
      ((c₂ / q.1) • fderiv ℝ (heatKernel (levelTransVar c₂ s₂ q / 2) ⋆ g) ((c₂ / q.1) • x)) x := by
  have hd : HasFDerivAt (heatKernel (levelTransVar c₂ s₂ q / 2) ⋆ g)
      (fderiv ℝ (heatKernel (levelTransVar c₂ s₂ q / 2) ⋆ g) ((c₂ / q.1) • x))
      ((c₂ / q.1) • x) :=
    ((contDiff_heatKernel_convolution (half_pos hv) hM).differentiable (by simp)
      ((c₂ / q.1) • x)).hasFDerivAt
  have hsc : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ (c₂ / q.1) • z)
      ((c₂ / q.1) • ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).const_smul (c₂ / q.1)
  refine (hd.comp x hsc).congr_fderiv ?_
  ext v
  simp

omit [DecidableEq ι] in
private theorem laplacian_backwardExp (c₂ s₂ : ℝ) (g : EuclideanSpace ℝ ι → ℝ) (q : ℝ × ℝ)
    (x : EuclideanSpace ℝ ι) :
    Δ (backwardExp c₂ s₂ g q) x =
      (c₂ / q.1) ^ 2 * Δ (heatKernel (levelTransVar c₂ s₂ q / 2) ⋆ g) ((c₂ / q.1) • x) :=
  congrFun (TauCeti.laplacian_comp_smul_right (c₂ / q.1)
    (heatKernel (levelTransVar c₂ s₂ q / 2) ⋆ g)) x

omit [DecidableEq ι] in
private theorem contDiff_backwardExp {c₂ s₂ M : ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) {q : ℝ × ℝ} (hv : 0 < levelTransVar c₂ s₂ q) :
    ContDiff ℝ ∞ (backwardExp c₂ s₂ g q) :=
  (contDiff_heatKernel_convolution (half_pos hv) hM).comp (contDiff_id.const_smul (c₂ / q.1))

omit [DecidableEq ι] in
private theorem hasFDerivAt_div_fst (c₂ : ℝ) {q : ℝ × ℝ} (hc : q.1 ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ c₂ / p.1)
      (-(c₂ / q.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
  have hinv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1⁻¹)
      (-(q.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    refine ((hasDerivAt_inv hc).comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dc, ds⟩
    simp [mul_comm]
  have hcm := hinv.const_mul c₂
  have heq : (fun p : ℝ × ℝ ↦ c₂ / p.1) = fun p : ℝ × ℝ ↦ c₂ * p.1⁻¹ :=
    funext fun p ↦ div_eq_mul_inv c₂ p.1
  rw [heq]
  refine hcm.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dc, ds⟩
  simp [div_eq_mul_inv]
  ring

omit [DecidableEq ι] in
private theorem hasFDerivAt_levelTransVar (c₂ s₂ : ℝ) {q : ℝ × ℝ} (hc : q.1 ≠ 0) :
    HasFDerivAt (levelTransVar c₂ s₂)
      ((2 * (c₂ / q.1) ^ 2 * q.2 ^ 2 / q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-2 * (c₂ / q.1) ^ 2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hsq1 := (hasFDerivAt_div_fst c₂ hc).pow 2
  have hsq2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2)
      ((2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    refine ((hasFDerivAt_snd (𝕜 := ℝ)).pow 2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dc, ds⟩
    simp [mul_comm]
  refine ((hasFDerivAt_const (s₂ ^ 2) q).sub (hsq1.mul hsq2)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dc, ds⟩
  simp only [zero_sub, neg_apply, add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul,
    nsmul_eq_mul, Nat.reduceSub, pow_one]
  field_simp [hc]
  ring

omit [DecidableEq ι] in
private theorem hasFDerivAt_backwardExp {c₂ s₂ M : ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) {q : ℝ × ℝ} (hc : q.1 ≠ 0) (hv : 0 < levelTransVar c₂ s₂ q)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun q' : ℝ × ℝ ↦ backwardExp c₂ s₂ g q' x)
      (((q.2 ^ 2 / q.1) * Δ (backwardExp c₂ s₂ g q) x -
          (1 / q.1) * ⟪x, ∇ (backwardExp c₂ s₂ g q) x⟫_ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-q.2 * Δ (backwardExp c₂ s₂ g q) x) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have ht : HasFDerivAt (fun q' : ℝ × ℝ ↦ levelTransVar c₂ s₂ q' / 2)
      (((c₂ / q.1) ^ 2 * q.2 ^ 2 / q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(c₂ / q.1) ^ 2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have ht1 := (hasFDerivAt_levelTransVar c₂ s₂ hc).const_mul (2⁻¹ : ℝ)
    have heq : (fun q' : ℝ × ℝ ↦ levelTransVar c₂ s₂ q' / 2) =
        fun q' : ℝ × ℝ ↦ (2⁻¹ : ℝ) * levelTransVar c₂ s₂ q' :=
      funext fun q' ↦ div_eq_inv_mul _ _
    rw [heq]
    refine ht1.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dc, ds⟩
    simp only [smul_apply, add_apply, coe_fst', coe_snd', smul_eq_mul]
    ring
  have hx : HasFDerivAt (fun q' : ℝ × ℝ ↦ (c₂ / q'.1) • x)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((-(c₂ / q.1 ^ 2)) • x)) q := by
    refine ((hasFDerivAt_div_fst c₂ hc).smul_const x).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dc, ds⟩
    simp [smul_smul]
    ring_nf
  have hcomp := (hasFDerivAt_heatKernel_convolution_uncurry (half_pos hv) hM ((c₂ / q.1) • x)).comp
    q (ht.prodMk hx)
  refine hcomp.congr_fderiv ?_
  have hinner : ⟪x, ∇ (backwardExp c₂ s₂ g q) x⟫_ℝ =
      (c₂ / q.1) * fderiv ℝ (heatKernel (levelTransVar c₂ s₂ q / 2) ⋆ g) ((c₂ / q.1) • x) x := by
    rw [real_inner_comm, inner_gradient_left, (hasFDerivAt_backwardExp_space hM hv x).fderiv]
    simp [smul_eq_mul]
  apply ContinuousLinearMap.ext
  rintro ⟨dc, ds⟩
  simp only [comp_apply, ContinuousLinearMap.prod_apply, add_apply, smulRight_apply, coe_fst',
    coe_snd', smul_apply, smul_eq_mul, map_smul, laplacian_backwardExp, hinner]
  field_simp
  ring

/-! ### Uniform bounds on compact neighborhoods -/

omit [DecidableEq ι] in
private theorem exists_norm_iteratedFDeriv_heatKernel_le_Ioc {t₀ : ℝ} (ht₀ : 0 < t₀) (m : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ t, t₀ / 2 < t → t ≤ 2 * t₀ →
      ∀ z : EuclideanSpace ℝ ι, ‖iteratedFDeriv ℝ m (heatKernel t) z‖ ≤ B := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := EuclideanSpace ℝ ι) m
  set B := C * (t₀ / 2) ^ (-(m : ℝ) / 2) * (4 * π * t₀) ^ (-(Fintype.card ι : ℝ) / 2)
  refine ⟨B, by positivity, fun t ht1 _ z ↦ ?_⟩
  have htp : 0 < t := by linarith
  have hm0 : -(m : ℝ) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg m)) (by positivity)
  have hp1 : t ^ (-(m : ℝ) / 2) ≤ (t₀ / 2) ^ (-(m : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (half_pos ht₀) ht1.le hm0
  have hK : heatKernel (2 * t) z ≤ (4 * π * t₀) ^ (-(Fintype.card ι : ℝ) / 2) := by
    refine (heatKernel_le (by positivity) z).trans ?_
    simpa only [finrank_euclideanSpace] using Real.rpow_le_rpow_of_nonpos (by positivity)
      (by nlinarith [pi_pos, ht1]) (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (Nat.cast_nonneg _)) (by positivity))
  calc ‖iteratedFDeriv ℝ m (heatKernel t) z‖
      ≤ C * t ^ (-(m : ℝ) / 2) * heatKernel (2 * t) z := hC t htp z
    _ ≤ C * (t₀ / 2) ^ (-(m : ℝ) / 2) * (4 * π * t₀) ^ (-(Fintype.card ι : ℝ) / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp1 hC₀.le) hK
          (heatKernel_pos (by positivity) z).le (by positivity)

omit [DecidableEq ι] in
private theorem exists_integral_norm_iteratedFDeriv_heatKernel_le_Ioc {t₀ : ℝ} (ht₀ : 0 < t₀)
    (m : ℕ) :
    ∃ I, 0 ≤ I ∧ ∀ t, t₀ / 2 < t → t ≤ 2 * t₀ →
      ∫ z : EuclideanSpace ℝ ι, ‖iteratedFDeriv ℝ m (heatKernel t) z‖ ≤ I := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := EuclideanSpace ℝ ι) m
  set d : ℝ := (Fintype.card ι : ℝ)
  set I := C * (t₀ / 2) ^ (-(m : ℝ) / 2) * 4 ^ (d / 2)
  refine ⟨I, by positivity, fun t ht1 ht2 ↦ ?_⟩
  have htp : 0 < t := by linarith
  have hm0 : -(m : ℝ) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg m)) (by positivity)
  have hp1 : t ^ (-(m : ℝ) / 2) ≤ (t₀ / 2) ^ (-(m : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (half_pos ht₀) ht1.le hm0
  have hint : ∀ z : EuclideanSpace ℝ ι,
      ‖iteratedFDeriv ℝ m (heatKernel t) z‖ ≤ I * heatKernel (4 * t₀) z := fun z ↦ by
    have hK : heatKernel (2 * t) z ≤ 4 ^ (d / 2) * heatKernel (4 * t₀) z := by
      refine (heatKernel_le_mul_heatKernel (s := 2 * t) (s' := 4 * t₀) (by positivity)
        (by linarith) z).trans ?_
      rw [finrank_euclideanSpace]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
        (heatKernel_pos (by positivity) z).le
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc ‖iteratedFDeriv ℝ m (heatKernel t) z‖
        ≤ C * t ^ (-(m : ℝ) / 2) * heatKernel (2 * t) z := hC t htp z
      _ ≤ C * (t₀ / 2) ^ (-(m : ℝ) / 2) * (4 ^ (d / 2) * heatKernel (4 * t₀) z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp1 hC₀.le) hK
            (heatKernel_pos (by positivity) z).le (by positivity)
      _ = I * heatKernel (4 * t₀) z := by ring
  calc ∫ z : EuclideanSpace ℝ ι, ‖iteratedFDeriv ℝ m (heatKernel t) z‖
      ≤ ∫ z : EuclideanSpace ℝ ι, I * heatKernel (4 * t₀) z :=
        integral_mono (integrable_iteratedFDeriv_heatKernel htp m).norm
          ((integrable_heatKernel (by positivity)).const_mul I) hint
    _ = I := by rw [integral_const_mul, integral_heatKernel (by positivity), mul_one]

private theorem exists_bound_smoothedDensity_Ioc (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ₀] {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    ∃ Cp Cgrad Clap, 0 ≤ Cp ∧ 0 ≤ Cgrad ∧ 0 ≤ Clap ∧
      ∀ {c s : ℝ}, (s₀ ^ 2 / 2) / 2 < s ^ 2 / 2 → s ^ 2 / 2 ≤ 2 * (s₀ ^ 2 / 2) →
        ∀ x : EuclideanSpace ℝ ι,
          |smoothedDensity μ₀ c s x| ≤ Cp ∧
          ‖∇ (smoothedDensity μ₀ c s) x‖ ≤ Cgrad ∧
          |Δ (smoothedDensity μ₀ c s) x| ≤ Clap := by
  have ht₀ : 0 < s₀ ^ 2 / 2 := by positivity
  obtain ⟨B₁, hB₁, h1⟩ := exists_norm_iteratedFDeriv_heatKernel_le_Ioc (ι := ι) ht₀ 1
  obtain ⟨B₂, hB₂, h2⟩ := exists_norm_iteratedFDeriv_heatKernel_le_Ioc (ι := ι) ht₀ 2
  set M₀ := μ₀.real Set.univ
  set B₀ := (4 * π * (s₀ ^ 2 / 4)) ^ (-(Fintype.card ι : ℝ) / 2)
  set d := (Fintype.card ι : ℝ)
  refine ⟨B₀ * M₀, B₁ * M₀, d * B₂ * M₀, by positivity, by positivity, by positivity,
    fun {c s} hs1 hs2 x ↦ ?_⟩
  have hsp : s ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hs1; linarith
  have htv : 0 < s ^ 2 / 2 := by positivity
  have hp : |smoothedDensity μ₀ c s x| ≤ B₀ * M₀ := by
    rw [smoothedDensity_eq_integral_heatKernel hsp, abs_of_nonneg (integral_nonneg fun _ ↦
      (heatKernel_pos htv _).le)]
    calc ∫ z, heatKernel (s ^ 2 / 2) (x - c • z) ∂μ₀
        ≤ ∫ _, B₀ ∂μ₀ := integral_mono (integrable_heatKernel_comp htv (by fun_prop))
            (integrable_const B₀) fun z ↦ (heatKernel_le htv _).trans (by
              simpa only [finrank_euclideanSpace] using
                Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos, hs1])
                  (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _))
                    (by positivity)))
      _ = B₀ * M₀ := by simp [M₀, mul_comm]
  have hg : ‖∇ (smoothedDensity μ₀ c s) x‖ ≤ B₁ * M₀ := by
    rw [gradient, LinearIsometryEquiv.norm_map, fderiv_smoothedDensity hsp]
    simpa [M₀, mul_comm] using norm_integral_le_of_norm_le_const (μ := μ₀) (.of_forall fun z ↦ by
      simpa only [norm_iteratedFDeriv_one] using h1 (s ^ 2 / 2) hs1 hs2 (x - c • z))
  have hΔ : |Δ (smoothedDensity μ₀ c s) x| ≤ d * B₂ * M₀ := by
    rw [laplacian_smoothedDensity hsp, ← Real.norm_eq_abs]
    have hpt : ∀ z : EuclideanSpace ℝ ι,
        ‖Δ (heatKernel (s ^ 2 / 2) : EuclideanSpace ℝ ι → ℝ) (x - c • z)‖ ≤ d * B₂ := fun z ↦ by
      refine (norm_laplacian_le_norm_iteratedFDeriv_two _ _).trans ?_
      rw [finrank_euclideanSpace]
      exact mul_le_mul_of_nonneg_left (h2 (s ^ 2 / 2) hs1 hs2 (x - c • z)) (by positivity)
    simpa [M₀, mul_comm] using norm_integral_le_of_norm_le_const (μ := μ₀) (.of_forall hpt)
  exact ⟨hp, hg, hΔ⟩

omit [DecidableEq ι] in
private theorem exists_bound_backwardExp_Ioc {c₂ s₂ M : ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) {v₀ : ℝ} (hv₀ : 0 < v₀) (M₁ : ℝ) (hM₁ : 0 ≤ M₁) :
    ∃ Cg Cl, 0 ≤ Cg ∧ 0 ≤ Cl ∧ ∀ {c s : ℝ}, |c₂ / c| ≤ M₁ →
      (v₀ / 2) / 2 < (s₂ ^ 2 - (c₂ / c) ^ 2 * s ^ 2) / 2 →
      (s₂ ^ 2 - (c₂ / c) ^ 2 * s ^ 2) / 2 ≤ 2 * (v₀ / 2) →
      ∀ x : EuclideanSpace ℝ ι,
        |backwardExp c₂ s₂ g (c, s) x| ≤ M ∧
        ‖∇ (backwardExp c₂ s₂ g (c, s)) x‖ ≤ Cg ∧
        |Δ (backwardExp c₂ s₂ g (c, s)) x| ≤ Cl := by
  have ht₀ : 0 < v₀ / 2 := half_pos hv₀
  obtain ⟨I₁, hI₁, h1⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le_Ioc (ι := ι) ht₀ 1
  obtain ⟨I₂, hI₂, h2⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le_Ioc (ι := ι) ht₀ 2
  have hM0 : 0 ≤ M := hM.exists.elim fun y hy ↦ (norm_nonneg _).trans hy
  set d := (Fintype.card ι : ℝ)
  refine ⟨M₁ * (I₁ * M), M₁ ^ 2 * (d * (I₂ * M)), by positivity, by positivity,
    fun {c s} hc hv1 hv2 x ↦ ?_⟩
  set q := (c, s)
  have hvp : 0 < levelTransVar c₂ s₂ q := by
    have : 0 < levelTransVar c₂ s₂ q / 2 := by dsimp [levelTransVar, q]; linarith
    linarith
  have hh : |backwardExp c₂ s₂ g q x| ≤ M := by
    rw [← Real.norm_eq_abs, backwardExp]
    exact norm_heatKernel_convolution_le (half_pos hvp) hM _
  have hgrad : ‖∇ (backwardExp c₂ s₂ g q) x‖ ≤ M₁ * (I₁ * M) := by
    rw [gradient, LinearIsometryEquiv.norm_map, (hasFDerivAt_backwardExp_space hM hvp x).fderiv,
      norm_smul, Real.norm_eq_abs]
    have hD : ‖fderiv ℝ (heatKernel (levelTransVar c₂ s₂ q / 2) ⋆ g) ((c₂ / c) • x)‖ ≤ I₁ * M := by
      rw [← norm_iteratedFDeriv_one]
      refine (norm_iteratedFDeriv_heatKernel_convolution_le (half_pos hvp) hM 1 _).trans ?_
      exact mul_le_mul_of_nonneg_right (h1 _ hv1 hv2) hM0
    exact mul_le_mul hc hD (norm_nonneg _) hM₁
  have hΔ : |Δ (backwardExp c₂ s₂ g q) x| ≤ M₁ ^ 2 * (d * (I₂ * M)) := by
    rw [← Real.norm_eq_abs, laplacian_backwardExp, Real.norm_eq_abs, abs_mul, abs_sq]
    have hL : |Δ (heatKernel (levelTransVar c₂ s₂ q / 2) ⋆ g) ((c₂ / c) • x)| ≤ d * (I₂ * M) := by
      rw [← Real.norm_eq_abs]
      refine (norm_laplacian_le_norm_iteratedFDeriv_two _ _).trans ?_
      rw [finrank_euclideanSpace]
      exact mul_le_mul_of_nonneg_left
        ((norm_iteratedFDeriv_heatKernel_convolution_le (half_pos hvp) hM 2 _).trans
          (mul_le_mul_of_nonneg_right (h2 _ hv1 hv2) hM0)) (by positivity)
    have hsq : (c₂ / q.1) ^ 2 ≤ M₁ ^ 2 := by
      calc (c₂ / q.1) ^ 2 = |c₂ / c| ^ 2 := (sq_abs _).symm
        _ ≤ M₁ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
    exact mul_le_mul hsq hL (abs_nonneg _) (sq_nonneg M₁)
  exact ⟨hh, hgrad, hΔ⟩

private def integrandLevel (μ₀ : Measure (EuclideanSpace ℝ ι)) (c₂ s₂ : ℝ)
    (f g : EuclideanSpace ℝ ι → ℝ) (q : ℝ × ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  f x * smoothedDensity μ₀ q.1 q.2 x * backwardExp c₂ s₂ g q x

private def integrandLevelDeriv (μ₀ : Measure (EuclideanSpace ℝ ι)) (c₂ s₂ : ℝ)
    (f g : EuclideanSpace ℝ ι → ℝ) (q : ℝ × ℝ) (x : EuclideanSpace ℝ ι) : (ℝ × ℝ) →L[ℝ] ℝ :=
  let p := smoothedDensity μ₀ q.1 q.2 x
  let h := backwardExp c₂ s₂ g q x
  let Dp : (ℝ × ℝ) →L[ℝ] ℝ :=
    (-(1 / q.1) * (Fintype.card ι * p + ⟪x, ∇ (smoothedDensity μ₀ q.1 q.2) x⟫_ℝ) -
      (q.2 ^ 2 / q.1) * Δ (smoothedDensity μ₀ q.1 q.2) x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (q.2 * Δ (smoothedDensity μ₀ q.1 q.2) x) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let Dh : (ℝ × ℝ) →L[ℝ] ℝ :=
    ((q.2 ^ 2 / q.1) * Δ (backwardExp c₂ s₂ g q) x -
      (1 / q.1) * ⟪x, ∇ (backwardExp c₂ s₂ g q) x⟫_ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-q.2 * Δ (backwardExp c₂ s₂ g q) x) • ContinuousLinearMap.snd ℝ ℝ ℝ
  f x • (h • Dp + p • Dh)

private theorem hasFDerivAt_integrandLevel {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c₂ s₂ M : ℝ} {f g : EuclideanSpace ℝ ι → ℝ} (hM : ∀ᵐ y, ‖g y‖ ≤ M)
    {q : ℝ × ℝ} (hc : q.1 ≠ 0) (hs : q.2 ≠ 0) (hv : 0 < levelTransVar c₂ s₂ q)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun q' : ℝ × ℝ ↦ integrandLevel μ₀ c₂ s₂ f g q' x)
      (integrandLevelDeriv μ₀ c₂ s₂ f g q x) q := by
  have hm := ((hasFDerivAt_smoothedDensity_level (μ₀ := μ₀) hc hs x).fun_mul
    (hasFDerivAt_backwardExp hM hc hv x)).const_mul (f x)
  have heq : (fun q' : ℝ × ℝ ↦ integrandLevel μ₀ c₂ s₂ f g q' x) =
      fun q' : ℝ × ℝ ↦ f x * (smoothedDensity μ₀ q'.1 q'.2 x * backwardExp c₂ s₂ g q' x) := by
    ext q'
    simp [integrandLevel, mul_assoc]
  rw [heq]
  refine hm.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dc, ds⟩
  dsimp only [integrandLevelDeriv]
  simp only [add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul]
  ring

omit [DecidableEq ι] in
private theorem exists_nhds_level_Ioc (c₂ s₂ : ℝ) {q₀ : ℝ × ℝ} (hc₀ : q₀.1 ≠ 0)
    (hs₀ : q₀.2 ≠ 0) (hv₀ : 0 < levelTransVar c₂ s₂ q₀) :
    ∃ U ∈ nhds q₀, ∀ q ∈ U,
      (|q₀.1| / 2 < |q.1| ∧ |q.1| ≤ 2 * |q₀.1|) ∧
      ((q₀.2 ^ 2 / 2) / 2 < q.2 ^ 2 / 2 ∧ q.2 ^ 2 / 2 ≤ 2 * (q₀.2 ^ 2 / 2)) ∧
      ((levelTransVar c₂ s₂ q₀ / 2) / 2 < levelTransVar c₂ s₂ q / 2 ∧
        levelTransVar c₂ s₂ q / 2 ≤ 2 * (levelTransVar c₂ s₂ q₀ / 2)) := by
  set v₀ := levelTransVar c₂ s₂ q₀
  have hv₀' : 0 < v₀ := hv₀
  have hs1 : ContinuousAt (fun q : ℝ × ℝ ↦ q.1) q₀ := continuousAt_fst
  have hs2 : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 ^ 2 / 2) q₀ :=
    (continuousAt_snd.pow 2).div_const 2
  have hsv : ContinuousAt (fun q : ℝ × ℝ ↦ levelTransVar c₂ s₂ q / 2) q₀ :=
    (continuousAt_const.sub (((continuousAt_const.div hs1 hc₀).pow 2).mul
      (continuousAt_snd.pow 2))).div_const 2
  have h1 : ∀ᶠ q in nhds q₀, |q₀.1| / 2 < |q.1| ∧ |q.1| ≤ 2 * |q₀.1| :=
    (hs1.norm.eventually (Ioo_mem_nhds (half_lt_self (abs_pos.2 hc₀))
      (by simp only [Real.norm_eq_abs]; linarith [abs_pos.2 hc₀]))).mono fun q hq ↦ ⟨hq.1, hq.2.le⟩
  have h2 : ∀ᶠ q in nhds q₀,
      (q₀.2 ^ 2 / 2) / 2 < q.2 ^ 2 / 2 ∧ q.2 ^ 2 / 2 ≤ 2 * (q₀.2 ^ 2 / 2) :=
    (hs2.eventually (Ioo_mem_nhds (half_lt_self (by positivity))
      (by linarith [sq_pos_of_ne_zero hs₀]))).mono fun q hq ↦ ⟨hq.1, hq.2.le⟩
  have h3 : ∀ᶠ q in nhds q₀,
      (v₀ / 2) / 2 < levelTransVar c₂ s₂ q / 2 ∧ levelTransVar c₂ s₂ q / 2 ≤ 2 * (v₀ / 2) :=
    (hsv.eventually (Ioo_mem_nhds (half_lt_self (half_pos hv₀'))
      (by linarith [hv₀']))).mono fun q hq ↦ ⟨hq.1, hq.2.le⟩
  exact ⟨_, (h1.and h2).and h3, fun _ hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩⟩

private theorem norm_smul_fst_add_smul_snd_le (a b : ℝ) :
    ‖a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |a| + |b| := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)).trans_eq (Real.norm_eq_abs a))
  · exact (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans_eq (Real.norm_eq_abs b))

private theorem norm_integrandLevelDeriv_le_of_bounds
    {μ₀ : Measure (EuclideanSpace ℝ ι)} {c₂ s₂ : ℝ} {f g : EuclideanSpace ℝ ι → ℝ}
    {q : ℝ × ℝ} {x : EuclideanSpace ℝ ι}
    {Mf' R cInv sAbs Cp Cgrad Clap M Cg Cl : ℝ}
    (hMf' : |f x| ≤ Mf') (hR : ‖x‖ ≤ R) (hcInv : |1 / q.1| ≤ cInv) (hsAbs : |q.2| ≤ sAbs)
    (hp1 : |smoothedDensity μ₀ q.1 q.2 x| ≤ Cp)
    (hp2 : ‖∇ (smoothedDensity μ₀ q.1 q.2) x‖ ≤ Cgrad)
    (hp3 : |Δ (smoothedDensity μ₀ q.1 q.2) x| ≤ Clap)
    (hh1 : |backwardExp c₂ s₂ g q x| ≤ M)
    (hh2 : ‖∇ (backwardExp c₂ s₂ g q) x‖ ≤ Cg)
    (hh3 : |Δ (backwardExp c₂ s₂ g q) x| ≤ Cl)
    (hcInv0 : 0 ≤ cInv) (hsAbs0 : 0 ≤ sAbs) (hR0 : 0 ≤ R) (hM0 : 0 ≤ M)
    (hMf0 : 0 ≤ Mf') (hCp0 : 0 ≤ Cp) :
    ‖integrandLevelDeriv μ₀ c₂ s₂ f g q x‖ ≤
      Mf' * (M * (cInv * (Fintype.card ι * Cp + R * Cgrad) + sAbs ^ 2 * cInv * Clap +
        sAbs * Clap) + Cp * (sAbs ^ 2 * cInv * Cl + cInv * (R * Cg) + sAbs * Cl)) := by
  have hn1 : ‖x‖ * ‖∇ (smoothedDensity μ₀ q.1 q.2) x‖ ≤ R * Cgrad :=
    mul_le_mul hR hp2 (norm_nonneg _) hR0
  have hn2 : ‖x‖ * ‖∇ (backwardExp c₂ s₂ g q) x‖ ≤ R * Cg :=
    mul_le_mul hR hh2 (norm_nonneg _) hR0
  have hDpa : |-(1 / q.1) * (Fintype.card ι * smoothedDensity μ₀ q.1 q.2 x +
        ⟪x, ∇ (smoothedDensity μ₀ q.1 q.2) x⟫_ℝ) -
      (q.2 ^ 2 / q.1) * Δ (smoothedDensity μ₀ q.1 q.2) x| ≤
      cInv * (Fintype.card ι * Cp + R * Cgrad) + sAbs ^ 2 * cInv * Clap := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg]
      exact mul_le_mul hcInv ((abs_add_le _ _).trans (add_le_add
        (by simpa [abs_mul] using mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg _))
        ((abs_real_inner_le_norm _ _).trans hn1))) (abs_nonneg _) hcInv0
    · rw [abs_mul, div_eq_mul_one_div, abs_mul, abs_pow]
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsAbs 2) hcInv
        (abs_nonneg _) (by positivity)) hp3 (abs_nonneg _) (by positivity)
  have hDha : |(q.2 ^ 2 / q.1) * Δ (backwardExp c₂ s₂ g q) x -
      (1 / q.1) * ⟪x, ∇ (backwardExp c₂ s₂ g q) x⟫_ℝ| ≤
      sAbs ^ 2 * cInv * Cl + cInv * (R * Cg) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, div_eq_mul_one_div, abs_mul, abs_pow]
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsAbs 2) hcInv
        (abs_nonneg _) (by positivity)) hh3 (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hcInv ((abs_real_inner_le_norm _ _).trans hn2) (abs_nonneg _) hcInv0
  have hDpb : |q.2 * Δ (smoothedDensity μ₀ q.1 q.2) x| ≤ sAbs * Clap := by
    rw [abs_mul]; exact mul_le_mul hsAbs hp3 (abs_nonneg _) hsAbs0
  have hDhb : |-q.2 * Δ (backwardExp c₂ s₂ g q) x| ≤ sAbs * Cl := by
    rw [abs_mul, abs_neg]; exact mul_le_mul hsAbs hh3 (abs_nonneg _) hsAbs0
  have hDp := (norm_smul_fst_add_smul_snd_le _ _).trans (add_le_add hDpa hDpb)
  have hDh := (norm_smul_fst_add_smul_snd_le _ _).trans (add_le_add hDha hDhb)
  dsimp only [integrandLevelDeriv]
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul hMf' ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hMf0
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hh1 hDp (norm_nonneg _) hM0
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hp1 hDh (norm_nonneg _) hCp0

private theorem exists_bound_integrandLevelDeriv {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] {c₂ s₂ M : ℝ} {f g : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hM : ∀ᵐ y, ‖g y‖ ≤ M) {q₀ : ℝ × ℝ} (hc₀ : q₀.1 ≠ 0)
    (hs₀ : q₀.2 ≠ 0) (hv₀ : 0 < levelTransVar c₂ s₂ q₀) :
    ∃ s ∈ nhds q₀, ∃ B : ℝ, 0 ≤ B ∧
      (∀ q ∈ s, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ 0 < levelTransVar c₂ s₂ q) ∧
      ∀ q ∈ s, ∀ x, ‖integrandLevelDeriv μ₀ c₂ s₂ f g q x‖ ≤
        (tsupport f).indicator (fun _ ↦ B) x := by
  obtain ⟨Rf, hRf⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ ι)
  obtain ⟨Mf, hMf⟩ := hfc.exists_bound_of_continuous hf
  set Mf' := max Mf 0
  set R := max Rf 0
  have hM0 : 0 ≤ M := hM.exists.elim fun y hy ↦ (norm_nonneg _).trans hy
  obtain ⟨Cp, Cgrad, Clap, hCp0, _, _, hpB⟩ := exists_bound_smoothedDensity_Ioc μ₀ hs₀
  obtain ⟨Cg, Cl, _, _, hhB⟩ :=
    exists_bound_backwardExp_Ioc hM hv₀ (2 * |c₂| / |q₀.1|) (by positivity)
  obtain ⟨U, hU, hUq⟩ := exists_nhds_level_Ioc c₂ s₂ hc₀ hs₀ hv₀
  set cInv := 2 / |q₀.1|
  set sAbs := 2 * |q₀.2|
  set B := Mf' * (M * (cInv * (Fintype.card ι * Cp + R * Cgrad) + sAbs ^ 2 * cInv * Clap +
    sAbs * Clap) + Cp * (sAbs ^ 2 * cInv * Cl + cInv * (R * Cg) + sAbs * Cl))
  refine ⟨U, hU, B, by positivity, fun q hq ↦ ?_, fun q hq x ↦ ?_⟩
  · rcases hUq q hq with ⟨h1, h2, h3⟩
    have hc : q.1 ≠ 0 := abs_pos.1 (by linarith [abs_pos.2 hc₀, h1.1])
    have hs : q.2 ≠ 0 := fun h ↦ by
      rw [h, zero_pow two_ne_zero] at h2; linarith [sq_pos_of_ne_zero hs₀]
    exact ⟨hc, hs, by linarith [h3.1]⟩
  · by_cases hx : x ∈ tsupport f
    · rcases hUq q hq with ⟨h1, h2, h3⟩
      have hq1_inv : |1 / q.1| ≤ cInv := by
        rw [one_div, abs_inv]
        have hqpos : 0 < |q.1| := lt_trans (half_pos (abs_pos.2 hc₀)) h1.1
        exact ((inv_le_inv₀ hqpos (half_pos (abs_pos.2 hc₀))).2 h1.1.le).trans_eq (by simp [cInv])
      have hq2_abs : |q.2| ≤ sAbs := by
        have hsq : q.2 ^ 2 ≤ sAbs ^ 2 := by
          dsimp only [sAbs]
          nlinarith [h2.2, sq_abs q₀.2]
        simpa [abs_of_nonneg (by positivity : 0 ≤ sAbs)] using sq_le_sq.1 hsq
      have hmc : |c₂ / q.1| ≤ 2 * |c₂| / |q₀.1| := by
        rw [div_eq_mul_one_div, abs_mul]
        exact (mul_le_mul_of_nonneg_left hq1_inv (abs_nonneg c₂)).trans_eq (by simp [cInv]; ring)
      obtain ⟨hp1, hp2, hp3⟩ := hpB h2.1 h2.2 x
      obtain ⟨hh1, hh2, hh3⟩ := hhB hmc h3.1 h3.2 x
      rw [Set.indicator_of_mem hx]
      exact norm_integrandLevelDeriv_le_of_bounds ((hMf x).trans (le_max_left _ _))
        ((mem_closedBall_zero_iff.1 (hRf hx)).trans (le_max_left _ _)) hq1_inv hq2_abs
        hp1 hp2 hp3 hh1 hh2 hh3 (by positivity) (by positivity) (le_max_right _ _) hM0
        (le_max_right _ _) hCp0
    · simp [integrandLevelDeriv, image_eq_zero_of_notMem_tsupport hx, Set.indicator_of_notMem hx]

/-! ### Level differentiation and integration by parts -/

private theorem continuous_integrandLevelDeriv {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] {c₂ s₂ M : ℝ} {f g : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) {q : ℝ × ℝ} (hs : q.2 ≠ 0) (hv : 0 < levelTransVar c₂ s₂ q) :
    Continuous (integrandLevelDeriv μ₀ c₂ s₂ f g q) := by
  have hp : ContDiff ℝ ∞ (smoothedDensity μ₀ q.1 q.2) := contDiff_smoothedDensity hs
  have hh : ContDiff ℝ ∞ (backwardExp c₂ s₂ g q) := contDiff_backwardExp hM hv
  have hgp : Continuous (∇ (smoothedDensity μ₀ q.1 q.2)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hp.continuous_fderiv (by simp))
  have hgh : Continuous (∇ (backwardExp c₂ s₂ g q)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hh.continuous_fderiv (by simp))
  have hfst : Continuous fun _ : EuclideanSpace ℝ ι ↦ ContinuousLinearMap.fst ℝ ℝ ℝ :=
    continuous_const
  have hsnd : Continuous fun _ : EuclideanSpace ℝ ι ↦ ContinuousLinearMap.snd ℝ ℝ ℝ :=
    continuous_const
  have hpΔ : Continuous (Δ (smoothedDensity μ₀ q.1 q.2)) :=
    (hp.of_le (by simp)).continuous_laplacian
  have hhΔ : Continuous (Δ (backwardExp c₂ s₂ g q)) :=
    (hh.of_le (by simp)).continuous_laplacian
  have h1 : Continuous fun x ↦
      (-(1 / q.1) * (Fintype.card ι * smoothedDensity μ₀ q.1 q.2 x +
          ⟪x, ∇ (smoothedDensity μ₀ q.1 q.2) x⟫_ℝ) -
        (q.2 ^ 2 / q.1) * Δ (smoothedDensity μ₀ q.1 q.2) x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (q.2 * Δ (smoothedDensity μ₀ q.1 q.2) x) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ((((((hp.continuous.const_mul (Fintype.card ι : ℝ)).add
        (continuous_id.inner hgp)).const_mul (-(1 / q.1))).sub
        (hpΔ.const_mul (q.2 ^ 2 / q.1))).smul hfst).add
      ((hpΔ.const_mul q.2).smul hsnd))
  have h2 : Continuous fun x ↦
      ((q.2 ^ 2 / q.1) * Δ (backwardExp c₂ s₂ g q) x -
        (1 / q.1) * ⟪x, ∇ (backwardExp c₂ s₂ g q) x⟫_ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-q.2 * Δ (backwardExp c₂ s₂ g q) x) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ((((hhΔ.const_mul (q.2 ^ 2 / q.1)).sub
        ((continuous_id.inner hgh).const_mul (1 / q.1))).smul hfst).add
      ((hhΔ.const_mul (-q.2)).smul hsnd))
  exact hf.smul ((hh.continuous.smul h1).add (hp.continuous.smul h2))

private theorem hasFDerivAt_integral_level {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] {c₂ s₂ M : ℝ} {f g : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hM : ∀ᵐ y, ‖g y‖ ≤ M) {q₀ : ℝ × ℝ} (hc₀ : q₀.1 ≠ 0)
    (hs₀ : q₀.2 ≠ 0) (hv₀ : 0 < levelTransVar c₂ s₂ q₀) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ x, integrandLevel μ₀ c₂ s₂ f g q x)
      (∫ x, integrandLevelDeriv μ₀ c₂ s₂ f g q₀ x) q₀ := by
  obtain ⟨U, hU, B, _, hUq, hbound⟩ :=
    exists_bound_integrandLevelDeriv (μ₀ := μ₀) hf hfc hM hc₀ hs₀ hv₀
  have hFm : ∀ᶠ q in nhds q₀, AEStronglyMeasurable (integrandLevel μ₀ c₂ s₂ f g q) volume :=
    Filter.eventually_of_mem hU fun q hq ↦
      ((hf.mul (contDiff_smoothedDensity (hUq q hq).2.1).continuous).mul
        (contDiff_backwardExp hM (hUq q hq).2.2).continuous).aestronglyMeasurable
  have hFi : Integrable (integrandLevel μ₀ c₂ s₂ f g q₀) volume :=
    ((hf.mul (contDiff_smoothedDensity hs₀).continuous).mul
      (contDiff_backwardExp hM hv₀).continuous).integrable_of_hasCompactSupport
      hfc.mul_right.mul_right
  have hBi : Integrable ((tsupport f).indicator fun _ ↦ B) volume :=
    (integrableOn_const hfc.isCompact.measure_lt_top.ne).integrable_indicator
      hfc.isCompact.measurableSet
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hU hFm hFi
    (continuous_integrandLevelDeriv hf hM hs₀ hv₀).aestronglyMeasurable
    (.of_forall fun x q hq ↦ hbound q hq x) hBi
    (.of_forall fun x q hq ↦ hasFDerivAt_integrandLevel hM (hUq q hq).1 (hUq q hq).2.1
      (hUq q hq).2.2 x)

private theorem integrandLevelDeriv_apply_eq {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] {c₀ s₀ c₂ s₂ c' s' M : ℝ} (hs₀ : s₀ ≠ 0)
    (hv₀ : 0 < levelTransVar c₂ s₂ (c₀, s₀)) (f g : EuclideanSpace ℝ ι → ℝ)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : EuclideanSpace ℝ ι) :
    integrandLevelDeriv μ₀ c₂ s₂ f g (c₀, s₀) x (c', s') =
      (-(c' / c₀)) * (f x * (Module.finrank ℝ (EuclideanSpace ℝ ι) *
          (smoothedDensity μ₀ c₀ s₀ x * backwardExp c₂ s₂ g (c₀, s₀) x) +
        ⟪x, ∇ (fun y ↦ smoothedDensity μ₀ c₀ s₀ y * backwardExp c₂ s₂ g (c₀, s₀) y) x⟫_ℝ)) +
      (2 * (s₀ * s' - s₀ ^ 2 * c' / c₀) / 2) *
        (f x * (Δ (smoothedDensity μ₀ c₀ s₀) x * backwardExp c₂ s₂ g (c₀, s₀) x -
          smoothedDensity μ₀ c₀ s₀ x * Δ (backwardExp c₂ s₂ g (c₀, s₀)) x)) := by
  have hp : ContDiff ℝ ∞ (smoothedDensity μ₀ c₀ s₀) := contDiff_smoothedDensity hs₀
  have hh : ContDiff ℝ ∞ (backwardExp c₂ s₂ g (c₀, s₀)) := contDiff_backwardExp hM hv₀
  have hgd : HasFDerivAt (fun y ↦ smoothedDensity μ₀ c₀ s₀ y * backwardExp c₂ s₂ g (c₀, s₀) y)
      (backwardExp c₂ s₂ g (c₀, s₀) x • fderiv ℝ (smoothedDensity μ₀ c₀ s₀) x +
        smoothedDensity μ₀ c₀ s₀ x • fderiv ℝ (backwardExp c₂ s₂ g (c₀, s₀)) x) x := by
    simpa [add_comm] using
      (hp.differentiable (by simp) x).hasFDerivAt.fun_mul
        (hh.differentiable (by simp) x).hasFDerivAt
  have hgr : ⟪x, ∇ (fun y ↦ smoothedDensity μ₀ c₀ s₀ y * backwardExp c₂ s₂ g (c₀, s₀) y) x⟫_ℝ =
      backwardExp c₂ s₂ g (c₀, s₀) x * ⟪x, ∇ (smoothedDensity μ₀ c₀ s₀) x⟫_ℝ +
        smoothedDensity μ₀ c₀ s₀ x * ⟪x, ∇ (backwardExp c₂ s₂ g (c₀, s₀)) x⟫_ℝ := by
    rw [real_inner_comm, inner_gradient_left, hgd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left,
      real_inner_comm (∇ (smoothedDensity μ₀ c₀ s₀) x),
      real_inner_comm (∇ (backwardExp c₂ s₂ g (c₀, s₀)) x)]
  simp only [integrandLevelDeriv, smul_apply, add_apply, coe_fst', coe_snd',
    finrank_euclideanSpace, hgr]
  ring

private theorem integral_reverseGenerator_mul_eq
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c₀ s₀ a G : ℝ} (hs₀ : s₀ ≠ 0) {f h : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hh : Continuous h) :
    ∫ x, reverseGenerator μ₀ c₀ s₀ a G f x * h x * smoothedDensity μ₀ c₀ s₀ x =
      (-a) * (∫ x, ⟪x, ∇ f x⟫_ℝ * (smoothedDensity μ₀ c₀ s₀ x * h x)) +
        G * (∫ x, h x * ⟪∇ (smoothedDensity μ₀ c₀ s₀) x, ∇ f x⟫_ℝ) +
        (G / 2) * (∫ x, h x * smoothedDensity μ₀ c₀ s₀ x * Δ f x) := by
  set p := smoothedDensity μ₀ c₀ s₀
  have hp : ContDiff ℝ ∞ p := contDiff_smoothedDensity hs₀
  have hgf : Continuous (∇ f) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hf.continuous_fderiv two_ne_zero)
  have hsupp : HasCompactSupport (fun x ↦ ⟪x, ∇ f x⟫_ℝ * (p x * h x)) :=
    HasCompactSupport.of_support_subset_isCompact hfc.isCompact fun x hx ↦ by
      by_contra hx'; exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hx'])
  have hiA : Integrable (fun x ↦ ⟪x, ∇ f x⟫_ℝ * (p x * h x)) volume :=
    ((continuous_id.inner hgf).mul
      (hp.continuous.mul hh)).integrable_of_hasCompactSupport hsupp
  have hiB : Integrable (fun x ↦ h x * ⟪∇ p x, ∇ f x⟫_ℝ) volume :=
    (hh.mul (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (hp.continuous_fderiv (by simp))).inner hgf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hfc.isCompact fun x hx ↦ by
        by_contra hx'; exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hx']))
  have hiC : Integrable (fun x ↦ h x * p x * Δ f x) volume :=
    ((hh.mul hp.continuous).mul hf.continuous_laplacian).integrable_of_hasCompactSupport
      hfc.laplacian.mul_left
  have hrhs (x : EuclideanSpace ℝ ι) :
      reverseGenerator μ₀ c₀ s₀ a G f x * h x * p x =
        (-a) * (⟪x, ∇ f x⟫_ℝ * (p x * h x)) + G * (h x * ⟪∇ p x, ∇ f x⟫_ℝ) +
        (G / 2) * (h x * p x * Δ f x) := by
    have hsn : p x * ⟪noisyScore μ₀ c₀ s₀ x, ∇ f x⟫_ℝ = ⟪∇ p x, ∇ f x⟫_ℝ := by
      rw [← real_inner_smul_left, smoothedDensity_smul_noisyScore hs₀ x]
    simp only [reverseGenerator, inner_add_left, inner_smul_left]
    calc ((-a) * ⟪x, ∇ f x⟫_ℝ + G * ⟪noisyScore μ₀ c₀ s₀ x, ∇ f x⟫_ℝ + G / 2 * Δ f x) *
          h x * p x
        = (-a) * (⟪x, ∇ f x⟫_ℝ * (p x * h x)) +
            G * (h x * (p x * ⟪noisyScore μ₀ c₀ s₀ x, ∇ f x⟫_ℝ)) +
            G / 2 * (h x * p x * Δ f x) := by ring
      _ = _ := by rw [hsn]
  simp_rw [hrhs]
  have hiAB : Integrable (fun x ↦ (-a) * (⟪x, ∇ f x⟫_ℝ * (p x * h x)) +
      G * (h x * ⟪∇ p x, ∇ f x⟫_ℝ)) volume := (hiA.const_mul (-a)).add (hiB.const_mul G)
  rw [integral_add hiAB (hiC.const_mul (G / 2)),
    integral_add (hiA.const_mul (-a)) (hiB.const_mul G),
    integral_const_mul, integral_const_mul, integral_const_mul]

private theorem integral_timeDeriv_eq_neg_reverseGenerator
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c₀ s₀ c₂ s₂ c' s' M : ℝ} (hs₀ : s₀ ≠ 0) (hv₀ : 0 < levelTransVar c₂ s₂ (c₀, s₀))
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) :
    ∫ x, integrandLevelDeriv μ₀ c₂ s₂ f g (c₀, s₀) x (c', s') =
      -∫ x, reverseGenerator μ₀ c₀ s₀ (c' / c₀) (2 * (s₀ * s' - s₀ ^ 2 * c' / c₀)) f x *
        backwardExp c₂ s₂ g (c₀, s₀) x * smoothedDensity μ₀ c₀ s₀ x := by
  set p := smoothedDensity μ₀ c₀ s₀
  set h := backwardExp c₂ s₂ g (c₀, s₀)
  have hp : ContDiff ℝ ∞ p := contDiff_smoothedDensity hs₀
  have hh : ContDiff ℝ ∞ h := contDiff_backwardExp hM hv₀
  have h1 := integral_mul_finrank_add_inner_gradient (μ := volume) (f := f)
    (u := fun y ↦ p y * h y) (fun _ _ ↦ (hp.contDiffAt.mul hh.contDiffAt).of_le (by simp))
    (hf.of_le one_le_two) hfc
  have h2 := integral_mul_laplacian_sub_mul_laplacian (μ := volume) (f := f) (p := p) (h := h)
    (fun _ _ ↦ hp.contDiffAt.of_le (by simp)) (fun _ _ ↦ hh.contDiffAt.of_le (by simp)) hf hfc
  have hi1 : Integrable (fun x ↦ f x * (Module.finrank ℝ (EuclideanSpace ℝ ι) * (p x * h x) +
      ⟪x, ∇ (fun y ↦ p y * h y) x⟫_ℝ)) volume := by
    have hgu : Continuous (∇ (fun y ↦ p y * h y)) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp ((hp.mul hh).continuous_fderiv (by simp))
    exact (hf.continuous.mul ((continuous_const.mul (hp.continuous.mul hh.continuous)).add
      (continuous_id.inner hgu))).integrable_of_hasCompactSupport hfc.mul_right
  have hi2 : Integrable (fun x ↦ f x * (Δ p x * h x - p x * Δ h x)) volume :=
    ((hf.continuous.mul (((hp.of_le (by simp)).continuous_laplacian.mul hh.continuous).sub
      (hp.continuous.mul (hh.of_le (by simp)).continuous_laplacian)))
        |>.integrable_of_hasCompactSupport hfc.mul_right)
  simp_rw [integrandLevelDeriv_apply_eq hs₀ hv₀ f g hM]
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
    integral_const_mul, h1, h2, integral_reverseGenerator_mul_eq hs₀ hf hfc hh.continuous]
  ring

/-! ### Reverse-time Fokker–Planck equations -/

private theorem integrable_mul_twoTimeLaw_of_ae_norm_le
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c₁ s₁ c₂ s₂ M : ℝ} (hs₁ : s₁ ≠ 0) (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2)
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y, ‖g y‖ ≤ M) :
    Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f z.1 * g z.2)
      (twoTimeLaw μ₀ c₁ s₁ c₂ s₂) := by
  have hac := twoTimeLaw_absolutelyContinuous_volume (μ₀ := μ₀) hs₁ hv
  have hg' : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ g z.2)
      (twoTimeLaw μ₀ c₁ s₁ c₂ s₂) :=
    (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mono_ac hac
  have hMg : ∀ᵐ z ∂(twoTimeLaw μ₀ c₁ s₁ c₂ s₂), ‖g z.2‖ ≤ M :=
    hac (Measure.quasiMeasurePreserving_snd.ae hM)
  obtain ⟨Mf, hMf⟩ := hfc.exists_bound_of_continuous hf
  refine Integrable.mono' (integrable_const (max Mf 0 * max M 0))
    ((hf.comp continuous_fst).aestronglyMeasurable.mul hg') (hMg.mono fun z hz ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hMf z.1).trans (le_max_left _ _))
    (hz.trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)

private theorem integral_mul_twoTimeLaw_eq_integral_integrandLevel
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c₁ s₁ c₂ s₂ M : ℝ} (hs₁ : s₁ ≠ 0) (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2)
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y, ‖g y‖ ≤ M) :
    ∫ z, f z.1 * g z.2 ∂(twoTimeLaw μ₀ c₁ s₁ c₂ s₂) =
      ∫ x, integrandLevel μ₀ c₂ s₂ f g (c₁, s₁) x := by
  rw [integral_mul_twoTimeLaw hs₁
    (integrable_mul_twoTimeLaw_of_ae_norm_le hs₁ hv hf hfc hg hM)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hb : (∫ y, g y ∂(gaussianKernel (c₂ / c₁) (s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) x)) =
      backwardExp c₂ s₂ g (c₁, s₁) x :=
    (backwardExp_eq_integral_gaussianKernel g (q := (c₁, s₁)) (sub_pos.2 hv) x).symm
  rw [hb, integrandLevel]
  ring

private theorem volume_absolutelyContinuous_twoTimeLaw {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] [NeZero μ₀] {c₁ s₁ c₂ s₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2) :
    (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ≪
      twoTimeLaw μ₀ c₁ s₁ c₂ s₂ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [twoTimeLaw_def, Measure.compProd_apply hs,
    bind_gaussianKernel_eq_withDensity_smoothedDensity hs₁,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)] at hzero
  change ∀ᵐ x ∂(volume.withDensity fun y ↦ ENNReal.ofReal (smoothedDensity μ₀ c₁ s₁ y)),
    _ = 0 at hzero
  rw [ae_withDensity_iff (by fun_prop)] at hzero
  have hvpos : 0 < s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2 := sub_pos.2 hv
  have hslice : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ ι)), volume (Prod.mk x ⁻¹' s) = 0 := by
    refine hzero.mono fun x hx ↦ ?_
    have hkx := hx (ENNReal.ofReal_ne_zero_iff.2 (smoothedDensity_pos hs₁ x))
    rw [gaussianKernel_apply, multivariateGaussian_smul_one_eq_withDensity_sub hvpos,
      withDensity_apply_eq_zero (by fun_prop)] at hkx
    have hpos : {y : EuclideanSpace ℝ ι |
        0 < multivariateGaussianPDFReal 0 ((s₂ ^ 2 - (c₂ / c₁) ^ 2 * s₁ ^ 2) • 1)
          (y - (c₂ / c₁) • x)} = Set.univ :=
      Set.eq_univ_iff_forall.2 fun _ ↦
        multivariateGaussianPDFReal_pos (Matrix.PosDef.one.smul hvpos).det_pos _ _
    simpa [hpos] using hkx
  exact (Measure.measure_prod_null (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (ν := (volume : Measure (EuclideanSpace ℝ ι))) hs).2 hslice

private theorem integral_mul_twoTimeLaw_of_not_aestronglyMeasurable
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀] {c₁ s₁ c₂ s₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hv : (c₂ / c₁) ^ 2 * s₁ ^ 2 < s₂ ^ 2) {h g : EuclideanSpace ℝ ι → ℝ} (hh : Continuous h)
    (hg : ¬ AEStronglyMeasurable g volume) :
    ∫ z, h z.1 * g z.2 ∂(twoTimeLaw μ₀ c₁ s₁ c₂ s₂) = 0 := by
  by_cases hμ : μ₀ = 0
  · subst hμ; simp
  by_cases hh0 : ∀ x, h x = 0
  · simp [hh0]
  push Not at hh0
  obtain ⟨x₀, hx₀⟩ := hh0
  have : NeZero μ₀ := ⟨hμ⟩
  refine integral_undef fun hint ↦ ?_
  have hasm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ h z.1 * g z.2)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) :=
    hint.aestronglyMeasurable.mono_ac (volume_absolutelyContinuous_twoTimeLaw hs₁ hv)
  have hU0 : (volume : Measure (EuclideanSpace ℝ ι)) {x | h x ≠ 0} ≠ 0 :=
    (isOpen_ne.preimage hh).measure_ne_zero volume ⟨x₀, hx₀⟩
  have hex : ∃ x ∈ ({x | h x ≠ 0} : Set (EuclideanSpace ℝ ι)),
      AEStronglyMeasurable (fun y ↦ h x * g y) volume := by
    by_contra! hnot
    exact hU0 (measure_mono_null (fun _ hx ↦ hnot _ hx) (ae_iff.1 hasm.prodMk_left))
  obtain ⟨x, hxne, hxm⟩ := hex
  exact hg ((hxm.const_mul (h x)⁻¹).congr (.of_forall fun y ↦ by simp [inv_mul_cancel_left₀ hxne]))

private theorem hasDerivAt_integral_twoTimeLaw_aux
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c s : ℝ → ℝ} {c' s' r c₂ s₂ M : ℝ}
    (hc : HasDerivAt c c' r) (hs : HasDerivAt s s' r)
    (hcr : c r ≠ 0) (hsr : s r ≠ 0) (hv : (c₂ / c r) ^ 2 * s r ^ 2 < s₂ ^ 2)
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y, ‖g y‖ ≤ M) :
    HasDerivAt (fun u ↦ ∫ z, f z.1 * g z.2 ∂(twoTimeLaw μ₀ (c u) (s u) c₂ s₂))
      (-∫ z, reverseGenerator μ₀ (c r) (s r) (c' / c r) (2 * (s r * s' - s r ^ 2 * c' / c r))
        f z.1 * g z.2 ∂(twoTimeLaw μ₀ (c r) (s r) c₂ s₂)) r := by
  have hv₀ : 0 < levelTransVar c₂ s₂ (c r, s r) := sub_pos.2 hv
  have hF := (hasFDerivAt_integral_level (μ₀ := μ₀) (c₂ := c₂) (s₂ := s₂)
    hf.continuous hfc hM hcr hsr hv₀).comp_hasDerivAt r (hc.prodMk hs)
  have hderiv_eq : (∫ x, integrandLevelDeriv μ₀ c₂ s₂ f g (c r, s r) x) (c', s') =
      ∫ x, integrandLevelDeriv μ₀ c₂ s₂ f g (c r, s r) x (c', s') := by
    obtain ⟨U, hU, B, _, _, hbound⟩ :=
      exists_bound_integrandLevelDeriv (μ₀ := μ₀) hf.continuous hfc hM hcr hsr hv₀
    have hint : Integrable (fun x ↦ integrandLevelDeriv μ₀ c₂ s₂ f g (c r, s r) x) volume :=
      Integrable.mono' ((integrableOn_const hfc.isCompact.measure_lt_top.ne).integrable_indicator
          hfc.isCompact.measurableSet)
        (continuous_integrandLevelDeriv hf.continuous hM hsr hv₀).aestronglyMeasurable
        (.of_forall fun x ↦ hbound _ (mem_of_mem_nhds hU) x)
    exact ContinuousLinearMap.integral_apply hint (c', s')
  have heq : ∀ᶠ u in nhds r,
      ∫ z, f z.1 * g z.2 ∂(twoTimeLaw μ₀ (c u) (s u) c₂ s₂) =
        ∫ x, integrandLevel μ₀ c₂ s₂ f g (c u, s u) x := by
    have hsu : ∀ᶠ u in nhds r, s u ≠ 0 ∧ (c₂ / c u) ^ 2 * s u ^ 2 < s₂ ^ 2 :=
      (hs.continuousAt.eventually_ne hsr).and
        (((((continuousAt_const.div hc.continuousAt hcr).pow 2).mul
          (hs.continuousAt.pow 2))).eventually (Iio_mem_nhds hv))
    refine hsu.mono fun u ⟨hsu0, hvu⟩ ↦
      integral_mul_twoTimeLaw_eq_integral_integrandLevel hsu0 hvu hf.continuous hfc hg hM
  have hrhs : ∫ z, reverseGenerator μ₀ (c r) (s r) (c' / c r)
        (2 * (s r * s' - s r ^ 2 * c' / c r)) f z.1 * g z.2 ∂(twoTimeLaw μ₀ (c r) (s r) c₂ s₂) =
      ∫ x, reverseGenerator μ₀ (c r) (s r) (c' / c r)
        (2 * (s r * s' - s r ^ 2 * c' / c r)) f x *
        backwardExp c₂ s₂ g (c r, s r) x * smoothedDensity μ₀ (c r) (s r) x := by
    rw [integral_mul_twoTimeLaw_eq_integral_integrandLevel hsr hv
      (continuous_reverseGenerator (c r) (s r) _ _ hf)
      (hasCompactSupport_reverseGenerator _ _ _ _ _ hfc) hg hM]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp [integrandLevel]
    ring
  refine (hF.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hderiv_eq, integral_timeDeriv_eq_neg_reverseGenerator hsr hv₀ hf hfc hM, hrhs]

/-- **Generator of the reversed path under the two-time law.** Fix a second level `(c₂, s₂)` and
differentiable parameter paths `c, s : ℝ → ℝ` at `r` with `c r ≠ 0`, `s r ≠ 0`, and
`(c₂ / c r) ^ 2 * s r ^ 2 < s₂ ^ 2`. For any `C²` compactly supported `f` and almost everywhere
bounded `g`, the expectation `u ↦ ∫ f(z₁) g(z₂) d(twoTimeLaw μ₀ (c u) (s u) c₂ s₂)(z)` has
derivative at `r` equal to `-∫ (reverseGenerator μ₀ (c r) (s r) a G f)(z₁) g(z₂)` under the
two-time law at `r`, where `a = c' / c r` and `G = 2 * (s r * s' - s r ^ 2 * c' / c r)` (when `g`
is not strongly measurable, both sides vanish). -/
theorem hasDerivAt_integral_twoTimeLaw {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c s : ℝ → ℝ} {c' s' r c₂ s₂ M : ℝ}
    (hc : HasDerivAt c c' r) (hs : HasDerivAt s s' r)
    (hcr : c r ≠ 0) (hsr : s r ≠ 0) (hv : (c₂ / c r) ^ 2 * s r ^ 2 < s₂ ^ 2)
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) :
    HasDerivAt (fun u ↦ ∫ z, f z.1 * g z.2 ∂(twoTimeLaw μ₀ (c u) (s u) c₂ s₂))
      (-∫ z, reverseGenerator μ₀ (c r) (s r) (c' / c r) (2 * (s r * s' - s r ^ 2 * c' / c r))
        f z.1 * g z.2 ∂(twoTimeLaw μ₀ (c r) (s r) c₂ s₂)) r := by
  by_cases hg : AEStronglyMeasurable g volume
  · exact hasDerivAt_integral_twoTimeLaw_aux hc hs hcr hsr hv hf hfc hg hM
  · have heq : ∀ᶠ u in nhds r,
        ∫ z, f z.1 * g z.2 ∂(twoTimeLaw μ₀ (c u) (s u) c₂ s₂) = (0 : ℝ) := by
      have hsu : ∀ᶠ u in nhds r, s u ≠ 0 ∧ (c₂ / c u) ^ 2 * s u ^ 2 < s₂ ^ 2 :=
        (hs.continuousAt.eventually_ne hsr).and
          (((((continuousAt_const.div hc.continuousAt hcr).pow 2).mul
            (hs.continuousAt.pow 2))).eventually (Iio_mem_nhds hv))
      exact hsu.mono fun u ⟨hsu0, hvu⟩ ↦
        integral_mul_twoTimeLaw_of_not_aestronglyMeasurable hsu0 hvu hf.continuous hg
    have hrhs0 :
        ∫ z, reverseGenerator μ₀ (c r) (s r) (c' / c r) (2 * (s r * s' - s r ^ 2 * c' / c r))
          f z.1 * g z.2 ∂(twoTimeLaw μ₀ (c r) (s r) c₂ s₂) = 0 :=
      integral_mul_twoTimeLaw_of_not_aestronglyMeasurable hsr hv
        (continuous_reverseGenerator (c r) (s r) _ _ hf) hg
    rw [hrhs0, neg_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq heq

/-- **Weak reverse-time Fokker–Planck equation.** For any `C²` compactly supported `f` and
differentiable paths `c, s : ℝ → ℝ` at `r` with `c r ≠ 0` and `s r ≠ 0`,
`u ↦ ∫ f d(μ₀.bind (gaussianKernel (c u) (s u ^ 2)))` has derivative at `r` equal to
`-∫ reverseGenerator μ₀ (c r) (s r) a G f d(μ₀.bind (gaussianKernel (c r) (s r ^ 2)))`, where
`a = c' / c r` and `G = 2 * (s r * s' - s r ^ 2 * c' / c r)`. -/
theorem hasDerivAt_integral_bind_gaussianKernel
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c s : ℝ → ℝ} {c' s' r : ℝ}
    (hc : HasDerivAt c c' r) (hs : HasDerivAt s s' r) (hcr : c r ≠ 0) (hsr : s r ≠ 0)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    HasDerivAt (fun u ↦ ∫ x, f x ∂(μ₀.bind (gaussianKernel (c u) (s u ^ 2))))
      (-∫ x, reverseGenerator μ₀ (c r) (s r) (c' / c r)
        (2 * (s r * s' - s r ^ 2 * c' / c r)) f x
        ∂(μ₀.bind (gaussianKernel (c r) (s r ^ 2)))) r := by
  have h := hasDerivAt_integral_twoTimeLaw (μ₀ := μ₀) (c₂ := 0) (s₂ := 1) (M := 1)
    (g := fun _ ↦ (1 : ℝ)) hc hs hcr hsr (by norm_num) hf hfc (.of_forall fun _ ↦ by norm_num)
  have heq (u : ℝ) (hF : EuclideanSpace ℝ ι → ℝ) (hFc : Continuous hF) :
      ∫ z, hF z.1 * (1 : ℝ) ∂(twoTimeLaw μ₀ (c u) (s u) 0 1) =
        ∫ x, hF x ∂(μ₀.bind (gaussianKernel (c u) (s u ^ 2))) := by
    simp only [mul_one, ← fst_twoTimeLaw μ₀ (c u) (s u) 0 1, Measure.fst]
    exact (integral_map measurable_fst.aemeasurable hFc.aestronglyMeasurable).symm
  refine (h.congr_of_eventuallyEq (.of_forall fun u ↦ (heq u f hf.continuous).symm)).congr_deriv ?_
  rw [← heq r _ (continuous_reverseGenerator (c r) (s r) _ _ hf)]

omit [DecidableEq ι] in
private theorem hasFDerivAt_smul_gradient {p : EuclideanSpace ℝ ι → ℝ}
    (hp : ContDiff ℝ ∞ p) (G : ℝ) (y : EuclideanSpace ℝ ι) :
    ∃ L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
      HasFDerivAt (fun z ↦ G • ∇ p z) L y ∧
      ∀ v, L v = G • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
        (fderiv ℝ (fderiv ℝ p) y v) := by
  have hdp := ((hp.fderiv_right (m := 1) (by simp)).differentiable (by simp) y).hasFDerivAt
  exact ⟨_, (((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.hasFDerivAt.comp y
    hdp).const_smul G).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl), fun _ ↦ rfl⟩

private theorem trace_fderiv_reverseFlux {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] {c s : ℝ} (hs : s ≠ 0) (a G : ℝ) (y : EuclideanSpace ℝ ι) :
    LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (fderiv ℝ (fun z ↦ smoothedDensity μ₀ c s z •
          ((-a) • z + G • noisyScore μ₀ c s z)) y).toLinearMap =
      (-a) * (Fintype.card ι * smoothedDensity μ₀ c s y +
        ⟪y, ∇ (smoothedDensity μ₀ c s) y⟫_ℝ) +
        G * Δ (smoothedDensity μ₀ c s) y := by
  set p := smoothedDensity μ₀ c s
  have hp : ContDiff ℝ ∞ p := contDiff_smoothedDensity hs
  have hfl : (fun z ↦ p z • ((-a) • z + G • noisyScore μ₀ c s z)) =
      fun z ↦ (-a) • (p z • z) + G • ∇ p z := by
    funext z
    rw [smul_add, smul_smul, smul_smul, mul_comm (p z) (-a), ← smul_smul, mul_comm (p z) G,
      ← smul_smul, smoothedDensity_smul_noisyScore hs z]
  have hd1 : HasFDerivAt (fun z ↦ (-a) • (p z • z))
      ((-a) • (p y • ContinuousLinearMap.id ℝ _ + (fderiv ℝ p y).smulRight y)) y :=
    (((hp.differentiable (by simp) y).hasFDerivAt.smul (hasFDerivAt_id y)).congr_fderiv
      (by simp [add_comm])).const_smul (-a)
  obtain ⟨L, hd2, hL⟩ := hasFDerivAt_smul_gradient hp G y
  rw [hfl]
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι)
  rw [_root_.LinearMap.trace_eq_sum_inner _ b]
  have hΔ : Δ p y = ∑ i, fderiv ℝ (fderiv ℝ p) y (b i) (b i) := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis p b) y]
    simp [iteratedFDeriv_two_apply]
  have hgrad : ⟪y, ∇ p y⟫_ℝ = ∑ i, fderiv ℝ p y (b i) * ⟪b i, y⟫_ℝ := by
    rw [← b.sum_inner_mul_inner y (∇ p y)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (∇ p y), inner_gradient_left, real_inner_comm y (b i), mul_comm]
  have hterm (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι))) :
      ⟪b i, (fderiv ℝ (fun z ↦ (-a) • (p z • z) + G • ∇ p z) y).toLinearMap (b i)⟫_ℝ =
        (-a) * (p y + fderiv ℝ p y (b i) * ⟪b i, y⟫_ℝ) +
          G * fderiv ℝ (fderiv ℝ p) y (b i) (b i) := by
    change ⟪b i, fderiv ℝ (fun z ↦ (-a) • (p z • z) + G • ∇ p z) y (b i)⟫_ℝ = _
    have hdu : ⟪b i, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
        (fderiv ℝ (fderiv ℝ p) y (b i))⟫_ℝ = fderiv ℝ (fderiv ℝ p) y (b i) (b i) := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rw [fderiv_fun_add hd1.differentiableAt hd2.differentiableAt, add_apply, hd1.fderiv, hd2.fderiv,
      hL (b i), smul_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, smulRight_apply,
      inner_add_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one,
      hdu]
    simp
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← hΔ, ← hgrad, finrank_euclideanSpace]

/-- **Classical reverse-time Fokker–Planck equation in divergence form.** When `c` and `s` satisfy
the forward path hypotheses at `r := T - u`, the time-reversed density
`t ↦ smoothedDensity μ₀ (c (T - t)) (s (T - t)) y` satisfies at `u` the divergence-form PDE
`∂_t q = -∇·(q ((-a) y + G ∇ log q)) + (G / 2) Δ q`, where `a = c' / c r`,
`G = 2 * (s r * s' - s r ^ 2 * c' / c r)`, and the divergence is the trace of `fderiv`. -/
theorem hasDerivAt_smoothedDensity_path_reverse
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀]
    {c s : ℝ → ℝ} {c' s' T u : ℝ}
    (hc : HasDerivAt c c' (T - u)) (hs : HasDerivAt s s' (T - u))
    (hcr : c (T - u) ≠ 0) (hsr : s (T - u) ≠ 0) (y : EuclideanSpace ℝ ι) :
    HasDerivAt (fun t ↦ smoothedDensity μ₀ (c (T - t)) (s (T - t)) y)
      (-LinearMap.trace ℝ (EuclideanSpace ℝ ι)
          (fderiv ℝ (fun z ↦ smoothedDensity μ₀ (c (T - u)) (s (T - u)) z •
            ((-(c' / c (T - u))) • z +
              (2 * (s (T - u) * s' - s (T - u) ^ 2 * c' / c (T - u))) •
                noisyScore μ₀ (c (T - u)) (s (T - u)) z)) y).toLinearMap +
        ((2 * (s (T - u) * s' - s (T - u) ^ 2 * c' / c (T - u))) / 2) *
          Δ (smoothedDensity μ₀ (c (T - u)) (s (T - u))) y) u := by
  have hrev : HasDerivAt (fun t : ℝ ↦ T - t) (-1) u :=
    ((hasDerivAt_id u).const_sub T).congr_deriv (by ring)
  have hcomp := (hasDerivAt_smoothedDensity_path (μ₀ := μ₀) hc hs hcr hsr y).comp u hrev
  refine hcomp.congr_deriv ?_
  rw [trace_fderiv_reverseFlux hsr]
  ring

end TauCeti.Probability
