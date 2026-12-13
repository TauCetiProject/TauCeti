/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IntervalIntegral.Rotation
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# The Gaussian Stein factor

For a `C¹` function `g` on a finite-dimensional real inner product space `E` and `Y` a standard
Gaussian vector, the *Stein factor* of `g` is

`T_g(x) = ∫₀^∞ e^{-t} E⟪∇g(x), ∇g(e^{-t} x + √(1 - e^{-2t}) Y)⟫ dt`.

It represents covariances: for `Z` standard Gaussian, `g` centred with polynomially growing
gradient and `φ` of class `C¹` with bounded derivative,
`E[g(Z) φ(g(Z))] = E[φ'(g(Z)) T_g(Z)]`. With `φ = id` this gives `Var g(Z) = E T_g(Z)`; the
comparison of `T_g(Z)` with the variance is the source of the second-order Poincaré
inequalities.

## Main definitions

* `TauCeti.Probability.gaussianSteinFactor g x`: the Stein factor `T_g(x)`.

## Main results

* `TauCeti.Probability.gaussianSteinFactor_inner`: for a linear function `⟪a, ·⟫` the Stein
  factor is the constant `‖a‖²`.
* `TauCeti.Probability.integral_mul_comp_stdGaussian`: the covariance representation
  `E[g(Z) φ(g(Z))] = E[φ'(g(Z)) T_g(Z)]`.
* `TauCeti.Probability.integral_inner_mul_stdGaussian`: Gaussian integration by parts along a
  direction, `E[⟪v, Z⟫ F(Z)] = E[F'(Z) v]`.
* `TauCeti.integral_cos_mul_comp_sin_eq_integral_exp_neg_mul`: the change of variables
  `∫_{(0, π/2]} cos θ k(sin θ) dθ = ∫_{(0, ∞)} e^{-t} k(e^{-t}) dt`.

## Implementation notes

The proof is the Gaussian interpolation argument, along the quarter circle rather than through
the Malliavin calculus. For independent standard Gaussian vectors `Z` and `Y` and
`θ ∈ [0, π/2]`, the rotation `(cos θ Z + sin θ Y, -sin θ Z + cos θ Y)` is again a pair of
independent standard Gaussian vectors (`ProbabilityTheory.IsGaussian.map_rotation_eq_self`), and
`g(Y) - g(Z) = ∫₀^{π/2} g'(cos θ Z + sin θ Y)(-sin θ Z + cos θ Y) dθ`
(`ContDiff.sub_eq_integral_fderiv_rotation`). Multiplying by `φ(g(Y))` and using `E g = 0`,
`E[g(Y) φ(g(Y))]` is the integral over `θ` of `E[φ(g(Y)) g'(W)(V)]`, where `W` and `V` are the
rotated vectors and `Y = sin θ W + cos θ V`. Gaussian integration by parts in `V`, for fixed `W`,
gives `cos θ E[φ'(g(Y)) ⟪∇g(Y), ∇g(W)⟫]`, and a second rotation brings this to
`cos θ E[φ'(g(Z)) ⟪∇g(Z), ∇g(sin θ Z + cos θ Y)⟫]`. Only first derivatives of `g` occur. The
substitutions `sin θ = r = e^{-t}` turn the integral over `θ` into the integral over `t` of the
Stein factor, and Fubini's theorem moves the expectation in `Z` outside.

## References

* S. Chatterjee, *Fluctuations of eigenvalues and second order Poincaré inequalities*, Probab.
  Theory Related Fields 143 (2009), 1–40, Lemma 5.3.
* I. Nourdin, G. Peccati and G. Reinert, *Second order Poincaré inequalities and CLTs on Wiener
  space*, J. Funct. Anal. 257 (2009), 593–609.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Stein factor `T_g(x) = ∫₀^∞ e^{-t} E⟪∇g(x), ∇g(e^{-t} x + √(1 - e^{-2t}) Y)⟫ dt` of `g`
under the standard Gaussian law, `Y` standard Gaussian. -/
def gaussianSteinFactor (g : E → ℝ) (x : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-t) *
    ∫ y, ⟪gradient g x, gradient g (exp (-t) • x + √(1 - exp (-(2 * t))) • y)⟫
      ∂stdGaussian E

omit [BorelSpace E] in
theorem gaussianSteinFactor_def (g : E → ℝ) (x : E) :
    gaussianSteinFactor g x = ∫ t in Ioi (0 : ℝ), exp (-t) *
      ∫ y, ⟪gradient g x, gradient g (exp (-t) • x + √(1 - exp (-(2 * t))) • y)⟫
        ∂stdGaussian E :=
  (rfl)

omit [BorelSpace E] in
/-- For a linear function `⟪a, ·⟫` the Stein factor is the constant `‖a‖²`, its variance under
the standard Gaussian law. -/
theorem gaussianSteinFactor_inner (a x : E) :
    gaussianSteinFactor (fun y ↦ ⟪a, y⟫) x = ‖a‖ ^ 2 := by
  have hgrad (y : E) : gradient (fun y : E ↦ ⟪a, y⟫) y = a := by
    have h : InnerProductSpace.toDual ℝ E a = innerSL ℝ a := by
      ext z
      simp [InnerProductSpace.toDual_apply_apply]
    exact HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 (h ▸ (innerSL ℝ a).hasFDerivAt))
  simp only [gaussianSteinFactor_def, hgrad, real_inner_self_eq_norm_sq, integral_const,
    probReal_univ, smul_eq_mul, one_mul]
  rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

/-- **Gaussian integration by parts along a direction.** For a standard Gaussian vector `X`, a
vector `v` and a differentiable `F` such that both sides are integrable,
`E[⟪v, X⟫ F(X)] = E[F'(X) v]`. -/
theorem integral_inner_mul_stdGaussian (v : E) {F : E → ℝ} (hF : Differentiable ℝ F)
    (h₁ : Integrable (fun x ↦ ⟪v, x⟫ * F x) (stdGaussian E))
    (h₂ : Integrable (fun x ↦ fderiv ℝ F x v) (stdGaussian E)) :
    ∫ x, ⟪v, x⟫ * F x ∂stdGaussian E = ∫ x, fderiv ℝ F x v ∂stdGaussian E := by
  have h0 : ∫ x, innerSL ℝ v x ∂stdGaussian E = 0 := integral_strongDual_stdGaussian _
  have hc (L : StrongDual ℝ E) : L v =
      cov[fun x ↦ L (id x), fun x ↦ innerSL ℝ v (id x); stdGaussian E] := by
    obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective L
    simp [InnerProductSpace.toDual_apply_apply]
  have h0' : ∫ x, ⟪v, x⟫ ∂stdGaussian E = 0 := by simpa using h0
  have h := IsGaussian.hasGaussianLaw_id.integral_dual_sub_smul_eq_integral_fderiv
    (innerSL ℝ v) hc F hF (by simpa [h0'] using h₁) h₂
  simpa [h0'] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `1 + ‖a • x + b • y‖ ≤ (1 + ‖x‖) (1 + ‖y‖)` for coefficients of absolute value at most `1`. -/
private lemma one_add_norm_smul_add_smul_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : E) :
    1 + ‖a • x + b • y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
  have h : ‖a • x + b • y‖ ≤ ‖x‖ + ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ |a| * ‖x‖ + |b| * ‖y‖ := by
          simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (a • x) (b • y)
      _ ≤ ‖x‖ + ‖y‖ := by gcongr <;> nlinarith [norm_nonneg x, norm_nonneg y]
  nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Growth of `φ ∘ g` from the growth of the derivatives of `g` and `φ`. -/
private lemma abs_comp_le {g : E → ℝ} {φ : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hφ : Differentiable ℝ φ) {C B : ℝ} {m : ℕ} (hC : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hB : ∀ y, |deriv φ y| ≤ B) (x : E) :
    |φ (g x)| ≤ (|φ (g 0)| + B * C) * (1 + ‖x‖) ^ (m + 1) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hx : 1 ≤ 1 + ‖x‖ := by simp
  have hgx : ‖g x - g 0‖ ≤ C * (1 + ‖x‖) ^ m * ‖x - 0‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hg y)
      (fun y hy ↦ (hC y).trans (by gcongr; simpa using hy)) (convex_closedBall 0 ‖x‖)
      (by simp) (by simp)
  have hφx : ‖φ (g x) - φ (g 0)‖ ≤ B * ‖g x - g 0‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hφ y) (fun y _ ↦ hB y) convex_univ
      trivial trivial
  simp only [Real.norm_eq_abs, sub_zero] at hgx hφx
  have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ (m + 1) := one_le_pow₀ hx
  have h2 : (1 + ‖x‖) ^ m * ‖x‖ ≤ (1 + ‖x‖) ^ (m + 1) := by
    rw [pow_succ]; gcongr; linarith
  calc |φ (g x)| ≤ |φ (g 0)| + B * (C * (1 + ‖x‖) ^ m * ‖x‖) := by
        have := abs_sub_abs_le_abs_sub (φ (g x)) (φ (g 0))
        nlinarith
    _ ≤ |φ (g 0)| * (1 + ‖x‖) ^ (m + 1) + B * C * (1 + ‖x‖) ^ (m + 1) := by
        rw [mul_assoc C, ← mul_assoc B]
        gcongr
        exact le_mul_of_one_le_right (abs_nonneg _) h1
    _ = (|φ (g 0)| + B * C) * (1 + ‖x‖) ^ (m + 1) := by ring

/-- The polynomial weights `(1 + ‖x‖) ^ k` are integrable for the standard Gaussian law. -/
private lemma integrable_one_add_norm_pow_stdGaussian (k : ℕ) :
    Integrable (fun x : E ↦ (1 + ‖x‖) ^ k) (stdGaussian E) :=
  memLp_one_iff_integrable.1 (IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le
    (g := fun x : E ↦ (1 + ‖x‖) ^ k) (Continuous.aestronglyMeasurable (by fun_prop)) (C := 1)
    (fun x ↦ by rw [Real.norm_of_nonneg (by positivity), one_mul]) ENNReal.one_ne_top)

/-- A continuous function on `E × E` bounded by a multiple of `(1 + ‖x‖)ᴺ (1 + ‖y‖)ᴺ` is
integrable for the product of two standard Gaussian laws. -/
private lemma integrable_prod_of_abs_le {f : E × E → ℝ} (hf : Continuous f) {M : ℝ} {N : ℕ}
    (h : ∀ q, |f q| ≤ M * ((1 + ‖q.1‖) ^ N * (1 + ‖q.2‖) ^ N)) :
    Integrable f ((stdGaussian E).prod (stdGaussian E)) :=
  (((integrable_one_add_norm_pow_stdGaussian N).mul_prod
    (integrable_one_add_norm_pow_stdGaussian N)).const_mul M).mono' hf.aestronglyMeasurable
    (.of_forall fun q ↦ by simpa only [Real.norm_eq_abs] using h q)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The growth bound for the integrand `φ'(g(x)) ⟪∇g(x), ∇g(a x + b y)⟫` of the Stein factor. -/
private lemma abs_deriv_mul_inner_gradient_le {g : E → ℝ} {φ : ℝ → ℝ} {C B : ℝ} {m : ℕ}
    (hC : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m) (hB : ∀ y, |deriv φ y| ≤ B) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : E) :
    |deriv φ (g x) * ⟪gradient g x, gradient g (a • x + b • y)⟫| ≤
      B * C ^ 2 * ((1 + ‖x‖) ^ (2 * m + 2) * (1 + ‖y‖) ^ (2 * m + 2)) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hgr_le (x : E) : ‖gradient g x‖ ≤ C * (1 + ‖x‖) ^ m :=
    (norm_gradient_eq_norm_fderiv g x).trans_le (hC x)
  have hz : (1 + ‖a • x + b • y‖) ^ m ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (one_add_norm_smul_add_smul_le ha hb _ _) m
  have hpw (z : E) (k : ℕ) (hk : k ≤ 2 * m + 2) : (1 + ‖z‖) ^ k ≤ (1 + ‖z‖) ^ (2 * m + 2) :=
    pow_le_pow_right₀ (by simp) hk
  calc |deriv φ (g x) * ⟪gradient g x, gradient g (a • x + b • y)⟫|
      ≤ B * (C * (1 + ‖x‖) ^ m * (C * (1 + ‖a • x + b • y‖) ^ m)) := by
        rw [abs_mul]
        exact mul_le_mul (hB _) ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hgr_le _) (hgr_le _) (norm_nonneg _) (by positivity))) (abs_nonneg _) hB0
    _ ≤ B * (C * (1 + ‖x‖) ^ m * (C * ((1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m))) := by gcongr
    _ = B * C ^ 2 * ((1 + ‖x‖) ^ (m + m) * (1 + ‖y‖) ^ m) := by ring
    _ ≤ B * C ^ 2 * ((1 + ‖x‖) ^ (2 * m + 2) * (1 + ‖y‖) ^ (2 * m + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hpw _ _ (by omega)) (hpw _ _ (by omega))
          (by positivity) (by positivity)) (by positivity)

/-- Integrability of `⟪∇g(x), y⟫ φ(g(a x + b y))` for two independent standard Gaussian vectors
`x` and `y`, `|a|, |b| ≤ 1`. -/
private lemma integrable_inner_mul_comp {g : E → ℝ} {φ : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hφ : ContDiff ℝ 1 φ) {C B : ℝ} {m : ℕ} (hC : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hB : ∀ y, |deriv φ y| ≤ B) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    Integrable (fun q : E × E ↦ ⟪gradient g q.1, q.2⟫ * φ (g (a • q.1 + b • q.2)))
      ((stdGaussian E).prod (stdGaussian E)) := by
  have hgr := hg.continuous_gradient one_ne_zero
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set A := |φ (g 0)| + B * C
  have hA := abs_comp_le (hg.differentiable one_ne_zero) (hφ.differentiable one_ne_zero) hC hB
  have hpw (x : E) (k : ℕ) (hk : k ≤ 2 * m + 2) : (1 + ‖x‖) ^ k ≤ (1 + ‖x‖) ^ (2 * m + 2) :=
    pow_le_pow_right₀ (by simp) hk
  have hc : Continuous fun q : E × E ↦ ⟪gradient g q.1, q.2⟫ * φ (g (a • q.1 + b • q.2)) := by
    have := hφ.continuous; have := hg.continuous; fun_prop
  refine integrable_prod_of_abs_le hc (M := C * A) (N := 2 * m + 2) fun q ↦ ?_
  have h1 : (1 + ‖a • q.1 + b • q.2‖) ^ (m + 1) ≤
      (1 + ‖q.1‖) ^ (m + 1) * (1 + ‖q.2‖) ^ (m + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (one_add_norm_smul_add_smul_le ha hb _ _) _
  have h2 : ‖q.2‖ ≤ 1 + ‖q.2‖ := by simp
  calc |⟪gradient g q.1, q.2⟫ * φ (g (a • q.1 + b • q.2))|
      ≤ C * (1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) * (A * (1 + ‖a • q.1 + b • q.2‖) ^ (m + 1)) := by
        rw [abs_mul]
        exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul
          ((norm_gradient_eq_norm_fderiv g _).trans_le (hC _)) h2 (norm_nonneg _)
            (by positivity))) (hA _)
          (abs_nonneg _) (by positivity)
    _ ≤ C * (1 + ‖q.1‖) ^ m * (1 + ‖q.2‖) *
        (A * ((1 + ‖q.1‖) ^ (m + 1) * (1 + ‖q.2‖) ^ (m + 1))) := by gcongr
    _ = C * A * ((1 + ‖q.1‖) ^ (m + (m + 1)) * (1 + ‖q.2‖) ^ (m + 1 + 1)) := by ring
    _ ≤ C * A * ((1 + ‖q.1‖) ^ (2 * m + 2) * (1 + ‖q.2‖) ^ (2 * m + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hpw _ _ (by omega)) (hpw _ _ (by omega))
          (by positivity) (by positivity)) (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The fiberwise integration by parts: for fixed `w`,
`E[⟪∇g(w), Y⟫ φ(g(a w + b Y))] = b E[φ'(g(a w + b Y)) ⟪∇g(a w + b Y), ∇g(w)⟫]`. -/
private lemma integral_inner_mul_comp_eq [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {g : E → ℝ} {φ : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hφ : ContDiff ℝ 1 φ)
    (a b : ℝ) (w : E)
    (h₁ : Integrable (fun u ↦ ⟪gradient g w, u⟫ * φ (g (a • w + b • u))) (stdGaussian E))
    (h₂ : Integrable (fun u ↦ deriv φ (g (a • w + b • u)) *
      ⟪gradient g (a • w + b • u), gradient g w⟫) (stdGaussian E)) :
    ∫ u, ⟪gradient g w, u⟫ * φ (g (a • w + b • u)) ∂stdGaussian E =
      b * ∫ u, deriv φ (g (a • w + b • u)) * ⟪gradient g (a • w + b • u), gradient g w⟫
        ∂stdGaussian E := by
  have hF (u : E) : HasFDerivAt (fun u ↦ φ (g (a • w + b • u)))
      ((deriv φ (g (a • w + b • u)) • fderiv ℝ g (a • w + b • u)).comp
        (b • ContinuousLinearMap.id ℝ E)) u := by
    have h1 : HasFDerivAt (fun u : E ↦ a • w + b • u) (b • ContinuousLinearMap.id ℝ E) u :=
      ((hasFDerivAt_id u).const_smul b).const_add (a • w)
    exact ((hφ.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt _
      (hg.differentiable one_ne_zero _).hasFDerivAt).comp u h1
  have hFJ (u : E) : fderiv ℝ (fun u ↦ φ (g (a • w + b • u))) u (gradient g w) =
      b * (deriv φ (g (a • w + b • u)) * ⟪gradient g (a • w + b • u), gradient g w⟫) := by
    rw [(hF u).fderiv, inner_gradient_left]
    simp
  rw [← integral_const_mul]
  simp_rw [← hFJ]
  exact integral_inner_mul_stdGaussian (gradient g w) (fun u ↦ (hF u).differentiableAt) h₁
    ((h₂.const_mul b).congr (.of_forall fun u ↦ (hFJ u).symm))

/-- **Rotation and integration by parts.** For `θ`, with `s = sin θ` and `c = cos θ`,
`E[φ(g(Y)) g'(cZ + sY)(-sZ + cY)] = c E[φ'(g(Z)) ⟪∇g(Z), ∇g(sZ + cY)⟫]` for independent
standard Gaussian vectors `Z` and `Y`. -/
private lemma integral_rotation_eq {g : E → ℝ} {φ : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hφ : ContDiff ℝ 1 φ) {C B : ℝ} {m : ℕ} (hC : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hB : ∀ y, |deriv φ y| ≤ B) (θ : ℝ) :
    ∫ q, φ (g q.2) * fderiv ℝ g (ContinuousLinearMap.rotation θ q).1
        (ContinuousLinearMap.rotation θ q).2 ∂(stdGaussian E).prod (stdGaussian E) =
      cos θ * ∫ q, deriv φ (g q.1) * ⟪gradient g q.1, gradient g (sin θ • q.1 + cos θ • q.2)⟫
        ∂(stdGaussian E).prod (stdGaussian E) := by
  set μ := (stdGaussian E).prod (stdGaussian E)
  set R := ContinuousLinearMap.rotation (E := E) θ
  have hgr := hg.continuous_gradient one_ne_zero
  have hs : |sin θ| ≤ 1 := abs_sin_le_one θ
  have hc : |cos θ| ≤ 1 := abs_cos_le_one θ
  have hR : MeasurePreserving R μ μ :=
    ⟨R.continuous.measurable, IsGaussian.map_rotation_eq_self (by simp) θ⟩
  let Φ : E × E → ℝ := fun q ↦ ⟪gradient g q.1, q.2⟫ * φ (g (sin θ • q.1 + cos θ • q.2))
  let K : E × E → ℝ := fun q ↦
    deriv φ (g q.1) * ⟪gradient g q.1, gradient g (sin θ • q.1 + cos θ • q.2)⟫
  let J : E × E → ℝ := fun q ↦
    deriv φ (g (sin θ • q.1 + cos θ • q.2)) *
      ⟪gradient g (sin θ • q.1 + cos θ • q.2), gradient g q.1⟫
  have hΦc : Continuous Φ := by
    have := hφ.continuous; have := hg.continuous; fun_prop
  have hKc : Continuous K := by
    have := hg.continuous; fun_prop
  have hKi : Integrable K μ :=
    integrable_prod_of_abs_le hKc fun q ↦ abs_deriv_mul_inner_gradient_le hC hB hs hc q.1 q.2
  have hΦi : Integrable Φ μ := integrable_inner_mul_comp hg hφ hC hB hs hc
  have hJK (q : E × E) : J q = K (R q.swap) := by
    have e : sin θ • (cos θ • q.2 + sin θ • q.1) + cos θ • (-sin θ • q.2 + cos θ • q.1) = q.1 := by
      linear_combination (norm := module) (sin_sq_add_cos_sq θ) • q.1
    simp only [J, K, R, ContinuousLinearMap.rotation_apply, Prod.fst_swap, Prod.snd_swap]
    rw [e, add_comm (cos θ • q.2)]
  have hRs : MeasurePreserving (R ∘ Prod.swap) μ μ := hR.comp Measure.measurePreserving_swap
  have hJi : Integrable J μ := by
    have := (hRs.integrable_comp hKc.aestronglyMeasurable).2 hKi
    exact this.congr (.of_forall fun q ↦ (hJK q).symm)
  have hHΦ (q : E × E) : φ (g q.2) * fderiv ℝ g (R q).1 (R q).2 = Φ (R q) := by
    have e : sin θ • (cos θ • q.1 + sin θ • q.2) + cos θ • (-sin θ • q.1 + cos θ • q.2) = q.2 := by
      linear_combination (norm := module) (sin_sq_add_cos_sq θ) • q.2
    simp only [Φ, R, ContinuousLinearMap.rotation_apply, e, inner_gradient_left]
    ring
  calc ∫ q, φ (g q.2) * fderiv ℝ g (R q).1 (R q).2 ∂μ = ∫ q, Φ (R q) ∂μ := by simp_rw [hHΦ]
    _ = ∫ q, Φ q ∂μ := by
      rw [← integral_map hR.measurable.aemeasurable (hR.map_eq ▸ hΦc.aestronglyMeasurable),
        hR.map_eq]
    _ = ∫ w, ∫ u, Φ (w, u) ∂stdGaussian E ∂stdGaussian E := integral_prod Φ hΦi
    _ = ∫ w, cos θ * ∫ u, J (w, u) ∂stdGaussian E ∂stdGaussian E := by
      refine integral_congr_ae ?_
      filter_upwards [hΦi.prod_right_ae, hJi.prod_right_ae] with w h1 h2
      exact integral_inner_mul_comp_eq hg hφ _ _ w h1 h2
    _ = cos θ * ∫ q, J q ∂μ := by rw [integral_const_mul, integral_prod J hJi]
    _ = cos θ * ∫ q, K q ∂μ := by
      simp_rw [hJK]
      have := integral_map (μ := μ) (f := K) hRs.measurable.aemeasurable
        (by rw [hRs.map_eq]; exact hKc.aestronglyMeasurable)
      rw [hRs.map_eq] at this
      exact congrArg (cos θ * ·) this.symm

/-- The substitutions `r = sin θ` and `r = e^{-t}`:
`∫_{(0, π/2]} cos θ k(sin θ) dθ = ∫_{(0, ∞)} e^{-t} k(e^{-t}) dt`, both being `∫_{(0, 1)} k`. -/
theorem _root_.TauCeti.integral_cos_mul_comp_sin_eq_integral_exp_neg_mul (k : ℝ → ℝ) :
    ∫ θ in Ioc 0 (π / 2), cos θ * k (sin θ) = ∫ t in Ioi 0, exp (-t) * k (exp (-t)) := by
  have h1 : ∫ θ in Ioo 0 (π / 2), cos θ * k (sin θ) = ∫ r in Ioo 0 1, k r := by
    have himg : sin '' Ioo 0 (π / 2) = Ioo 0 1 := by
      ext r
      constructor
      · rintro ⟨θ, hθ, rfl⟩
        refine ⟨sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]), ?_⟩
        rw [← sin_pi_div_two]
        exact strictMonoOn_sin ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩
          ⟨by linarith [pi_pos], le_rfl⟩ hθ.2
      · intro hr
        exact ⟨arcsin r, ⟨arcsin_pos.2 hr.1, arcsin_lt_pi_div_two.2 hr.2⟩,
          sin_arcsin (by linarith [hr.1]) hr.2.le⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ (hasDerivAt_sin θ).hasDerivWithinAt)
      (injOn_sin.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith [pi_pos]) le_rfl)))]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩), smul_eq_mul]
  have h2 : ∫ t in Ioi 0, exp (-t) * k (exp (-t)) = ∫ r in Ioo 0 1, k r := by
    have himg : (fun t ↦ exp (-t)) '' Ioi 0 = Ioo 0 1 := by
      ext r
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨exp_pos _, Real.exp_lt_one_iff.2 (neg_neg_of_pos ht)⟩
      · intro hr
        exact ⟨-log r, neg_pos.2 (log_neg hr.1 hr.2), by simp [exp_log hr.1]⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ ((hasDerivAt_neg t).exp).hasDerivWithinAt)
      (fun s _ t _ h ↦ neg_injective (exp_injective h))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [abs_of_pos (exp_pos _)]
  rw [integral_Ioc_eq_integral_Ioo, h1, h2]

/-- Integrability of `φ(g(y)) g'(cos θ x + sin θ y)(-sin θ x + cos θ y)` for `θ ∈ (0, π/2]` and
two independent standard Gaussian vectors `x` and `y`. -/
private lemma integrable_rotation_fderiv {g : E → ℝ} {φ : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hφ : ContDiff ℝ 1 φ) {C B : ℝ} {m : ℕ} (hC : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hB : ∀ y, |deriv φ y| ≤ B) :
    Integrable (Function.uncurry fun (q : E × E) (θ : ℝ) ↦ φ (g q.2) *
      fderiv ℝ g (ContinuousLinearMap.rotation θ q).1 (ContinuousLinearMap.rotation θ q).2)
      (((stdGaussian E).prod (stdGaussian E)).prod (volume.restrict (Ioc 0 (π / 2)))) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hA := abs_comp_le (hg.differentiable one_ne_zero) (hφ.differentiable one_ne_zero) hC hB
  set A := |φ (g 0)| + B * C
  have hpw (z : E) (k : ℕ) (hk : k ≤ 2 * m + 2) : (1 + ‖z‖) ^ k ≤ (1 + ‖z‖) ^ (2 * m + 2) :=
    pow_le_pow_right₀ (by simp) hk
  have hc : Continuous (Function.uncurry fun (q : E × E) (θ : ℝ) ↦ φ (g q.2) *
      fderiv ℝ g (ContinuousLinearMap.rotation θ q).1 (ContinuousLinearMap.rotation θ q).2) := by
    simp only [Function.uncurry_def, ContinuousLinearMap.rotation_apply]
    have := hφ.continuous; have := hg.continuous; fun_prop
  refine ((((integrable_one_add_norm_pow_stdGaussian (2 * m + 2)).mul_prod
    (integrable_one_add_norm_pow_stdGaussian (2 * m + 2))).const_mul (A * C)).mul_prod
    (integrable_const (1 : ℝ))).mono' hc.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  obtain ⟨⟨x, y⟩, θ⟩ := p
  have hz : (1 + ‖cos θ • x + sin θ • y‖) ^ m ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (one_add_norm_smul_add_smul_le (abs_cos_le_one θ) (abs_sin_le_one θ) _ _) m
  have hv : ‖-sin θ • x + cos θ • y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) :=
    (le_add_of_nonneg_left zero_le_one).trans (one_add_norm_smul_add_smul_le
      (by rw [abs_neg]; exact abs_sin_le_one θ) (abs_cos_le_one θ) _ _)
  simp only [Function.uncurry_apply_pair, ContinuousLinearMap.rotation_apply, Real.norm_eq_abs,
    mul_one]
  calc |φ (g y) * fderiv ℝ g (cos θ • x + sin θ • y) (-sin θ • x + cos θ • y)|
      ≤ A * (1 + ‖y‖) ^ (m + 1) * (C * (1 + ‖cos θ • x + sin θ • y‖) ^ m *
          ‖-sin θ • x + cos θ • y‖) := by
        rw [abs_mul]
        refine mul_le_mul (hA _) ?_ (abs_nonneg _) (by positivity)
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hC _)
    _ ≤ A * (1 + ‖y‖) ^ (m + 1) * (C * ((1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m) *
          ((1 + ‖x‖) * (1 + ‖y‖))) := by gcongr
    _ = A * C * ((1 + ‖x‖) ^ (m + 1) * (1 + ‖y‖) ^ (m + 1 + m + 1)) := by ring
    _ ≤ A * C * ((1 + ‖x‖) ^ (2 * m + 2) * (1 + ‖y‖) ^ (2 * m + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hpw _ _ (by omega)) (hpw _ _ (by omega))
          (by positivity) (by positivity)) (by positivity)
/-- **The interpolation step.** For a centred `C¹` function `g`, `E[g(Y) φ(g(Y))]` is the integral
over `θ ∈ (0, π/2]` of `E[φ(g(Y)) g'(cos θ Z + sin θ Y)(-sin θ Z + cos θ Y)]`, `Z` and `Y`
independent standard Gaussian vectors. -/
private lemma integral_mul_comp_eq_integral_rotation {g : E → ℝ} {φ : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hφ : ContDiff ℝ 1 φ) {C B : ℝ} {m : ℕ}
    (hC : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m) (hB : ∀ y, |deriv φ y| ≤ B)
    (hg0 : ∫ x, g x ∂stdGaussian E = 0) :
    ∫ x, g x * φ (g x) ∂stdGaussian E = ∫ θ in Ioc 0 (π / 2), ∫ q, φ (g q.2) *
      fderiv ℝ g (ContinuousLinearMap.rotation θ q).1 (ContinuousLinearMap.rotation θ q).2
        ∂(stdGaussian E).prod (stdGaussian E) := by
  set μ := (stdGaussian E).prod (stdGaussian E)
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hA := abs_comp_le (hg.differentiable one_ne_zero) (hφ.differentiable one_ne_zero) hC hB
  have hD : ∀ x, |g x| ≤ (|g 0| + 1 * C) * (1 + ‖x‖) ^ (m + 1) :=
    abs_comp_le (φ := id) (hg.differentiable one_ne_zero) differentiable_id hC (by simp)
  set A := |φ (g 0)| + B * C
  set D := |g 0| + 1 * C
  have hpw (z : E) (k : ℕ) (hk : k ≤ 2 * m + 2) : (1 + ‖z‖) ^ k ≤ (1 + ‖z‖) ^ (2 * m + 2) :=
    pow_le_pow_right₀ (by simp) hk
  have h1 (z : E) : 1 ≤ (1 + ‖z‖) ^ (2 * m + 2) := one_le_pow₀ (by simp)
  have hI1 : Integrable (fun q : E × E ↦ φ (g q.2) * g q.2) μ := by
    refine integrable_prod_of_abs_le (by fun_prop) (M := A * D) (N := 2 * m + 2) fun q ↦ ?_
    calc |φ (g q.2) * g q.2| ≤ A * (1 + ‖q.2‖) ^ (m + 1) * (D * (1 + ‖q.2‖) ^ (m + 1)) := by
          rw [abs_mul]; exact mul_le_mul (hA _) (hD _) (abs_nonneg _) (by positivity)
      _ = A * D * (1 * (1 + ‖q.2‖) ^ (m + 1 + (m + 1))) := by ring
      _ ≤ A * D * ((1 + ‖q.1‖) ^ (2 * m + 2) * (1 + ‖q.2‖) ^ (2 * m + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (h1 _) (hpw _ _ (by omega)) (by positivity)
            (by positivity)) (by positivity)
  have hI2 : Integrable (fun q : E × E ↦ φ (g q.2) * g q.1) μ := by
    refine integrable_prod_of_abs_le (by fun_prop) (M := A * D) (N := 2 * m + 2) fun q ↦ ?_
    calc |φ (g q.2) * g q.1| ≤ A * (1 + ‖q.2‖) ^ (m + 1) * (D * (1 + ‖q.1‖) ^ (m + 1)) := by
          rw [abs_mul]; exact mul_le_mul (hA _) (hD _) (abs_nonneg _) (by positivity)
      _ = A * D * ((1 + ‖q.1‖) ^ (m + 1) * (1 + ‖q.2‖) ^ (m + 1)) := by ring
      _ ≤ A * D * ((1 + ‖q.1‖) ^ (2 * m + 2) * (1 + ‖q.2‖) ^ (2 * m + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hpw _ _ (by omega)) (hpw _ _ (by omega))
            (by positivity) (by positivity)) (by positivity)
  have hH := integrable_rotation_fderiv hg hφ hC hB
  have h0 : ∫ q, φ (g q.2) * g q.1 ∂μ = 0 := by
    simp_rw [mul_comm (φ _)]
    rw [integral_prod_mul (fun x ↦ g x) (fun y ↦ φ (g y)), hg0, zero_mul]
  calc ∫ x, g x * φ (g x) ∂stdGaussian E = ∫ q, φ (g q.2) * g q.2 ∂μ := by
        rw [integral_fun_snd (fun y ↦ φ (g y) * g y), probReal_univ, one_smul]
        simp_rw [mul_comm (g _)]
    _ = ∫ q, (φ (g q.2) * g q.2 - φ (g q.2) * g q.1) ∂μ := by
        rw [integral_sub hI1 hI2, h0, sub_zero]
    _ = ∫ q, (∫ θ in Ioc 0 (π / 2), φ (g q.2) * fderiv ℝ g (ContinuousLinearMap.rotation θ q).1
          (ContinuousLinearMap.rotation θ q).2) ∂μ := by
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        dsimp only
        rw [← mul_sub, hg.sub_eq_integral_fderiv_rotation q,
          intervalIntegral.integral_of_le (by positivity), integral_const_mul]
    _ = _ := integral_integral_swap hH

/-- For `t > 0`, the coefficients `e^{-t}` and `√(1 - e^{-2t})` have absolute value at most `1`. -/
private lemma abs_exp_neg_le_one_and {t : ℝ} (ht : 0 < t) :
    |exp (-t)| ≤ 1 ∧ |√(1 - exp (-(2 * t)))| ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [abs_of_pos (exp_pos _)]; exact (Real.exp_lt_one_iff.2 (by linarith)).le
  · rw [abs_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_one.2 (by linarith [exp_pos (-(2 * t))])

/-- Integrability of the integrand `e^{-t} φ'(g(x)) ⟪∇g(x), ∇g(e^{-t} x + √(1 - e^{-2t}) y)⟫` on
`(0, ∞) × E × E`. -/
private lemma integrable_exp_neg_mul_stein {g : E → ℝ} {φ : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hφ : ContDiff ℝ 1 φ) {C B : ℝ} {m : ℕ} (hC : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hB : ∀ y, |deriv φ y| ≤ B) :
    Integrable (fun p : (ℝ × E) × E ↦ exp (-p.1.1) * (deriv φ (g p.1.2) *
      ⟪gradient g p.1.2, gradient g (exp (-p.1.1) • p.1.2 + √(1 - exp (-(2 * p.1.1))) • p.2)⟫))
      (((volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)).prod (stdGaussian E)) := by
  have hgr := hg.continuous_gradient one_ne_zero
  have hFc : Continuous fun p : (ℝ × E) × E ↦ exp (-p.1.1) * (deriv φ (g p.1.2) *
      ⟪gradient g p.1.2, gradient g (exp (-p.1.1) • p.1.2 +
        √(1 - exp (-(2 * p.1.1))) • p.2)⟫) := by
    have := hg.continuous; have := hφ.continuous_deriv le_rfl; fun_prop
  have hpos : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)).prod (stdGaussian E),
      0 < p.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
  refine ((((integrableOn_exp_neg_Ioi 0).mul_prod
    (integrable_one_add_norm_pow_stdGaussian (2 * m + 2))).mul_prod
    (integrable_one_add_norm_pow_stdGaussian (2 * m + 2))).const_mul (B * C ^ 2)).mono'
    hFc.aestronglyMeasurable ?_
  filter_upwards [hpos] with p hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  calc exp (-p.1.1) * |deriv φ (g p.1.2) * ⟪gradient g p.1.2,
        gradient g (exp (-p.1.1) • p.1.2 + √(1 - exp (-(2 * p.1.1))) • p.2)⟫|
      ≤ exp (-p.1.1) * (B * C ^ 2 * ((1 + ‖p.1.2‖) ^ (2 * m + 2) *
          (1 + ‖p.2‖) ^ (2 * m + 2))) :=
        mul_le_mul_of_nonneg_left (abs_deriv_mul_inner_gradient_le hC hB
          (abs_exp_neg_le_one_and hp).1 (abs_exp_neg_le_one_and hp).2 _ _) (exp_pos _).le
    _ = B * C ^ 2 * (exp (-p.1.1) * (1 + ‖p.1.2‖) ^ (2 * m + 2) *
          (1 + ‖p.2‖) ^ (2 * m + 2)) := by ring

/-- **The Fubini step.** The integral over `t > 0` of `e^{-t} E[φ'(g(Z)) ⟪∇g(Z), ∇g(Z_t)⟫]`,
`Z_t = e^{-t} Z + √(1 - e^{-2t}) Y`, is `E[φ'(g(Z)) T_g(Z)]`. -/
private lemma integral_exp_neg_mul_eq {g : E → ℝ} {φ : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hφ : ContDiff ℝ 1 φ) {C B : ℝ} {m : ℕ} (hC : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hB : ∀ y, |deriv φ y| ≤ B) :
    ∫ t in Ioi 0, exp (-t) * ∫ q, deriv φ (g q.1) * ⟪gradient g q.1,
      gradient g (exp (-t) • q.1 + √(1 - exp (-(2 * t))) • q.2)⟫
        ∂(stdGaussian E).prod (stdGaussian E) =
      ∫ x, deriv φ (g x) * gaussianSteinFactor g x ∂stdGaussian E := by
  set γ := stdGaussian E
  set ν := volume.restrict (Ioi (0 : ℝ))
  have hgr := hg.continuous_gradient one_ne_zero
  let I : ℝ → E → E → ℝ := fun t x y ↦
    ⟪gradient g x, gradient g (exp (-t) • x + √(1 - exp (-(2 * t))) • y)⟫
  let F : (ℝ × E) × E → ℝ := fun p ↦ exp (-p.1.1) * (deriv φ (g p.1.2) * I p.1.1 p.1.2 p.2)
  have hFi : Integrable F ((ν.prod γ).prod γ) := integrable_exp_neg_mul_stein hg hφ hC hB
  calc ∫ t in Ioi 0, exp (-t) * ∫ q, deriv φ (g q.1) * I t q.1 q.2 ∂γ.prod γ
      = ∫ t in Ioi 0, ∫ x, ∫ y, F ((t, x), y) ∂γ ∂γ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have hK : Integrable (fun q : E × E ↦ deriv φ (g q.1) * I t q.1 q.2) (γ.prod γ) :=
          integrable_prod_of_abs_le (by fun_prop) fun q ↦
            abs_deriv_mul_inner_gradient_le hC hB (abs_exp_neg_le_one_and ht).1
              (abs_exp_neg_le_one_and ht).2 q.1 q.2
        rw [integral_prod _ hK, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
    _ = ∫ x, (∫ t in Ioi 0, ∫ y, F ((t, x), y) ∂γ) ∂γ :=
        integral_integral_swap hFi.integral_prod_left
    _ = ∫ x, deriv φ (g x) * gaussianSteinFactor g x ∂γ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [gaussianSteinFactor_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp only [F, I]
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        ring

/-- **The Gaussian covariance representation** `E[g(Z) φ(g(Z))] = E[φ'(g(Z)) T_g(Z)]` for a
centred `C¹` function `g` with polynomially growing gradient and a `C¹` function `φ` with bounded
derivative, `Z` standard Gaussian and `T_g` the Stein factor `gaussianSteinFactor g`. -/
theorem integral_mul_comp_stdGaussian {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hg' : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hg0 : ∫ x, g x ∂stdGaussian E = 0) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ' : ∃ C, ∀ x, |deriv φ x| ≤ C) :
    ∫ x, g x * φ (g x) ∂stdGaussian E =
      ∫ x, deriv φ (g x) * gaussianSteinFactor g x ∂stdGaussian E := by
  obtain ⟨C, m, hC⟩ := hg'
  obtain ⟨B, hB⟩ := hφ'
  rw [integral_mul_comp_eq_integral_rotation hg hφ hC hB hg0,
    ← integral_exp_neg_mul_eq hg hφ hC hB]
  let k : ℝ → ℝ := fun r ↦ ∫ q, deriv φ (g q.1) *
    ⟪gradient g q.1, gradient g (r • q.1 + √(1 - r ^ 2) • q.2)⟫
      ∂(stdGaussian E).prod (stdGaussian E)
  calc _ = ∫ θ in Ioc 0 (π / 2), cos θ * k (sin θ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
        simp only [k]
        rw [integral_rotation_eq hg hφ hC hB θ,
          ← cos_eq_sqrt_one_sub_sin_sq (by linarith [hθ.1, pi_pos]) hθ.2]
    _ = ∫ t in Ioi 0, exp (-t) * k (exp (-t)) :=
        integral_cos_mul_comp_sin_eq_integral_exp_neg_mul k
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp only [k]
        rw [show exp (-t) ^ 2 = exp (-(2 * t)) by rw [sq, ← exp_add]; ring_nf]

end TauCeti.Probability
