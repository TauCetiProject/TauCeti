/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
public import TauCeti.Probability.OrnsteinUhlenbeck.Generator
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# The backward equation of the Ornstein–Uhlenbeck semigroup

Let `f` be a `C²` function on `EuclideanSpace ℝ ι` whose second derivative grows at most
polynomially, `‖D²f(x)‖ ≤ C (1 + ‖x‖) ^ m`. This file proves Kolmogorov's backward equation for
the Ornstein–Uhlenbeck semigroup: at every time `t ≥ 0` the function `t ↦ P_t f x` has derivative
`P_t (L f) x` within `[0, ∞)` (a two-sided derivative for `t > 0`, a right derivative at `t = 0`),
where `L f = Δ f - ⟪x, ∇ f⟫` is the Ornstein–Uhlenbeck generator. Since `P_0` is the identity,
the right derivative at `t = 0` is `L f x`.

For `t > 0` write `P_s f x = ∫ f (ρ_s x + σ_s z) dγ(z)` with `ρ_s = e^(-s)` and
`σ_s = √(1 - e^(-2s))`, and differentiate under the integral sign: the derivative is
`∫ Df(ρ x + σ z) (-ρ x + (ρ² / σ) z) dγ(z)`. In terms of `y = ρ x + σ z`, whose law is
`ouKernel t x = N(ρ x, σ² I)`, it is `-ρ E[Df(y) x] + (ρ² / σ²) E[Df(y) (y - ρ x)]`, and
Stein's identity `E[Df(y) (y - ρ x)] = σ² E[Δ f(y)]` makes it `ρ² E[Δ f(y)] - ρ E[Df(y) x]`, which
is `E[L f(y)]` because `ρ² + σ² = 1`. The derivative at `t = 0` from the right follows from the
derivative for `t > 0` and the continuity of `t ↦ P_t f x` and `t ↦ P_t (L f) x`
(`TauCeti.Probability.continuous_ouSemigroup_apply`).

For `t < 0` the backward equation fails: there `P_t f x = f (e^(-t) • x)`.

## Main statements

* `TauCeti.Probability.hasDerivAt_ouSemigroup`: for `t > 0`, `t ↦ P_t f x` has derivative
  `P_t (L f) x`.
* `TauCeti.Probability.hasDerivWithinAt_ouSemigroup`: for `t ≥ 0`, the same derivative within
  `[0, ∞)`; at `t = 0` it is the right derivative `P_0 (L f) x = L f x`.
* `TauCeti.Probability.integral_fderiv_sub_ouKernel`: Stein's identity for the kernel, for `t ≥ 0`,
  `∫ Df(y) (y - e^(-t) • x) d(ouKernel t x) = (1 - e^(-2t)) P_t (Δ f) x`.
* `TauCeti.Probability.ouSemigroup_ouGenerator_eq`: for `t ≥ 0`,
  `P_t (L f) x = e^(-2t) P_t (Δ f) x - e^(-t) P_t (Df(·) x) x`.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Lemma 2.22 and its proof, and Example 8.13.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  Propositions 11.26 and 11.27.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set InnerProductSpace Laplacian

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The velocity of the Mehler path `s ↦ e^(-s) • x + σ_s • z`, `σ_s = √(1 - e^(-2s))`, at a time
`s > 0`. -/
private theorem hasDerivAt_mehlerPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x z : E) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ Real.exp (-s) • x + √(1 - Real.exp (-2 * s)) • z)
      ((-Real.exp (-s)) • x + (Real.exp (-2 * s) / √(1 - Real.exp (-2 * s))) • z) s := by
  have hne : 1 - Real.exp (-2 * s) ≠ 0 := (Real.one_sub_exp_neg_two_mul_pos hs).ne'
  have hρ : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  have hσ : HasDerivAt (fun s ↦ √(1 - Real.exp (-2 * s)))
      (Real.exp (-2 * s) / √(1 - Real.exp (-2 * s))) s := by
    convert (((hasDerivAt_id' s).const_mul (-2)).exp.const_sub 1).sqrt hne using 1
    field_simp
  exact (hρ.smul_const x).add (hσ.smul_const z)

/-- For `s > t / 2 > 0` the velocity of the Mehler path is at most `(‖x‖ + κ⁻¹) (1 + ‖z‖)`, where
`κ = σ_(t / 2) = √(1 - e^(-t))` bounds the noise level `σ_s` from below. -/
private theorem norm_mehlerVelocity_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x z : E) {t s : ℝ} (ht : 0 < t) (hs : t / 2 < s) :
    ‖(-Real.exp (-s)) • x + (Real.exp (-2 * s) / √(1 - Real.exp (-2 * s))) • z‖ ≤
      (‖x‖ + (√(1 - Real.exp (-2 * (t / 2))))⁻¹) * (1 + ‖z‖) := by
  set κ := √(1 - Real.exp (-2 * (t / 2)))
  have hκ : 0 < κ := Real.sqrt_pos.2 (Real.one_sub_exp_neg_two_mul_pos (half_pos ht))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  have h₁ : |Real.exp (-2 * s) / √(1 - Real.exp (-2 * s))| ≤ κ⁻¹ := by
    have hst : -2 * s ≤ -2 * (t / 2) := by linarith
    rw [abs_of_nonneg (by positivity), ← one_div]
    gcongr
    · exact Real.exp_le_one_iff.2 (by linarith)
    · exact Real.sqrt_le_sqrt (by linarith [Real.exp_le_exp.2 hst])
  have h₂ : |Real.exp (-s)| * ‖x‖ ≤ ‖x‖ := by
    refine mul_le_of_le_one_left (norm_nonneg x) ?_
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)
  have h₃ : |Real.exp (-2 * s) / √(1 - Real.exp (-2 * s))| * ‖z‖ ≤ κ⁻¹ * ‖z‖ := by gcongr
  nlinarith [norm_nonneg x, norm_nonneg z, inv_pos.2 hκ]

/-- Differentiation in time under the integral sign of Mehler's form
`P_s f x = ∫ f (e^(-s) • x + σ_s • z) dγ(z)`, `σ_s = √(1 - e^(-2s))`, at a time `t > 0`. -/
private theorem hasDerivAt_integral_mehler {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hf' : Continuous (fderiv ℝ f)) {C : ℝ} {m : ℕ}
    (hf₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ ∫ z, f (Real.exp (-s) • x + √(1 - Real.exp (-2 * s)) • z)
        ∂stdGaussian (EuclideanSpace ℝ ι))
      (∫ z, fderiv ℝ f (Real.exp (-t) • x + √(1 - Real.exp (-2 * t)) • z)
        ((-Real.exp (-t)) • x + (Real.exp (-2 * t) / √(1 - Real.exp (-2 * t))) • z)
        ∂stdGaussian (EuclideanSpace ℝ ι)) t := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hf₁ 0)
  set κ := √(1 - Real.exp (-2 * (t / 2)))
  -- Along the Mehler path, a polynomial weight in the point is a polynomial weight in `z`.
  have hpath {s : ℝ} (hs : s ∈ Ioi (t / 2)) (z : EuclideanSpace ℝ ι) :
      1 + ‖Real.exp (-s) • x + √(1 - Real.exp (-2 * s)) • z‖ ≤ (2 + ‖x‖) * (1 + ‖z‖) := by
    refine (one_add_norm_exp_neg_smul_add_sqrt_smul_le
      (Real.exp_le_one_iff.2 (by linarith [mem_Ioi.1 hs])) x z).trans_eq (by rw [one_mul])
  have hint {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) {D : ℝ} {k : ℕ}
      (h : ∀ z, ‖g z‖ ≤ D * (1 + ‖z‖) ^ k) : Integrable g (stdGaussian (EuclideanSpace ℝ ι)) :=
    IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow hg.aestronglyMeasurable h
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t)
    (F' := fun s z ↦ fderiv ℝ f (Real.exp (-s) • x + √(1 - Real.exp (-2 * s)) • z)
      ((-Real.exp (-s)) • x + (Real.exp (-2 * s) / √(1 - Real.exp (-2 * s))) • z))
    (bound := fun z ↦ C * (2 + ‖x‖) ^ m * (‖x‖ + κ⁻¹) * (1 + ‖z‖) ^ (m + 1))
    (Ioi_mem_nhds (half_lt_self ht))
    (.of_forall fun s ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable) ?_
    ((hf'.comp (by fun_prop)).clm_apply (by fun_prop)).aestronglyMeasurable
    (.of_forall fun z s hs ↦ ?_)
    ((IsGaussian.integrable_one_add_norm_pow (m + 1)).const_mul _)
    (.of_forall fun z s hs ↦ (hf _).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_mehlerPath x z (by linarith [mem_Ioi.1 hs])))).2
  · -- The integrand at time `t` has polynomial growth in `z`.
    refine hint (D := (‖f 0‖ + C) * (2 + ‖x‖) ^ (m + 1)) (k := m + 1)
      (hf.continuous.comp (by fun_prop)) fun z ↦
        (hf.norm_le_mul_one_add_norm_pow_succ hf₁ _).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    exact hpath (mem_Ioi.2 (half_lt_self ht)) z
  · -- The bound on the derivative.
    refine ((fderiv ℝ f _).le_opNorm _).trans ?_
    calc ‖fderiv ℝ f _‖ * _ ≤
          C * ((2 + ‖x‖) * (1 + ‖z‖)) ^ m * ((‖x‖ + κ⁻¹) * (1 + ‖z‖)) := by
          gcongr
          · exact (hf₁ _).trans (by gcongr; exact hpath hs z)
          · exact norm_mehlerVelocity_le x z ht hs
      _ = _ := by rw [mul_pow]; ring

/-- The displacement `y - a` grows at most linearly in `y`. -/
private theorem norm_sub_le_one_add_norm_mul {E : Type*} [SeminormedAddCommGroup E] (a y : E) :
    ‖y - a‖ ≤ (1 + ‖a‖) * (1 + ‖y‖) ^ 1 := by
  rw [pow_one]
  exact (norm_sub_le _ _).trans (by nlinarith [norm_nonneg y, norm_nonneg a])

/-- If `Df` is continuous and grows at most polynomially, then `y ↦ Df(y) (g y)` is integrable
against every kernel law `ouKernel t x`, for every continuous `g` of polynomial growth. -/
private theorem integrable_fderiv_apply_ouKernel {f : EuclideanSpace ℝ ι → ℝ}
    (hDf : Continuous (fderiv ℝ f)) {C : ℝ} {m : ℕ}
    (hf₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Continuous g) {D : ℝ} {k : ℕ}
    (hgD : ∀ y, ‖g y‖ ≤ D * (1 + ‖y‖) ^ k) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    Integrable (fun y ↦ fderiv ℝ f y (g y)) (ouKernel t x) :=
  IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow (C := C * D) (m := m + k)
    (hDf.clm_apply hg).aestronglyMeasurable fun y ↦ ((fderiv ℝ f y).le_opNorm _).trans
      ((mul_le_mul (hf₁ y) (hgD y) (norm_nonneg _) ((norm_nonneg _).trans (hf₁ y))).trans_eq
        (by ring))

/-- The second derivative `D²f` is measurable, and its norm is that of `iteratedFDeriv ℝ 2 f`; so
`‖iteratedFDeriv ℝ 2 f‖` and `Δ f` are integrable against every kernel law `ouKernel t x` if
`‖D²f(y)‖ ≤ C (1 + ‖y‖) ^ m`. -/
private theorem integrable_norm_iteratedFDeriv_two_ouKernel {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ}
    {m : ℕ} (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Integrable (fun y ↦ ‖iteratedFDeriv ℝ 2 f y‖) (ouKernel t x) ∧
      Integrable (Δ f) (ouKernel t x) := by
  have hnorm (y : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 2 f y‖ = ‖fderiv ℝ (fderiv ℝ f) y‖ := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  have hD2 : Measurable (fderiv ℝ (fderiv ℝ f)) := measurable_fderiv ℝ (fderiv ℝ f)
  refine ⟨IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow
      (by simp_rw [hnorm]; exact hD2.norm.aestronglyMeasurable)
      fun y ↦ (norm_norm _).trans_le (hf₂ y),
    IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow
      (by rw [funext (laplacian_eq_traceL f)]; exact (traceL.continuous.measurable.comp
        hD2).aestronglyMeasurable) fun y ↦
        (norm_laplacian_le_norm_iteratedFDeriv_two f y).trans
          ((mul_le_mul_of_nonneg_left (hf₂ y) (by positivity)).trans_eq (mul_assoc _ _ _).symm)⟩

/-- **Stein's identity for the Ornstein–Uhlenbeck kernel.** If `Df` is differentiable and
`‖D²f(y)‖ ≤ C (1 + ‖y‖) ^ m` for every `y`, then for `t ≥ 0` the derivative of `f` along the
displacement `y - e^(-t) • x` from the mean of `ouKernel t x = N(e^(-t) • x, (1 - e^(-2t)) I)`
averages to the variance times the average of the Laplacian:
`∫ Df(y) (y - e^(-t) • x) d(ouKernel t x) = (1 - e^(-2t)) P_t (Δ f) x`.

For `t < 0` the kernel is the point mass at `e^(-t) • x`, the left side is `0`, and the identity
fails. -/
theorem integral_fderiv_sub_ouKernel {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ (fderiv ℝ f)) {C : ℝ} {m : ℕ}
    (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ ι) :
    ∫ y, fderiv ℝ f y (y - Real.exp (-t) • x) ∂ouKernel t x =
      (1 - Real.exp (-2 * t)) * ouSemigroup t (Δ f) x := by
  classical
  set ρ := Real.exp (-t)
  set v := 1 - Real.exp (-2 * t)
  have hv : 0 ≤ v := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hint := integrable_norm_iteratedFDeriv_two_ouKernel hf₂ t x
  -- The displacement from the mean costs one more power of `1 + ‖y‖` in the bound on `Df`.
  have hcen : Integrable (fun y ↦ ‖y - ρ • x‖ * ‖fderiv ℝ f y‖) (ouKernel t x) :=
    IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow
      ((continuous_id.sub continuous_const).norm.mul hf.continuous.norm).aestronglyMeasurable
      (norm_mul_le_mul_one_add_norm_pow_add
        (fun y ↦ (norm_norm _).trans_le (norm_sub_le_one_add_norm_mul (ρ • x) y))
        fun y ↦ (norm_norm _).trans_le (hf.norm_fderiv_le_mul_one_add_norm_pow_succ hf₂ y))
  rw [ouSemigroup_def, ouKernel_apply] at *
  exact integral_fderiv_sub_eq_mul_integral_laplacian_multivariateGaussian hv hf hcen hint.1

/-- **The semigroup applied to the generator.** If `Df` is differentiable and
`‖D²f(y)‖ ≤ C (1 + ‖y‖) ^ m` for every `y`, then for `t ≥ 0`,
`P_t (L f) x = e^(-2t) P_t (Δ f) x - e^(-t) P_t (Df(·) x) x`.
Stein's identity `TauCeti.Probability.integral_fderiv_sub_ouKernel` turns the average of the drift
`Df(y) y` into `(1 - e^(-2t)) P_t (Δ f) x + e^(-t) P_t (Df(·) x) x`. -/
theorem ouSemigroup_ouGenerator_eq {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Differentiable ℝ (fderiv ℝ f)) {C : ℝ} {m : ℕ}
    (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ ι) :
    ouSemigroup t (ouGenerator f) x = Real.exp (-2 * t) * ouSemigroup t (Δ f) x -
      Real.exp (-t) * ouSemigroup t (fun y ↦ fderiv ℝ f y x) x := by
  set ρ := Real.exp (-t)
  have hf₁ := hf.norm_fderiv_le_mul_one_add_norm_pow_succ hf₂
  -- The three averages are of functions of polynomial growth.
  have hB : Integrable (fun y ↦ fderiv ℝ f y x) (ouKernel t x) :=
    integrable_fderiv_apply_ouKernel hf.continuous hf₁ (g := fun _ ↦ x) continuous_const
      (D := ‖x‖) (k := 0) (fun _ ↦ by simp) t x
  have hS : Integrable (fun y ↦ fderiv ℝ f y (y - ρ • x)) (ouKernel t x) :=
    integrable_fderiv_apply_ouKernel hf.continuous hf₁ (by fun_prop)
      (norm_sub_le_one_add_norm_mul (ρ • x)) t x
  have hA : Integrable (Δ f) (ouKernel t x) :=
    (integrable_norm_iteratedFDeriv_two_ouKernel hf₂ t x).2
  -- `L f y = Δ f y - (Df(y) (y - ρ • x) + ρ Df(y) x)`.
  have hL (y : EuclideanSpace ℝ ι) : ouGenerator f y =
      Δ f y - (fderiv ℝ f y (y - ρ • x) + ρ * fderiv ℝ f y x) := by
    rw [ouGenerator_eq_laplacian_sub_fderiv, map_sub, map_smul, smul_eq_mul, sub_add_cancel]
  have hSB : Integrable (fun y ↦ fderiv ℝ f y (y - ρ • x) + ρ * fderiv ℝ f y x) (ouKernel t x) :=
    hS.add (hB.const_mul ρ)
  simp_rw [ouSemigroup_def, hL]
  rw [integral_sub hA hSB, integral_add hS (hB.const_mul ρ),
    integral_const_mul, integral_fderiv_sub_ouKernel hf hf₂ ht x, ouSemigroup_def]
  ring

/-- The derivative of Mehler's form at a time `t > 0`, written as an integral against
`ouKernel t x = N(e^(-t) • x, σ_t² I)`, is `P_t (L f) x`: Stein's identity
`E[Df(y) (y - e^(-t) • x)] = σ_t² E[Δ f(y)]` and `e^(-2t) + σ_t² = 1`. -/
private theorem integral_ouKernel_fderiv_eq_ouSemigroup_ouGenerator {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) {C₁ C₂ : ℝ} {m₁ m₂ : ℕ}
    (hf₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ C₁ * (1 + ‖y‖) ^ m₁)
    (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C₂ * (1 + ‖y‖) ^ m₂) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    ∫ y, (-Real.exp (-t) * fderiv ℝ f y x + Real.exp (-2 * t) / (1 - Real.exp (-2 * t)) *
        fderiv ℝ f y (y - Real.exp (-t) • x)) ∂ouKernel t x =
      ouSemigroup t (ouGenerator f) x := by
  have hv : 0 < 1 - Real.exp (-2 * t) := Real.one_sub_exp_neg_two_mul_pos ht
  have hf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hDf : Continuous (fderiv ℝ f) := hf'.continuous
  have hB := integrable_fderiv_apply_ouKernel hDf hf₁ (g := fun _ ↦ x) continuous_const
    (D := ‖x‖) (k := 0) (fun _ ↦ by simp) t x
  have hS := integrable_fderiv_apply_ouKernel hDf hf₁ (by fun_prop)
    (norm_sub_le_one_add_norm_mul (Real.exp (-t) • x)) t x
  rw [integral_add (hB.const_mul _) (hS.const_mul _), integral_const_mul, integral_const_mul,
    integral_fderiv_sub_ouKernel hf' hf₂ ht.le x, ouSemigroup_ouGenerator_eq hf' hf₂ ht.le x,
    ← ouSemigroup_def, ← mul_assoc (_ / _), div_mul_cancel₀ _ hv.ne']
  ring

/-- At a time `t > 0` the derivative of Mehler's form is `P_t (L f) x`. -/
private theorem integral_fderiv_mehler_eq_ouSemigroup_ouGenerator {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) {C₁ C₂ : ℝ} {m₁ m₂ : ℕ}
    (hf₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ C₁ * (1 + ‖y‖) ^ m₁)
    (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C₂ * (1 + ‖y‖) ^ m₂) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    ∫ z, fderiv ℝ f (Real.exp (-t) • x + √(1 - Real.exp (-2 * t)) • z)
        ((-Real.exp (-t)) • x + (Real.exp (-2 * t) / √(1 - Real.exp (-2 * t))) • z)
        ∂stdGaussian (EuclideanSpace ℝ ι) =
      ouSemigroup t (ouGenerator f) x := by
  set ρ := Real.exp (-t)
  set e := Real.exp (-2 * t)
  set v := 1 - e
  set σ := √v
  have hv : 0 < v := Real.one_sub_exp_neg_two_mul_pos ht
  have hσ : σ ^ 2 = v := Real.sq_sqrt hv.le
  have hσ0 : σ ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  -- The integrand is `H (ρ • x + σ • z)` for `H y = -ρ Df(y) x + (e / v) Df(y) (y - ρ • x)`,
  -- since `σ • z = (ρ • x + σ • z) - ρ • x` and `(e / v) σ = e / σ`.
  have hH (z : EuclideanSpace ℝ ι) : fderiv ℝ f (ρ • x + σ • z) ((-ρ) • x + (e / σ) • z) =
      -ρ * fderiv ℝ f (ρ • x + σ • z) x +
        e / v * fderiv ℝ f (ρ • x + σ • z) (ρ • x + σ • z - ρ • x) := by
    have hc : e / v * σ = e / σ := by
      rw [← hσ]
      field_simp
    simp only [add_sub_cancel_left, map_add, map_smul, smul_eq_mul]
    rw [← hc]
    ring
  rw [← integral_ouKernel_fderiv_eq_ouSemigroup_ouGenerator hf hf₁ hf₂ ht x,
    integral_congr_ae (.of_forall hH)]
  set H := fun y ↦ -ρ * fderiv ℝ f y x + e / v * fderiv ℝ f y (y - ρ • x)
  exact (integral_ouKernel_eq_integral_stdGaussian t H x).symm

/-- **The backward equation of the Ornstein–Uhlenbeck semigroup at positive times.** If `f` is
`C²` and `‖D²f(y)‖ ≤ C (1 + ‖y‖) ^ m` for every `y`, then for `t > 0` the function `s ↦ P_s f x`
has derivative `P_t (L f) x` at `t`. -/
theorem hasDerivAt_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    {m : ℕ} (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ ouSemigroup s f x) (ouSemigroup t (ouGenerator f) x) t := by
  have hf₁ := ((hf.fderiv_right (m := 1) le_rfl).differentiable
    one_ne_zero).norm_fderiv_le_mul_one_add_norm_pow_succ hf₂
  rw [← integral_fderiv_mehler_eq_ouSemigroup_ouGenerator hf hf₁ hf₂ ht x]
  simp_rw [ouSemigroup_def, integral_ouKernel_eq_integral_stdGaussian]
  exact hasDerivAt_integral_mehler (hf.differentiable two_ne_zero)
    (hf.continuous_fderiv two_ne_zero) hf₁ ht x

/-- **The backward equation of the Ornstein–Uhlenbeck semigroup.** If `f` is `C²` and
`‖D²f(y)‖ ≤ C (1 + ‖y‖) ^ m` for every `y`, then for `t ≥ 0` the function `s ↦ P_s f x` has
derivative `P_t (L f) x` at `t` within `[0, ∞)`. For `t > 0` this is the two-sided derivative,
and at `t = 0` it is the right derivative `L f x`. -/
theorem hasDerivWithinAt_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    {C : ℝ} {m : ℕ} (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ}
    (ht : 0 ≤ t) (x : EuclideanSpace ℝ ι) :
    HasDerivWithinAt (fun s ↦ ouSemigroup s f x) (ouSemigroup t (ouGenerator f) x) (Ici 0) t := by
  rcases ht.lt_or_eq with ht | rfl
  · exact (hasDerivAt_ouSemigroup hf hf₂ ht x).hasDerivWithinAt
  -- At `t = 0`, the derivative on `(0, ∞)` extends to a right derivative, since `s ↦ P_s f x`
  -- and `s ↦ P_s (L f) x` are continuous: `f` and `L f` grow at most polynomially.
  have hf₁ := ((hf.fderiv_right (m := 1) le_rfl).differentiable
    one_ne_zero).norm_fderiv_le_mul_one_add_norm_pow_succ hf₂
  have hd (s : ℝ) (hs : s ∈ Ioi 0) := hasDerivAt_ouSemigroup hf hf₂ hs x
  refine hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (continuous_ouSemigroup_apply hf.continuous
      ((hf.differentiable two_ne_zero).norm_le_mul_one_add_norm_pow_succ hf₁) x).continuousWithinAt
    self_mem_nhdsWithin ?_
  exact (((continuous_ouSemigroup_apply hf.continuous_ouGenerator (norm_ouGenerator_le hf₁ hf₂)
    x).tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hd s hs).deriv.symm)

end TauCeti.Probability
