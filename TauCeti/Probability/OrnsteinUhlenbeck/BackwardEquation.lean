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
`P_t (L f) x` (a right derivative at `t = 0`), where `L f = Δ f - ⟪x, ∇ f⟫` is the
Ornstein–Uhlenbeck generator. Since `P_0` is the identity, the right derivative at `t = 0` is
`L f x`.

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

* `TauCeti.Probability.continuous_ouSemigroup_apply`: for a continuous `g` of at most polynomial
  growth, `t ↦ P_t g x` is continuous.
* `TauCeti.Probability.hasDerivAt_ouSemigroup`: for `t > 0`, `t ↦ P_t f x` has derivative
  `P_t (L f) x`.
* `TauCeti.Probability.hasDerivWithinAt_ouSemigroup`: for `t ≥ 0`, the same derivative within
  `[t, ∞)`; at `t = 0` it is the right derivative `P_0 (L f) x = L f x`.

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

/-- Along the Mehler path `s ↦ e^(-s) • x + σ_s • z`, `σ_s = √(1 - e^(-2s)) ≤ 1`, the polynomial
weight `1 + ‖·‖` splits into a weight in `x` times a weight in `z`. -/
private theorem one_add_norm_mehlerPath_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (x z : E) :
    1 + ‖Real.exp (-s) • x + √(1 - Real.exp (-2 * s)) • z‖ ≤
      (1 + Real.exp (-s) * ‖x‖) * (1 + ‖z‖) := by
  have h := norm_add_le (Real.exp (-s) • x) (√(1 - Real.exp (-2 * s)) • z)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  have hσ : √(1 - Real.exp (-2 * s)) * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z)
    ((Real.sqrt_le_sqrt (by linarith [Real.exp_pos (-2 * s)])).trans_eq Real.sqrt_one)
  nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos (-s)).le (norm_nonneg x)) (norm_nonneg z)]

/-- **Continuity in time of the Ornstein–Uhlenbeck semigroup.** If `g` is continuous and
`‖g y‖ ≤ D (1 + ‖y‖) ^ k` for every `y`, then `t ↦ P_t g x` is continuous on `ℝ`. -/
theorem continuous_ouSemigroup_apply {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) {D : ℝ}
    {k : ℕ} (hgD : ∀ y, ‖g y‖ ≤ D * (1 + ‖y‖) ^ k) (x : EuclideanSpace ℝ ι) :
    Continuous fun t ↦ ouSemigroup t g x := by
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hgD 0)
  simp_rw [ouSemigroup_eq_integral_stdGaussian]
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  -- Near `t₀` the signal level `e^(-t)` stays below `R = e^(1 - t₀)` and the noise level `σ_t`
  -- below `1`, so the integrand is dominated by a polynomial weight in `z`.
  set R := Real.exp (1 - t₀)
  refine continuousAt_of_dominated (bound := fun z ↦ D * (1 + R * ‖x‖) ^ k * (1 + ‖z‖) ^ k)
    (.of_forall fun t ↦ (hg.comp (by fun_prop)).aestronglyMeasurable) ?_ ?_
    (.of_forall fun z ↦ (hg.comp (by fun_prop)).continuousAt)
  · filter_upwards [Ioi_mem_nhds (show t₀ - 1 < t₀ by linarith)] with t ht
    refine .of_forall fun z ↦ (hgD _).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    refine (one_add_norm_mehlerPath_le t x z).trans ?_
    gcongr
    exact Real.exp_le_exp.2 (by linarith [mem_Ioi.1 ht])
  · exact memLp_one_iff_integrable.1 (IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le
      (g := fun z : EuclideanSpace ℝ ι ↦ D * (1 + R * ‖x‖) ^ k * (1 + ‖z‖) ^ k)
      (by fun_prop) (fun z ↦ by rw [Real.norm_of_nonneg (by positivity)]) ENNReal.one_ne_top)

/-- The velocity of the Mehler path `s ↦ e^(-s) • x + σ_s • z`, `σ_s = √(1 - e^(-2s))`, at a time
`s > 0`. -/
private theorem hasDerivAt_mehlerPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x z : E) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ Real.exp (-s) • x + √(1 - Real.exp (-2 * s)) • z)
      ((-Real.exp (-s)) • x + (Real.exp (-2 * s) / √(1 - Real.exp (-2 * s))) • z) s := by
  have hne : 1 - Real.exp (-2 * s) ≠ 0 := (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))).ne'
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
      (‖x‖ + (√(1 - Real.exp (-t)))⁻¹) * (1 + ‖z‖) := by
  set κ := √(1 - Real.exp (-t))
  have hκ : 0 < κ := Real.sqrt_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  have h₁ : |Real.exp (-2 * s) / √(1 - Real.exp (-2 * s))| ≤ κ⁻¹ := by
    rw [abs_of_nonneg (by positivity), ← one_div]
    gcongr
    · exact Real.exp_le_one_iff.2 (by linarith)
    · exact Real.sqrt_le_sqrt (by linarith [Real.exp_le_exp.2 (show -2 * s ≤ -t by linarith)])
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
  set κ := √(1 - Real.exp (-t))
  -- Along the Mehler path, a polynomial weight in the point is a polynomial weight in `z`.
  have hpath {s : ℝ} (hs : s ∈ Ioi (t / 2)) (z : EuclideanSpace ℝ ι) :
      1 + ‖Real.exp (-s) • x + √(1 - Real.exp (-2 * s)) • z‖ ≤ (1 + ‖x‖) * (1 + ‖z‖) := by
    refine (one_add_norm_mehlerPath_le s x z).trans ?_
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg x) (Real.exp_le_one_iff.2 (by linarith [mem_Ioi.1 hs]))
  have hint {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) {D : ℝ} {k : ℕ}
      (h : ∀ z, ‖g z‖ ≤ D * (1 + ‖z‖) ^ k) : Integrable g (stdGaussian (EuclideanSpace ℝ ι)) :=
    memLp_one_iff_integrable.1 (IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le
      hg.aestronglyMeasurable h ENNReal.one_ne_top)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t)
    (F' := fun s z ↦ fderiv ℝ f (Real.exp (-s) • x + √(1 - Real.exp (-2 * s)) • z)
      ((-Real.exp (-s)) • x + (Real.exp (-2 * s) / √(1 - Real.exp (-2 * s))) • z))
    (bound := fun z ↦ C * (1 + ‖x‖) ^ m * (‖x‖ + κ⁻¹) * (1 + ‖z‖) ^ (m + 1))
    (Ioi_mem_nhds (half_lt_self ht))
    (.of_forall fun s ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable) ?_
    ((hf'.comp (by fun_prop)).clm_apply (by fun_prop)).aestronglyMeasurable
    (.of_forall fun z s hs ↦ ?_)
    (hint (D := C * (1 + ‖x‖) ^ m * (‖x‖ + κ⁻¹)) (k := m + 1) (by fun_prop) fun z ↦ ?_)
    (.of_forall fun z s hs ↦ (hf _).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_mehlerPath x z (by linarith [mem_Ioi.1 hs])))).2
  · -- The integrand at time `t` has polynomial growth in `z`.
    refine hint (D := (‖f 0‖ + C) * (1 + ‖x‖) ^ (m + 1)) (k := m + 1)
      (hf.continuous.comp (by fun_prop)) fun z ↦
        (hf.norm_le_mul_one_add_norm_pow_succ hf₁ _).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    exact hpath (mem_Ioi.2 (half_lt_self ht)) z
  · -- The bound on the derivative.
    refine ((fderiv ℝ f _).le_opNorm _).trans ?_
    calc ‖fderiv ℝ f _‖ * _ ≤ C * ((1 + ‖x‖) * (1 + ‖z‖)) ^ m * ((‖x‖ + κ⁻¹) * (1 + ‖z‖)) := by
          gcongr
          · exact (hf₁ _).trans (by gcongr; exact hpath hs z)
          · exact norm_mehlerVelocity_le x z ht hs
      _ = _ := by rw [mul_pow]; ring
  · rw [Real.norm_of_nonneg (by positivity)]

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
  classical
  set ρ := Real.exp (-t)
  set e := Real.exp (-2 * t)
  set v := 1 - e
  have hv : 0 < v := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  set N := multivariateGaussian (ρ • x) (v • (1 : Matrix ι ι ℝ))
  have hN : ouKernel t x = N := ouKernel_apply t x
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv two_ne_zero
  have hint {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) {D : ℝ} {k : ℕ}
      (h : ∀ y, ‖g y‖ ≤ D * (1 + ‖y‖) ^ k) : Integrable g N :=
    memLp_one_iff_integrable.1 (IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le
      hg.aestronglyMeasurable h ENNReal.one_ne_top)
  -- The integrands below have polynomial growth, so they are integrable for `N`.
  have hcen (y : EuclideanSpace ℝ ι) : ‖y - ρ • x‖ * ‖fderiv ℝ f y‖ ≤
      C₁ * (1 + ‖ρ • x‖) * (1 + ‖y‖) ^ (m₁ + 1) := by
    have h : ‖y - ρ • x‖ ≤ (1 + ‖ρ • x‖) * (1 + ‖y‖) :=
      (norm_sub_le _ _).trans (by nlinarith [norm_nonneg y, norm_nonneg (ρ • x)])
    calc _ ≤ (1 + ‖ρ • x‖) * (1 + ‖y‖) * (C₁ * (1 + ‖y‖) ^ m₁) :=
          mul_le_mul h (hf₁ y) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hB : Integrable (fun y ↦ fderiv ℝ f y x) N :=
    hint (D := C₁ * ‖x‖) (k := m₁) (hDf.clm_apply continuous_const) fun y ↦
      ((fderiv ℝ f y).le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right (hf₁ y) (norm_nonneg x)).trans_eq (by ring))
  have hS : Integrable (fun y ↦ fderiv ℝ f y (y - ρ • x)) N :=
    hint (hDf.clm_apply (by fun_prop)) fun y ↦ ((fderiv ℝ f y).le_opNorm _).trans
      ((mul_comm _ _).trans_le (hcen y))
  have hA : Integrable (Δ f) N :=
    hint hf.continuous_laplacian fun y ↦ (norm_laplacian_le_norm_iteratedFDeriv_two f y).trans
      ((mul_le_mul_of_nonneg_left (hf₂ y) (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  have hstein : ∫ y, fderiv ℝ f y (y - ρ • x) ∂N = v * ∫ y, Δ f y ∂N :=
    integral_fderiv_sub_eq_mul_integral_laplacian_multivariateGaussian hv.le
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero)
    (hint ((continuous_id.sub continuous_const).norm.mul hDf.norm) fun y ↦
      (Real.norm_of_nonneg (by positivity)).trans_le (hcen y))
    (hint (hf.continuous_iteratedFDeriv le_rfl).norm fun y ↦ (norm_norm _).trans_le (hf₂ y))
  -- `L f y = Δ f y - Df(y) (y - ρ • x) - ρ Df(y) x`.
  have hL (y : EuclideanSpace ℝ ι) : ouGenerator f y =
      Δ f y - (fderiv ℝ f y (y - ρ • x) + ρ * fderiv ℝ f y x) := by
    rw [ouGenerator_eq_laplacian_sub_fderiv, map_sub, map_smul, smul_eq_mul, sub_add_cancel]
  have hSB : Integrable (fun y ↦ fderiv ℝ f y (y - ρ • x) + ρ * fderiv ℝ f y x) N :=
    hS.add (hB.const_mul ρ)
  simp_rw [hN, ouSemigroup_def, hN, hL]
  rw [integral_add (hB.const_mul _) (hS.const_mul _), integral_sub hA hSB,
    integral_add hS (hB.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hstein]
  field_simp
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
  have hv : 0 < v := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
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
    rw [add_sub_cancel_left, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← hc]
    ring
  rw [← integral_ouKernel_fderiv_eq_ouSemigroup_ouGenerator hf hf₁ hf₂ ht x,
    integral_congr_ae (.of_forall hH)]
  set H := fun y ↦ -ρ * fderiv ℝ f y x + e / v * fderiv ℝ f y (y - ρ • x)
  exact ((ouSemigroup_def t H x).symm.trans (ouSemigroup_eq_integral_stdGaussian t H x)).symm

/-- The Ornstein–Uhlenbeck generator of a function whose first and second derivatives grow at most
polynomially grows at most polynomially. -/
private theorem norm_ouGenerator_le {f : EuclideanSpace ℝ ι → ℝ} {C₁ C₂ : ℝ} {m : ℕ}
    (hf₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ C₁ * (1 + ‖y‖) ^ (m + 1))
    (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C₂ * (1 + ‖y‖) ^ m) (y : EuclideanSpace ℝ ι) :
    ‖ouGenerator f y‖ ≤
      (Module.finrank ℝ (EuclideanSpace ℝ ι) * C₂ + C₁) * (1 + ‖y‖) ^ (m + 2) := by
  have hC₁ : 0 ≤ C₁ := by simpa using (norm_nonneg _).trans (hf₁ 0)
  have hC₂ : 0 ≤ C₂ := by simpa using (norm_nonneg _).trans (hf₂ 0)
  have hy : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have hΔ := (norm_laplacian_le_norm_iteratedFDeriv_two f y).trans
    (mul_le_mul_of_nonneg_left (hf₂ y) (Nat.cast_nonneg _))
  have hD : ‖fderiv ℝ f y y‖ ≤ C₁ * (1 + ‖y‖) ^ (m + 1) * ‖y‖ :=
    ((fderiv ℝ f y).le_opNorm y).trans (by gcongr; exact hf₁ y)
  have h₁ : (1 + ‖y‖) ^ m ≤ (1 + ‖y‖) ^ (m + 2) := pow_le_pow_right₀ hy (by omega)
  have h₂ : (1 + ‖y‖) ^ (m + 1) * ‖y‖ ≤ (1 + ‖y‖) ^ (m + 2) := by
    rw [pow_succ _ (m + 1)]
    gcongr
    linarith
  rw [ouGenerator_eq_laplacian_sub_fderiv]
  refine (norm_sub_le _ _).trans ?_
  calc _ ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) * C₂ * (1 + ‖y‖) ^ m +
        C₁ * ((1 + ‖y‖) ^ (m + 1) * ‖y‖) := by
        rw [← mul_assoc C₁]
        exact add_le_add (hΔ.trans_eq (mul_assoc _ _ _).symm) hD
    _ ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) * C₂ * (1 + ‖y‖) ^ (m + 2) +
        C₁ * (1 + ‖y‖) ^ (m + 2) := by gcongr
    _ = _ := by ring

/-- **The backward equation of the Ornstein–Uhlenbeck semigroup at positive times.** If `f` is
`C²` and `‖D²f(y)‖ ≤ C (1 + ‖y‖) ^ m` for every `y`, then for `t > 0` the function `s ↦ P_s f x`
has derivative `P_t (L f) x` at `t`. -/
theorem hasDerivAt_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    {m : ℕ} (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ ouSemigroup s f x) (ouSemigroup t (ouGenerator f) x) t := by
  have hf₁ := ((hf.fderiv_right (m := 1) le_rfl).differentiable
    one_ne_zero).norm_le_mul_one_add_norm_pow_succ fun y ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hf₂ y
  rw [← integral_fderiv_mehler_eq_ouSemigroup_ouGenerator hf hf₁ hf₂ ht x]
  simp_rw [ouSemigroup_eq_integral_stdGaussian]
  exact hasDerivAt_integral_mehler (hf.differentiable two_ne_zero)
    (hf.continuous_fderiv two_ne_zero) hf₁ ht x

/-- **The backward equation of the Ornstein–Uhlenbeck semigroup.** If `f` is `C²` and
`‖D²f(y)‖ ≤ C (1 + ‖y‖) ^ m` for every `y`, then for `t ≥ 0` the function `s ↦ P_s f x` has
derivative `P_t (L f) x` at `t` within `[t, ∞)`. At `t = 0` this is the right derivative
`L f x`. -/
theorem hasDerivWithinAt_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    {C : ℝ} {m : ℕ} (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ}
    (ht : 0 ≤ t) (x : EuclideanSpace ℝ ι) :
    HasDerivWithinAt (fun s ↦ ouSemigroup s f x) (ouSemigroup t (ouGenerator f) x) (Ici t) t := by
  rcases ht.lt_or_eq with ht | rfl
  · exact (hasDerivAt_ouSemigroup hf hf₂ ht x).hasDerivWithinAt
  -- At `t = 0`, the derivative on `(0, ∞)` extends to a right derivative, since `s ↦ P_s f x`
  -- and `s ↦ P_s (L f) x` are continuous: `f` and `L f` grow at most polynomially.
  have hf₁ := ((hf.fderiv_right (m := 1) le_rfl).differentiable
    one_ne_zero).norm_le_mul_one_add_norm_pow_succ fun y ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hf₂ y
  have hL : Continuous (ouGenerator f) := by
    rw [show ouGenerator f = fun y ↦ Δ f y - fderiv ℝ f y y from
      funext (ouGenerator_eq_laplacian_sub_fderiv f)]
    exact hf.continuous_laplacian.sub ((hf.continuous_fderiv two_ne_zero).clm_apply continuous_id)
  have hd (s : ℝ) (hs : s ∈ Ioi 0) := hasDerivAt_ouSemigroup hf hf₂ hs x
  refine hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (continuous_ouSemigroup_apply hf.continuous
      ((hf.differentiable two_ne_zero).norm_le_mul_one_add_norm_pow_succ hf₁) x).continuousWithinAt
    self_mem_nhdsWithin ?_
  exact (((continuous_ouSemigroup_apply hL (norm_ouGenerator_le hf₁ hf₂) x).tendsto 0).mono_left
    nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hd s hs).deriv.symm)

end TauCeti.Probability
