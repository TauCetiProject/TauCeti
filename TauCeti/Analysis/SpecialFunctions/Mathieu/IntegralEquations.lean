/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Mathieu.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Mathieu.Translations

/-!
# Integral equations for solutions of Mathieu's equation

Let `q = h²` with `h ∈ ℂ`, and let `w` be a solution of Mathieu's equation
`w'' + (a - 2q cos 2z) w = 0` that satisfies one of the four pairs of boundary conditions
`w'(0) = 0` or `w(0) = 0`, and `w'(π/2) = 0` or `w(π/2) = 0`. Then `w` solves two homogeneous
integral equations `∫_0^{π/2} K(z, t) w(t) dt = λ w(z)` with elementary kernels (DLMF 28.10.1 to
28.10.8), and `λ` is explicit in terms of `w`. The boundary conditions say that `w` is even or odd
and has period or antiperiod `π`; see
`TauCeti/Analysis/SpecialFunctions/Mathieu/Reflection.lean`. They are those of the Mathieu
functions `ce_{2n}`, `ce_{2n+1}`, `se_{2n+1}` and `se_{2n+2}`.

## Main results

* `TauCeti.IsMathieuSolution.integral_deriv_deriv_add_mul`: Green's identity on a real interval
  for a solution and an entire function.
* `TauCeti.IsMathieuSolution.intervalIntegral_mul`: the kernel criterion. If `K` is
  entire, `K_zz - 2q cos 2z K = K_tt - 2q cos 2t K` and `K_t w - K w'` takes the same value at both
  ends of the interval, then `z ↦ ∫ K(z, t) w(t) dt` solves the equation that `w` solves.
* For `w'(0) = 0` and `w'(π/2) = 0`, as for `ce_{2n}`:
  `TauCeti.IsMathieuSolution.integral_cos_cos_mul_cos` (DLMF 28.10.1) and
  `TauCeti.IsMathieuSolution.integral_cosh_sin_mul_sin` (DLMF 28.10.2).
* For `w'(0) = 0` and `w(π/2) = 0`, as for `ce_{2n+1}`:
  `TauCeti.IsMathieuSolution.integral_sin_cos_mul_cos` (DLMF 28.10.3) and
  `TauCeti.IsMathieuSolution.integral_cos_mul_cos_mul_cosh_sin_mul_sin` (DLMF 28.10.4).
* For `w(0) = 0` and `w'(π/2) = 0`, as for `se_{2n+1}`:
  `TauCeti.IsMathieuSolution.integral_sinh_sin_mul_sin` (DLMF 28.10.5) and
  `TauCeti.IsMathieuSolution.integral_sin_mul_sin_mul_cos_cos_mul_cos` (DLMF 28.10.6).
* For `w(0) = 0` and `w(π/2) = 0`, as for `se_{2n+2}`:
  `TauCeti.IsMathieuSolution.integral_sin_mul_sin_mul_sin_cos_mul_cos` (DLMF 28.10.7) and
  `TauCeti.IsMathieuSolution.integral_cos_mul_cos_mul_sinh_sin_mul_sin` (DLMF 28.10.8).

## Implementation notes

In DLMF the integrals carry a factor `2/π`, and `λ` is written with the lowest Fourier coefficient
of `w`. For the four classes above these coefficients are
`A_0 = (2/π) ∫_0^{π/2} w`, `A_1 = (4/π) ∫_0^{π/2} cos t w(t) dt`,
`B_1 = (4/π) ∫_0^{π/2} sin t w(t) dt` and `B_2 = (8/π) ∫_0^{π/2} sin t cos t w(t) dt`. The
statements here use the integrals. They need no hypothesis `w ≠ 0`: a value or derivative of `w` in
a denominator is zero only if `w = 0`, and then both sides are zero.

The kernels `P(z) P(t) Φ(2h cos z cos t)`, with `P = 1` or `P = sin` and `Φ = cos` or `Φ = sin`,
are treated together. The integral is a solution whose Wronskian with `w` vanishes at `π/2`, so it
is a multiple of `w`. The four equations with `cosh` and `sinh` follow by the reflection
`z ↦ π/2 - z`, which changes `q` to `-q` and `h` to `i h`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §§19.21–19.22, pp. 407–409.
* *NIST Digital Library of Mathematical Functions*, §28.10(i), equations 28.10.1–28.10.8,
  <https://dlmf.nist.gov/28.10.i>.
* The kernel criterion and the identification of the constant at one point are adapted from
  B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, files
  `DLMF/Mathieu/IntegralEquationKernels.lean` and `DLMF/Mathieu/IntegralEquations.lean`, which
  treat the normalized Mathieu functions for real `h`.
-/

public section

open Complex MeasureTheory Set
open scoped Interval Real

namespace TauCeti

variable {a q h : ℂ} {w : ℂ → ℂ}

section Kernel

/-- **Green's identity for Mathieu's equation.** If `w` solves `w'' + (a - 2q cos 2z) w = 0` and `k`
is entire, then the integral of `(k'' + (a - 2q cos 2t) k) w` over a real interval is the difference
of the values of `k' w - k w'` at its ends. -/
theorem IsMathieuSolution.integral_deriv_deriv_add_mul (hw : IsMathieuSolution a q w) {k : ℂ → ℂ}
    (hk : Differentiable ℂ k) (α β : ℝ) :
    ∫ t in α..β, (deriv (deriv k) t + (a - 2 * q * cos (2 * t)) * k t) * w t =
      (deriv k β * w β - k β * deriv w β) - (deriv k α * w α - k α * deriv w α) := by
  have hwc := hw.differentiable.continuous
  have hkc := hk.continuous
  have hkc₂ := hk.deriv.deriv.continuous
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ deriv k t * w t - k t * deriv w t) (fun t _ ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  exact (((hk.deriv t).hasDerivAt.mul (hw.differentiable t).hasDerivAt).sub
    ((hk t).hasDerivAt.mul (hw.hasDerivAt_deriv t))).comp_ofReal.congr_deriv (by ring)

/-- **Kernel criterion for integral equations.** Let `w` solve Mathieu's equation with parameters
`a`, `q`, and let `K(z, t)` be an entire function of two complex variables with
`K_zz - 2q cos 2z K = K_tt - 2q cos 2t K` for `t` in the real interval with ends `α`, `β`. If
`K_t w - K w'` takes the same value at `t = α` and `t = β`, for every `z`, then
`z ↦ ∫ t in α..β, K(z, t) w(t)` solves the same equation as `w`. -/
theorem IsMathieuSolution.intervalIntegral_mul (hw : IsMathieuSolution a q w) {K : ℂ → ℂ → ℂ}
    {α β : ℝ} (hK : Differentiable ℂ (Function.uncurry K))
    (hpde : ∀ z, ∀ t ∈ [[α, β]],
      deriv (deriv fun z ↦ K z t) z - 2 * q * cos (2 * z) * K z t =
        deriv (deriv (K z)) t - 2 * q * cos (2 * t) * K z t)
    (hbd : ∀ z, deriv (K z) β * w β - K z β * deriv w β =
      deriv (K z) α * w α - K z α * deriv w α) :
    IsMathieuSolution a q fun z ↦ ∫ t in α..β, K z t * w t := by
  have hK' := hK
  replace hK : ContDiff ℂ 2 (Function.uncurry K) := hK.contDiff_of_finiteDimensional
  have hwc := hw.differentiable.continuous
  -- The partial derivatives of `K` in the first variable, as directional derivatives.
  have hK₁ : ContDiff ℂ 1 fun p : ℂ × ℂ ↦ fderiv ℂ (Function.uncurry K) p (1, 0) :=
    (hK.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hd₁ (z t : ℂ) : HasDerivAt (fun z ↦ K z t) (fderiv ℂ (Function.uncurry K) (z, t) (1, 0)) z :=
    hasDerivAt_slice_left (hK.differentiable (by norm_num) (z, t))
  have hK₂ : Continuous fun p : ℂ × ℂ ↦
      fderiv ℂ (fun p ↦ fderiv ℂ (Function.uncurry K) p (1, 0)) p (1, 0) :=
    (hK₁.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hd₂ (z t : ℂ) := hasDerivAt_slice_left (hK₁.differentiable (by norm_num) (z, t))
  set K₁ : ℂ × ℂ → ℂ := fun p ↦ fderiv ℂ (Function.uncurry K) p (1, 0)
  set K₂ : ℂ × ℂ → ℂ := fun p ↦ fderiv ℂ K₁ p (1, 0)
  have hdd (z t : ℂ) : deriv (deriv fun z ↦ K z t) z = K₂ (z, t) := by
    rw [funext fun z ↦ (hd₁ z t).deriv]
    exact (hd₂ z t).deriv
  have hc {L : ℂ × ℂ → ℂ} (hL : Continuous L) :
      Continuous (Function.uncurry fun (z : ℂ) (t : ℝ) ↦ L (z, t) * w t) :=
    (hL.comp (by fun_prop : Continuous fun p : ℂ × ℝ ↦ (p.1, (p.2 : ℂ)))).mul
      (by fun_prop : Continuous fun p : ℂ × ℝ ↦ w p.2)
  have hG₁ (z : ℂ) : HasDerivAt (fun z ↦ ∫ t in α..β, K z t * w t)
      (∫ t in α..β, K₁ (z, t) * w t) z :=
    intervalIntegral.hasDerivAt_integral_of_continuousOn_deriv Filter.univ_mem
      (hc hK.continuous).continuousOn (fun t _ z _ ↦ (hd₁ z t).mul_const _)
      (hc hK₁.continuous).continuousOn
  have hG₂ (z : ℂ) : HasDerivAt (fun z ↦ ∫ t in α..β, K₁ (z, t) * w t)
      (∫ t in α..β, K₂ (z, t) * w t) z :=
    intervalIntegral.hasDerivAt_integral_of_continuousOn_deriv Filter.univ_mem
      (hc hK₁.continuous).continuousOn (fun t _ z _ ↦ (hd₂ z t).mul_const _) (hc hK₂).continuousOn
  refine .mk (fun z ↦ (hG₁ z).differentiableAt) fun z ↦ ?_
  have hi₂ : IntervalIntegrable (fun t : ℝ ↦ K₂ (z, t) * w t) volume α β :=
    ((hc hK₂).comp (Continuous.prodMk_right z)).intervalIntegrable _ _
  have hi₀ : IntervalIntegrable (fun t : ℝ ↦ (a - 2 * q * cos (2 * z)) * (K z t * w t))
      volume α β :=
    (((hc hK.continuous).comp (Continuous.prodMk_right z)).const_mul _).intervalIntegrable _ _
  rw [funext fun z ↦ (hG₁ z).deriv, (hG₂ z).deriv, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi₂ hi₀]
  -- By the equation for `K`, the integrand is the one of Green's identity for `K z`.
  have h := hw.integral_deriv_deriv_add_mul (hK'.comp (by fun_prop : Differentiable ℂ (z, ·))) α β
  simp only [Function.comp_def, Function.uncurry_apply_pair] at h
  rw [← sub_eq_zero.2 (hbd z), ← h]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  linear_combination w t * (hpde z t ht - hdd z t)

end Kernel

section CosKernels

variable {P Q Φ Ψ : ℂ → ℂ} {ε : ℂ} {k : ℕ}

/-- The derivative in `z` of `Φ(2h cos z cos t)`, where `Φ' = Ψ`. -/
private lemma hasDerivAt_comp_mul_cos_mul_cos (hΦ : ∀ z, HasDerivAt Φ (Ψ z) z) (h z t : ℂ) :
    HasDerivAt (fun z ↦ Φ (2 * h * cos z * cos t))
      (-(2 * h * sin z * cos t) * Ψ (2 * h * cos z * cos t)) z := by
  have hu : HasDerivAt (fun z ↦ 2 * h * cos z * cos t) (2 * h * -sin z * cos t) z :=
    ((hasDerivAt_cos z).const_mul _).mul_const _
  exact ((hΦ _).comp z hu).congr_deriv (by ring)

/-- The first derivative in `z` of the kernel `P(z) P(t) Φ(2h cos z cos t)`, where `P' = Q` and
`Φ' = Ψ`. -/
private lemma hasDerivAt_cosKernel (hP : ∀ z, HasDerivAt P (Q z) z)
    (hΦ : ∀ z, HasDerivAt Φ (Ψ z) z) (h z t : ℂ) :
    HasDerivAt (fun z ↦ P z * P t * Φ (2 * h * cos z * cos t))
      (P t * (Q z * Φ (2 * h * cos z * cos t) -
        2 * h * cos t * (P z * sin z * Ψ (2 * h * cos z * cos t)))) z := by
  exact (((hP z).mul_const (P t)).fun_mul
    (hasDerivAt_comp_mul_cos_mul_cos hΦ h z t)).congr_deriv (by ring)

/-- The second derivative in `z` of the kernel `P(z) P(t) Φ(2h cos z cos t)`, where `P' = Q`,
`Q' = -ε P`, `Φ' = Ψ` and `Ψ' = -Φ`. -/
private lemma deriv_deriv_cosKernel (hP : ∀ z, HasDerivAt P (Q z) z)
    (hQ : ∀ z, HasDerivAt Q (-(ε * P z)) z) (hΦ : ∀ z, HasDerivAt Φ (Ψ z) z)
    (hΨ : ∀ z, HasDerivAt Ψ (-Φ z) z) (h z t : ℂ) :
    deriv (deriv fun z ↦ P z * P t * Φ (2 * h * cos z * cos t)) z =
      -(ε + (2 * h * sin z * cos t) ^ 2) * (P z * P t * Φ (2 * h * cos z * cos t)) -
        2 * h * P t * cos t * (2 * (Q z * sin z) + P z * cos z) * Ψ (2 * h * cos z * cos t) := by
  rw [funext fun z ↦ (hasDerivAt_cosKernel hP hΦ h z t).deriv]
  have hd := ((((hQ z).fun_mul (hasDerivAt_comp_mul_cos_mul_cos hΦ h z t)).fun_sub
    ((((hP z).fun_mul (hasDerivAt_sin z)).fun_mul
      (hasDerivAt_comp_mul_cos_mul_cos hΨ h z t)).const_mul (2 * h * cos t))).const_mul (P t))
  exact hd.deriv.trans (by ring)

/-- The two factors `P = 1` and `P = sin`, written as `sin ^ k` with `k ≤ 1`, and their derivatives
`Q`, with the properties that the kernels `P(z) P(t) Φ(2h cos z cos t)` need. -/
private lemma exists_eq_sin_pow (hk : k ≤ 1) : ∃ P Q : ℂ → ℂ, (∀ z, sin z ^ k = P z) ∧
    (∀ z, HasDerivAt P (Q z) z) ∧ (∀ z, HasDerivAt Q (-(k * P z)) z) ∧
    (∀ z t, Q z * sin z * (P t * cos t) = P z * cos z * (Q t * sin t)) ∧
    P (π / 2) = 1 ∧ Q (π / 2) = 0 ∧ P 0 = 0 ^ k ∧ Q 0 = k := by
  interval_cases k
  · exact ⟨fun _ ↦ 1, fun _ ↦ 0, by simp, fun z ↦ hasDerivAt_const z 1,
      fun z ↦ by simpa using hasDerivAt_const z (0 : ℂ), by simp, by simp, by simp, by simp,
      by simp⟩
  · exact ⟨sin, cos, by simp, hasDerivAt_sin, by simpa using hasDerivAt_cos,
      fun z t ↦ by ring, by simp, by simp, by simp, by simp⟩

/-- The integral with the kernel `P(z) P(t) Φ(2h cos z cos t)`, `P = sin ^ k`, solves Mathieu's
equation. The condition `h₀` is `w'(0) = 0` for `k = 0` and `w(0) = 0` for `k = 1`. -/
private lemma IsMathieuSolution.integral_cosKernel (hw : IsMathieuSolution a (h ^ 2) w)
    (hk : k ≤ 1) (hΦ : ∀ z, HasDerivAt Φ (Ψ z) z) (hΨ : ∀ z, HasDerivAt Ψ (-Φ z) z)
    (h₀ : k * w 0 = 0 ^ k * deriv w 0)
    (h₁ : Φ 0 * deriv w (π / 2) = 0) (h₂ : Ψ 0 * w (π / 2) = 0) :
    IsMathieuSolution a (h ^ 2)
      fun z ↦ ∫ t in (0 : ℝ)..π / 2, sin z ^ k * sin t ^ k * Φ (2 * h * cos z * cos t) * w t := by
  obtain ⟨P, Q, hPk, hP, hQ, hPQ, -, hQ₁, hP₀, hQ₀⟩ := exists_eq_sin_pow hk
  rw [← hP₀, ← hQ₀] at h₀
  simp only [hPk]
  have hPd : Differentiable ℂ P := fun z ↦ (hP z).differentiableAt
  have hΦd : Differentiable ℂ Φ := fun z ↦ (hΦ z).differentiableAt
  -- The kernel is symmetric.
  have hKt (z : ℂ) : (fun t ↦ P z * P t * Φ (2 * h * cos z * cos t)) =
      fun t ↦ P t * P z * Φ (2 * h * cos t * cos z) := by
    simp only [mul_comm (P z), mul_right_comm _ (cos z)]
  refine hw.intervalIntegral_mul (K := fun z t ↦ P z * P t * Φ (2 * h * cos z * cos t))
    (by simp only [Function.uncurry_def]; fun_prop) (fun z t _ ↦ ?_) fun z ↦ ?_
  · rw [hKt z, deriv_deriv_cosKernel hP hQ hΦ hΨ, deriv_deriv_cosKernel hP hQ hΦ hΨ,
      mul_right_comm _ (cos (t : ℂ)) (cos z), cos_two_mul, cos_two_mul]
    set Φ₀ := Φ (2 * h * cos z * cos t)
    set Ψ₀ := Ψ (2 * h * cos z * cos t)
    linear_combination -4 * h * Ψ₀ * hPQ z t + 4 * h ^ 2 * (P z * P t * Φ₀) *
      (cos z ^ 2 * sin_sq_add_cos_sq (t : ℂ) - cos (t : ℂ) ^ 2 * sin_sq_add_cos_sq z)
  · rw [hKt z, (hasDerivAt_cosKernel hP hΦ h _ z).deriv, (hasDerivAt_cosKernel hP hΦ h _ z).deriv]
    push_cast
    simp only [cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, hQ₁, mul_zero, zero_mul, mul_one]
    linear_combination -(2 * h * cos z * P z * P (π / 2)) * h₂ - P z * P (π / 2) * h₁ -
      P z * Φ (2 * h * cos z) * h₀

/-- The integral equations with the kernels `P(z) P(t) Φ(2h cos z cos t)`, `P = sin ^ k`, before
division by the value `w(π/2)` or `w'(π/2)`. -/
private lemma IsMathieuSolution.mul_integral_cosKernel (hw : IsMathieuSolution a (h ^ 2) w)
    (hk : k ≤ 1) (hΦ : ∀ z, HasDerivAt Φ (Ψ z) z) (hΨ : ∀ z, HasDerivAt Ψ (-Φ z) z)
    (h₀ : k * w 0 = 0 ^ k * deriv w 0)
    (h₁ : Φ 0 * deriv w (π / 2) = 0) (h₂ : Ψ 0 * w (π / 2) = 0) (z : ℂ) :
    w (π / 2) * ∫ t in (0 : ℝ)..π / 2, sin z ^ k * sin t ^ k * Φ (2 * h * cos z * cos t) * w t =
        Φ 0 * (∫ t in (0 : ℝ)..π / 2, sin t ^ k * w t) * w z ∧
      deriv w (π / 2) *
          ∫ t in (0 : ℝ)..π / 2, sin z ^ k * sin t ^ k * Φ (2 * h * cos z * cos t) * w t =
        -(2 * h * Ψ 0 * ∫ t in (0 : ℝ)..π / 2, sin t ^ k * cos t * w t) * w z := by
  have hG := hw.integral_cosKernel hk hΦ hΨ h₀ h₁ h₂
  obtain ⟨P, Q, hPk, hP, hQ, -, hP₁, hQ₁, -⟩ := exists_eq_sin_pow hk
  simp only [hPk] at hG ⊢
  have hPc := Differentiable.continuous fun z ↦ (hP z).differentiableAt
  have hQc := Differentiable.continuous fun z ↦ (hQ z).differentiableAt
  have hΦc := Differentiable.continuous fun z ↦ (hΦ z).differentiableAt
  have hΨc := Differentiable.continuous fun z ↦ (hΨ z).differentiableAt
  have hwc := hw.differentiable.continuous
  set G : ℂ → ℂ := fun z ↦ ∫ t in (0 : ℝ)..π / 2, P z * P t * Φ (2 * h * cos z * cos t) * w t
    with hGdef
  have hG₀ : G (π / 2) = Φ 0 * ∫ t in (0 : ℝ)..π / 2, P t * w t := by
    rw [hGdef, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hP₁, cos_pi_div_two, mul_zero, zero_mul]
    ring
  have hG₁ : deriv G (π / 2) = -(2 * h * Ψ 0 * ∫ t in (0 : ℝ)..π / 2, P t * cos t * w t) := by
    have hd := intervalIntegral.hasDerivAt_integral_of_continuousOn_deriv (μ := volume) (a := 0)
      (b := π / 2) (x₀ := (π / 2 : ℂ)) Filter.univ_mem
      (f := fun z t ↦ P z * P t * Φ (2 * h * cos z * cos t) * w t)
      (Continuous.continuousOn (by simp only [Function.uncurry_def]; fun_prop))
      (fun t _ z _ ↦ (hasDerivAt_cosKernel hP hΦ h z t).mul_const (w t))
      (Continuous.continuousOn (by simp only [Function.uncurry_def]; fun_prop))
    rw [hd.deriv, ← neg_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hP₁, hQ₁, cos_pi_div_two, sin_pi_div_two, mul_zero, zero_mul]
    ring
  have hW : G (π / 2) * deriv w (π / 2) = deriv G (π / 2) * w (π / 2) := by
    rw [hG₀, hG₁]
    linear_combination (∫ t in (0 : ℝ)..π / 2, P t * w t) * h₁ +
      (2 * h * ∫ t in (0 : ℝ)..π / 2, P t * cos t * w t) * h₂
  exact ⟨hG₀ ▸ hG.apply_mul_eq_apply_mul hw hW z, hG₁ ▸ hG.deriv_mul_eq_deriv_mul hw hW z⟩

/-- The integral equation with the kernel `P(z) P(t) cos(2h cos z cos t)`, `P = sin ^ k`. -/
private lemma IsMathieuSolution.integral_mul_cos_cos_cos (hw : IsMathieuSolution a (h ^ 2) w)
    (hk : k ≤ 1) (h₀ : k * w 0 = 0 ^ k * deriv w 0)
    (h₁ : deriv w (π / 2) = 0) (z : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, sin z ^ k * sin t ^ k * cos (2 * h * cos z * cos t) * w t =
      (∫ t in (0 : ℝ)..π / 2, sin t ^ k * w t) / w (π / 2) * w z := by
  rcases eq_or_ne w 0 with rfl | hw₀
  · simp
  have hne : w (π / 2) ≠ 0 := fun h ↦ hw₀ ((hw.eq_zero_iff _).2 ⟨h, h₁⟩)
  have h := (hw.mul_integral_cosKernel hk hasDerivAt_cos (fun z ↦ (hasDerivAt_sin z).fun_neg) h₀
    (by simp [h₁]) (by simp) z).1
  rw [cos_zero, one_mul] at h
  rw [div_mul_eq_mul_div, eq_div_iff hne, ← h, mul_comm]

/-- The integral equation with the kernel `P(z) P(t) sin(2h cos z cos t)`, `P = sin ^ k`. -/
private lemma IsMathieuSolution.integral_mul_sin_cos_cos (hw : IsMathieuSolution a (h ^ 2) w)
    (hk : k ≤ 1) (h₀ : k * w 0 = 0 ^ k * deriv w 0)
    (h₁ : w (π / 2) = 0) (z : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, sin z ^ k * sin t ^ k * sin (2 * h * cos z * cos t) * w t =
      -(2 * h * ∫ t in (0 : ℝ)..π / 2, sin t ^ k * cos t * w t) / deriv w (π / 2) * w z := by
  rcases eq_or_ne w 0 with rfl | hw₀
  · simp
  have hne : deriv w (π / 2) ≠ 0 := fun h ↦ hw₀ ((hw.eq_zero_iff _).2 ⟨h₁, h⟩)
  have h := (hw.mul_integral_cosKernel hk hasDerivAt_sin hasDerivAt_cos h₀ (by simp)
    (by simp [h₁]) z).2
  rw [cos_zero, mul_one] at h
  rw [div_mul_eq_mul_div, eq_div_iff hne, ← h, mul_comm]

end CosKernels

section IntegralEquations

/-- **DLMF 28.10.1**: if `q = h²` and `w'(0) = w'(π/2) = 0`, as for the Mathieu function `ce_{2n}`,
then `∫_0^{π/2} cos(2h cos z cos t) w(t) dt = (∫_0^{π/2} w) / w(π/2) · w(z)`. -/
theorem IsMathieuSolution.integral_cos_cos_mul_cos (hw : IsMathieuSolution a (h ^ 2) w)
    (h₀ : deriv w 0 = 0) (h₁ : deriv w (π / 2) = 0) (z : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, cos (2 * h * cos z * cos t) * w t =
      (∫ t in (0 : ℝ)..π / 2, w t) / w (π / 2) * w z := by
  simpa only [pow_zero, one_mul] using
    hw.integral_mul_cos_cos_cos (k := 0) zero_le_one (by simp [h₀]) h₁ z

/-- **DLMF 28.10.3**: if `q = h²` and `w'(0) = w(π/2) = 0`, as for the Mathieu function
`ce_{2n+1}`, then
`∫_0^{π/2} sin(2h cos z cos t) w(t) dt = -2h (∫_0^{π/2} cos t w(t) dt) / w'(π/2) · w(z)`. -/
theorem IsMathieuSolution.integral_sin_cos_mul_cos (hw : IsMathieuSolution a (h ^ 2) w)
    (h₀ : deriv w 0 = 0) (h₁ : w (π / 2) = 0) (z : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, sin (2 * h * cos z * cos t) * w t =
      -(2 * h * ∫ t in (0 : ℝ)..π / 2, cos t * w t) / deriv w (π / 2) * w z := by
  simpa only [pow_zero, one_mul] using
    hw.integral_mul_sin_cos_cos (k := 0) zero_le_one (by simp [h₀]) h₁ z

/-- **DLMF 28.10.6**: if `q = h²` and `w(0) = w'(π/2) = 0`, as for the Mathieu function
`se_{2n+1}`, then `∫_0^{π/2} sin z sin t cos(2h cos z cos t) w(t) dt =
(∫_0^{π/2} sin t w(t) dt) / w(π/2) · w(z)`. -/
theorem IsMathieuSolution.integral_sin_mul_sin_mul_cos_cos_mul_cos
    (hw : IsMathieuSolution a (h ^ 2) w) (h₀ : w 0 = 0) (h₁ : deriv w (π / 2) = 0) (z : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, sin z * sin t * cos (2 * h * cos z * cos t) * w t =
      (∫ t in (0 : ℝ)..π / 2, sin t * w t) / w (π / 2) * w z := by
  simpa only [pow_one] using hw.integral_mul_cos_cos_cos (k := 1) le_rfl (by simp [h₀]) h₁ z

/-- **DLMF 28.10.7**: if `q = h²` and `w(0) = w(π/2) = 0`, as for the Mathieu function
`se_{2n+2}`, then `∫_0^{π/2} sin z sin t sin(2h cos z cos t) w(t) dt =
-2h (∫_0^{π/2} sin t cos t w(t) dt) / w'(π/2) · w(z)`. -/
theorem IsMathieuSolution.integral_sin_mul_sin_mul_sin_cos_mul_cos
    (hw : IsMathieuSolution a (h ^ 2) w) (h₀ : w 0 = 0) (h₁ : w (π / 2) = 0) (z : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, sin z * sin t * sin (2 * h * cos z * cos t) * w t =
      -(2 * h * ∫ t in (0 : ℝ)..π / 2, sin t * cos t * w t) / deriv w (π / 2) * w z := by
  simpa only [pow_one] using hw.integral_mul_sin_cos_cos (k := 1) le_rfl (by simp [h₀]) h₁ z

/-- `IsMathieuSolution.comp_pi_div_two_sub` for `q = h²`: the reflected solution has the parameter
`-h² = (h i)²`. -/
private lemma IsMathieuSolution.comp_pi_div_two_sub_sq (hw : IsMathieuSolution a (h ^ 2) w) :
    IsMathieuSolution a ((h * I) ^ 2) fun z ↦ w (π / 2 - z) := by
  simpa only [mul_pow, I_sq, mul_neg_one] using hw.comp_pi_div_two_sub

/-- The integral over `[0, π/2]` of the restriction to `ℝ` of `f : ℂ → ℂ` is unchanged by the
reflection `t ↦ π/2 - t`. -/
private lemma integral_comp_pi_div_two_sub (f : ℂ → ℂ) :
    ∫ t in (0 : ℝ)..π / 2, f (π / 2 - t) = ∫ t in (0 : ℝ)..π / 2, f t := by
  simpa using intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
    (fun t : ℝ ↦ f t) (π / 2)

/-- **DLMF 28.10.2**: if `q = h²` and `w'(0) = w'(π/2) = 0`, as for the Mathieu function `ce_{2n}`,
then `∫_0^{π/2} cosh(2h sin z sin t) w(t) dt = (∫_0^{π/2} w) / w(0) · w(z)`. -/
theorem IsMathieuSolution.integral_cosh_sin_mul_sin (hw : IsMathieuSolution a (h ^ 2) w)
    (h₀ : deriv w 0 = 0) (h₁ : deriv w (π / 2) = 0) (z : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, cosh (2 * h * sin z * sin t) * w t =
      (∫ t in (0 : ℝ)..π / 2, w t) / w 0 * w z := by
  have H := hw.comp_pi_div_two_sub_sq.integral_cos_cos_mul_cos
    (by simp [deriv_comp_const_sub, h₁]) (by simp [deriv_comp_const_sub, h₀]) (π / 2 - z)
  rw [integral_comp_pi_div_two_sub w] at H
  rw [← integral_comp_pi_div_two_sub fun t ↦ cosh (2 * h * sin z * sin t) * w t]
  simpa only [sub_self, sub_sub_cancel, cos_pi_div_two_sub, sin_pi_div_two_sub, ← mul_assoc,
    mul_right_comm _ I, cos_mul_I] using H

/-- **DLMF 28.10.4**: if `q = h²` and `w'(0) = w(π/2) = 0`, as for the Mathieu function
`ce_{2n+1}`, then `∫_0^{π/2} cos z cos t cosh(2h sin z sin t) w(t) dt =
(∫_0^{π/2} cos t w(t) dt) / w(0) · w(z)`. -/
theorem IsMathieuSolution.integral_cos_mul_cos_mul_cosh_sin_mul_sin
    (hw : IsMathieuSolution a (h ^ 2) w) (h₀ : deriv w 0 = 0) (h₁ : w (π / 2) = 0) (z : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, cos z * cos t * cosh (2 * h * sin z * sin t) * w t =
      (∫ t in (0 : ℝ)..π / 2, cos t * w t) / w 0 * w z := by
  have H := hw.comp_pi_div_two_sub_sq.integral_sin_mul_sin_mul_cos_cos_mul_cos
    (by simp [h₁]) (by simp [deriv_comp_const_sub, h₀]) (π / 2 - z)
  rw [← integral_comp_pi_div_two_sub fun t ↦ cos t * w t,
    ← integral_comp_pi_div_two_sub fun t ↦ cos z * cos t * cosh (2 * h * sin z * sin t) * w t]
  simpa only [sub_self, sub_sub_cancel, cos_pi_div_two_sub, sin_pi_div_two_sub, ← mul_assoc,
    mul_right_comm _ I, cos_mul_I] using H

/-- **DLMF 28.10.5**: if `q = h²` and `w(0) = w'(π/2) = 0`, as for the Mathieu function
`se_{2n+1}`, then
`∫_0^{π/2} sinh(2h sin z sin t) w(t) dt = 2h (∫_0^{π/2} sin t w(t) dt) / w'(0) · w(z)`. -/
theorem IsMathieuSolution.integral_sinh_sin_mul_sin (hw : IsMathieuSolution a (h ^ 2) w)
    (h₀ : w 0 = 0) (h₁ : deriv w (π / 2) = 0) (z : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, sinh (2 * h * sin z * sin t) * w t =
      2 * h * (∫ t in (0 : ℝ)..π / 2, sin t * w t) / deriv w 0 * w z := by
  have H := hw.comp_pi_div_two_sub_sq.integral_sin_cos_mul_cos
    (by simp [deriv_comp_const_sub, h₁]) (by simp [h₀]) (π / 2 - z)
  rw [← integral_comp_pi_div_two_sub fun t ↦ sin t * w t,
    ← integral_comp_pi_div_two_sub fun t ↦ sinh (2 * h * sin z * sin t) * w t]
  simp only [sub_self, sub_sub_cancel, cos_pi_div_two_sub, sin_pi_div_two_sub, ← mul_assoc,
    mul_right_comm _ I, sin_mul_I, deriv_comp_const_sub, intervalIntegral.integral_mul_const,
    neg_div_neg_eq] at H ⊢
  exact mul_right_cancel₀ I_ne_zero (H.trans (by ring))

/-- **DLMF 28.10.8**: if `q = h²` and `w(0) = w(π/2) = 0`, as for the Mathieu function
`se_{2n+2}`, then `∫_0^{π/2} cos z cos t sinh(2h sin z sin t) w(t) dt =
2h (∫_0^{π/2} sin t cos t w(t) dt) / w'(0) · w(z)`. -/
theorem IsMathieuSolution.integral_cos_mul_cos_mul_sinh_sin_mul_sin
    (hw : IsMathieuSolution a (h ^ 2) w) (h₀ : w 0 = 0) (h₁ : w (π / 2) = 0) (z : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, cos z * cos t * sinh (2 * h * sin z * sin t) * w t =
      2 * h * (∫ t in (0 : ℝ)..π / 2, sin t * cos t * w t) / deriv w 0 * w z := by
  have H := hw.comp_pi_div_two_sub_sq.integral_sin_mul_sin_mul_sin_cos_mul_cos
    (by simp [h₁]) (by simp [h₀]) (π / 2 - z)
  rw [← integral_comp_pi_div_two_sub fun t ↦ sin t * cos t * w t,
    ← integral_comp_pi_div_two_sub fun t ↦ cos z * cos t * sinh (2 * h * sin z * sin t) * w t]
  simp only [sub_self, sub_sub_cancel, cos_pi_div_two_sub, sin_pi_div_two_sub, ← mul_assoc,
    mul_right_comm _ I, sin_mul_I, mul_comm (sin _) (cos _), deriv_comp_const_sub,
    intervalIntegral.integral_mul_const, neg_div_neg_eq] at H ⊢
  exact mul_right_cancel₀ I_ne_zero (H.trans (by ring))

end IntegralEquations

end TauCeti
