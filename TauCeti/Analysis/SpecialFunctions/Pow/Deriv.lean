/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Derivatives of products with a power

Away from zero, differentiating the product of a real or complex power with the real natural
logarithm yields `(r * log x + 1) * x ^ (r - 1)`. Because both `Real.hasDerivAt_log` and
`Real.hasDerivAt_rpow_const` / `hasDerivAt_ofReal_cpow_const` hold at every nonzero real point,
no sign restriction on `x` is needed; the case `r = 0` also holds without extra hypothesis since
`(x : ℂ) ^ 0 = 1` and `(x : ℂ) ^ (-1) = x⁻¹`.

These identities arise directly as antiderivatives when integrating by parts against logarithmic
weights, for instance in Abel summation of Dirichlet-series derivatives and in evaluating
improper integrals of `t ^ a * log t`.

Likewise, away from zero, the product `x ^ s * exp (b * x ^ 2)` of a real or complex power with a
Gaussian exponential has derivative `(s + 2 * b * x ^ 2) * x ^ (s - 1) * exp (b * x ^ 2)`.

We also differentiate a complex power `(a - x) ^ s` along the real line, for complex `a`, and the
product `x ^ γ (b - x) ^ δ (c - x) ^ ε` of three such powers, a weight of Jacobi type.

For a real power of a function times a vector-valued function, one factor of the power is split off.

For a complex differentiable function `f`, we differentiate `e^{δw/2} w^p f(w)` on the slit plane
and use the substitution `s = x²` to recover derivatives of scaled compositions.

## Main results

* `Complex.hasDerivAt_exp_mul_cpow_mul` gives the product derivative on the slit plane.
* `Complex.hasDerivAt_of_eq_mul_comp_sq_div` gives the derivative of `C F(x²)/x` for `x > 0`
  from the derivative of `e^{δs/2} s^{-μ-1/2} F(s)` at `s = x²`.

* `HasDerivAt.rpow_const_smul`: derivative of `y ↦ f y ^ p • g y` where `f x ≠ 0` or
  `1 ≤ p`, with the factor `f x ^ (p - 1)` taken out.
* `HasDerivAt.one_sub_sq_rpow_smul` specializes this rule to the symmetric weight `(1 - x²) ^ p`.
* `Real.hasDerivAt_rpow_mul_log`: derivative of `y ↦ y ^ r * Real.log y` for any `r : ℝ` and
  `x ≠ 0`.
* `Complex.hasDerivAt_ofReal_cpow_mul_log`: derivative of `y ↦ (y : ℂ) ^ r * Real.log y` for any
  `r : ℂ` and `x ≠ 0`.
* `Real.hasDerivAt_rpow_mul_exp_mul_sq`, `Complex.hasDerivAt_ofReal_cpow_mul_cexp_mul_sq`:
  derivative of `y ↦ y ^ s * exp (b * y ^ 2)` in the real variable `y` at `x ≠ 0`, for real,
  respectively complex, `s` and `b`.
* `Complex.hasDerivAt_const_sub_ofReal_cpow_const`: derivative of `x ↦ (a - x) ^ s` in the real
  variable `x`, for `a s : ℂ`, at every real `t ≠ a`, also where `a - t` is on the branch cut;
  `Complex.continuousAt_const_sub_ofReal_cpow_const`: its continuity there.
* `Complex.hasDerivAt_ofReal_cpow_mul_const_sub_cpow_mul_const_sub_cpow`: derivative of
  `x ↦ x ^ γ (b - x) ^ δ (c - x) ^ ε` at a real `t ∉ {0, b, c}`.
* `Complex.continuousOn_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow`: for `Re γ > 0`,
  `Re δ > 0` and `c ∉ [0, 1]`, `x ↦ x ^ γ (1 - x) ^ δ (c - x) ^ ε` is continuous on `[0, 1]`.
-/

public section

/-- The derivative of a real power of a function times a vector-valued function, at a point where
the base `f` of the power does not vanish or for an exponent `p ≥ 1`, with the factor
`f x ^ (p - 1)` taken out. -/
theorem HasDerivAt.rpow_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ} {g : ℝ → F} {f' x p : ℝ} {g' : F} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hx : f x ≠ 0 ∨ 1 ≤ p) :
    HasDerivAt (fun y ↦ f y ^ p • g y) (f x ^ (p - 1) • (f x • g' + (p * f') • g x)) x := by
  refine ((hf.rpow_const hx).smul hg).congr_deriv ?_
  have hpow : f x ^ p = f x ^ (p - 1) * f x := by
    rcases eq_or_ne (f x) 0 with h0 | h0
    · have hp : p ≠ 0 := (one_pos.trans_le (hx.resolve_left (not_not.mpr h0))).ne'
      rw [h0, mul_zero, Real.zero_rpow hp]
    · rw [← Real.rpow_add_one h0, sub_add_cancel]
  rw [hpow]
  module

/-- Differentiate a vector-valued function with symmetric weight `(1 - s²) ^ p`, factoring out
`(1 - s²) ^ (p - 1)`. The formula also holds at the endpoints for `p ≥ 1`. -/
theorem HasDerivAt.one_sub_sq_rpow_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {g' : F} {s : ℝ} (hg : HasDerivAt g g' s) (p : ℝ)
    (hs : 1 - s ^ 2 ≠ 0 ∨ 1 ≤ p) :
    HasDerivAt (fun s ↦ (1 - s ^ 2) ^ p • g s)
      ((1 - s ^ 2) ^ (p - 1) • ((1 - s ^ 2) • g' - (2 * p * s) • g s)) s := by
  refine (((hasDerivAt_pow 2 s).const_sub 1).rpow_const_smul hg hs).congr_deriv ?_
  module

namespace Real

/-- The derivative of `x ↦ x ^ (s + 2)` at a nonzero point, with one factor of `x` split off. -/
theorem hasDerivAt_rpow_add_two (s : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ y ^ (s + 2)) ((s + 2) * (x * x ^ s)) x := by
  refine (Real.hasDerivAt_rpow_const (.inl hx)).congr_deriv ?_
  rw [show s + 2 - 1 = s + 1 by ring, Real.rpow_add_one hx, mul_comm x]

/-- For any real exponent `r` and nonzero `x : ℝ`, the derivative of `y ↦ y ^ r * log y` at `x`
is `(r * log x + 1) * x ^ (r - 1)`. -/
theorem hasDerivAt_rpow_mul_log (r : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ y ^ r * Real.log y) ((r * Real.log x + 1) * x ^ (r - 1)) x := by
  have hpow := Real.hasDerivAt_rpow_const (x := x) (p := r) (Or.inl hx)
  have hlog := Real.hasDerivAt_log hx
  refine (hpow.mul hlog).congr_deriv ?_
  have hinv : x ^ r * x⁻¹ = x ^ (r - 1) := by
    rw [Real.rpow_sub_one hx, div_eq_mul_inv]
  rw [hinv]
  ring

/-- For real `s` and `b` and nonzero `x : ℝ`, the derivative of `y ↦ y ^ s * exp (b * y ^ 2)` at
`x` is `(s + 2 * b * x ^ 2) * x ^ (s - 1) * exp (b * x ^ 2)`. -/
theorem hasDerivAt_rpow_mul_exp_mul_sq (s b : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ y ^ s * exp (b * y ^ 2))
      ((s + 2 * b * x ^ 2) * x ^ (s - 1) * exp (b * x ^ 2)) x := by
  refine ((Real.hasDerivAt_rpow_const (Or.inl hx)).mul
    ((hasDerivAt_pow 2 x).const_mul b).exp).congr_deriv ?_
  rw [Real.rpow_sub_one hx]
  field_simp
  push_cast
  ring

end Real

namespace Complex

/-- For any complex exponent `r` and nonzero `x : ℝ`, the derivative of
`y ↦ (y : ℂ) ^ r * log y` at `x` is `(r * log x + 1) * (x : ℂ) ^ (r - 1)`. -/
theorem hasDerivAt_ofReal_cpow_mul_log (r : ℂ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ r * Real.log y)
      ((r * Real.log x + 1) * (x : ℂ) ^ (r - 1)) x := by
  have hlog : HasDerivAt (fun y : ℝ ↦ (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx).ofReal_comp
  rcases eq_or_ne r 0 with rfl | hr
  · simpa [Complex.cpow_neg_one] using hlog
  · have hpow := hasDerivAt_ofReal_cpow_const hx hr
    refine (hpow.mul hlog).congr_deriv ?_
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hinv : (x : ℂ) ^ r * ((x⁻¹ : ℝ) : ℂ) = (x : ℂ) ^ (r - 1) := by
      rw [Complex.ofReal_inv, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hxC,
        ← sub_eq_add_neg]
    rw [hinv]
    ring

/-- For complex `s` and `b` and nonzero `x : ℝ`, the derivative of
`y ↦ (y : ℂ) ^ s * exp (b * y ^ 2)` at `x` is
`(s + 2 * b * x ^ 2) * (x : ℂ) ^ (s - 1) * exp (b * x ^ 2)`. -/
theorem hasDerivAt_ofReal_cpow_mul_cexp_mul_sq (s b : ℂ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ s * exp (b * (y : ℂ) ^ 2))
      ((s + 2 * b * (x : ℂ) ^ 2) * (x : ℂ) ^ (s - 1) * exp (b * (x : ℂ) ^ 2)) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
    rcases eq_or_ne s 0 with rfl | hs
    · simpa using hasDerivAt_const x (1 : ℂ)
    · exact hasDerivAt_ofReal_cpow_const hx hs
  have hexp := (hasDerivAt_cexp_mul_sub_sq b 0 (x : ℂ)).comp_ofReal
  simp only [sub_zero] at hexp
  refine (hpow.mul hexp).congr_deriv ?_
  rw [← mul_cpow_sub_one (ofReal_ne_zero.mpr hx) s]
  ring

/-- For a complex `a` and a real `t ≠ a`, the function `x ↦ (a - x) ^ s` of the real variable `x`
has derivative `-s (a - t) ^ (s - 1)` at `t`. This includes the case that `a - t` is a negative
real number, on the branch cut of the power. -/
theorem hasDerivAt_const_sub_ofReal_cpow_const {a : ℂ} {t : ℝ} (h : a ≠ t) (s : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (a - x) ^ s) (-(s * (a - t) ^ (s - 1))) t := by
  by_cases hs : a - t ∈ slitPlane
  · simpa using ((hasDerivAt_id (t : ℂ)).const_sub a |>.cpow_const (c := s) hs).comp_ofReal
  -- Otherwise `a` is real and `a < t`.
  rcases eq_or_ne s 0 with rfl | hs0
  · simpa using hasDerivAt_const t (1 : ℂ)
  have him : a.im = 0 := by
    by_contra him
    exact hs (mem_slitPlane_iff.mpr (.inr (by simpa using him)))
  obtain ⟨b, rfl⟩ : ∃ b : ℝ, a = b := ⟨a.re, Complex.ext (by simp) (by simpa using him)⟩
  have hbt : b - t ≠ 0 := sub_ne_zero.mpr fun hbt ↦ h (congrArg _ hbt)
  simpa [Function.comp_def] using
    (hasDerivAt_ofReal_cpow_const hbt hs0).scomp t ((hasDerivAt_id t).const_sub b)

/-- For a complex `a` and a real `t ≠ a`, the function `x ↦ (a - x) ^ s` of the real variable `x`
is continuous at `t`, also where `a - t` is on the branch cut of the power. -/
theorem continuousAt_const_sub_ofReal_cpow_const {a : ℂ} {t : ℝ} (h : a ≠ t) (s : ℂ) :
    ContinuousAt (fun x : ℝ ↦ (a - x) ^ s) t :=
  (hasDerivAt_const_sub_ofReal_cpow_const h s).continuousAt

/-- The derivative of the weight `x ↦ x ^ γ (b - x) ^ δ (c - x) ^ ε` of the real variable `x`, for
complex `b`, `c`, `γ`, `δ`, `ε`, at a real `t` different from `0`, `b` and `c`, is
`t ^ (γ - 1) (b - t) ^ (δ - 1) (c - t) ^ (ε - 1) (γ (t - b) (t - c) + δ t (t - c) + ε t (t - b))`.
-/
theorem hasDerivAt_ofReal_cpow_mul_const_sub_cpow_mul_const_sub_cpow {b c : ℂ} {t : ℝ}
    (h0 : t ≠ 0) (hb : b ≠ t) (hc : c ≠ t) (γ δ ε : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ γ * (b - x) ^ δ * (c - x) ^ ε)
      ((t : ℂ) ^ (γ - 1) * (b - t) ^ (δ - 1) * (c - t) ^ (ε - 1) *
        (γ * (t - b) * (t - c) + δ * t * (t - c) + ε * t * (t - b))) t := by
  have hγ : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ γ) (γ * (t : ℂ) ^ (γ - 1)) t := by
    rcases eq_or_ne γ 0 with rfl | hγ
    · simpa using hasDerivAt_const t (1 : ℂ)
    · exact hasDerivAt_ofReal_cpow_const h0 hγ
  refine ((hγ.fun_mul (hasDerivAt_const_sub_ofReal_cpow_const hb δ)).fun_mul
    (hasDerivAt_const_sub_ofReal_cpow_const hc ε)).congr_deriv ?_
  rw [← mul_cpow_sub_one (ofReal_ne_zero.mpr h0) γ,
    ← mul_cpow_sub_one (sub_ne_zero.mpr hb) δ, ← mul_cpow_sub_one (sub_ne_zero.mpr hc) ε]
  ring

/-- For `Re γ > 0`, `Re δ > 0` and a complex `c` off `[0, 1]`, the weight
`x ↦ x ^ γ (1 - x) ^ δ (c - x) ^ ε` of the real variable `x` is continuous on `[0, 1]`. -/
theorem continuousOn_ofReal_cpow_mul_one_sub_cpow_mul_const_sub_cpow {γ δ c : ℂ}
    (hγ : 0 < γ.re) (hδ : 0 < δ.re) (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≠ t) (ε : ℂ) :
    ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ γ * (1 - x) ^ δ * (c - x) ^ ε) (Set.Icc 0 1) := by
  refine ((continuous_ofReal_cpow_const hγ).mul ?_).continuousOn.mul fun t ht ↦
    (continuousAt_const_sub_ofReal_cpow_const (hc t ht) ε).continuousWithinAt
  simpa [Function.comp_def] using
    (continuous_ofReal_cpow_const hδ).comp (continuous_sub_left (1 : ℝ))

/-- If `f` has derivative `f'` at a point `z` of the slit plane, then `w ↦ e^{δw/2} w^p f(w)`
has derivative `e^{δz/2} z^p ((p/z + δ/2) f(z) + f')` at `z`. The case `δ = -1` is used to
pass from Kummer's equation to Whittaker's equation. -/
theorem hasDerivAt_exp_mul_cpow_mul (δ : ℂ) {f : ℂ → ℂ} {f' p z : ℂ} (hf : HasDerivAt f f' z)
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => exp (δ * w / 2) * w ^ p * f w)
      (exp (δ * z / 2) * z ^ p * ((p / z + δ / 2) * f z + f')) z := by
  have hp := hasDerivAt_add_cpow_mul_exp_mul p 0 (δ / 2) (z := z) (by rwa [add_zero])
  simp only [add_zero, div_mul_eq_mul_div, mul_comm _ (exp _)] at hp
  refine (hp.fun_mul hf).congr_deriv ?_
  ring

open Filter Topology

/-- Let `x > 0` and let `F` be differentiable at `x²`. If `K(t) = C F(t²)/t` near `x` and
`s ↦ e^{δs/2} s^{-μ-1/2} F(s)` has the derivative
`e^{δs/2} s^{-μ-1} G` at `s = x²`, then `K` has the derivative `(2μ/x - δx) K(x) + 2 C G/x` at
`x`. -/
theorem hasDerivAt_of_eq_mul_comp_sq_div {x : ℝ} {K : ℝ → ℂ} {F : ℂ → ℂ} {C G : ℂ} (δ μ : ℂ)
    (hx : 0 < x) (hK : K =ᶠ[𝓝 x] fun t ↦ C * (F ((t : ℂ) ^ 2) / t))
    (hF : DifferentiableAt ℂ F ((x : ℂ) ^ 2))
    (h : deriv (fun s : ℂ ↦ cexp (δ * s / 2) * s ^ (-μ - 1 / 2) * F s) ((x : ℂ) ^ 2) =
      cexp (δ * (x : ℂ) ^ 2 / 2) * ((x : ℂ) ^ 2) ^ (-μ - 1) * G) :
    HasDerivAt K ((2 * μ / x - δ * x) * K x + 2 * (C * (G / x))) x := by
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hz := ofReal_sq_mem_slitPlane_iff.mpr hx.ne'
  have hx₂ : (x : ℂ) ^ 2 ≠ 0 := slitPlane_ne_zero hz
  set F' := deriv F ((x : ℂ) ^ 2) with hF'_def
  -- The derivative of `F` at `x²`, from that of its product with the elementary factor.
  have hprod := (hasDerivAt_exp_mul_cpow_mul δ (p := -μ - 1 / 2) hF.hasDerivAt hz).deriv
  have hpow : ((x : ℂ) ^ 2) ^ (-μ - 1) = ((x : ℂ) ^ 2) ^ (-μ - 1 / 2) / x := by
    rw [show -μ - 1 = -μ - 1 / 2 - 2⁻¹ by ring, cpow_sub _ _ hx₂,
      sq_cpow_two_inv (by simpa using hx)]
  rw [hpow] at h
  have hF' : F' = G / x - (δ / 2 + (-μ - 1 / 2) / (x : ℂ) ^ 2) * F ((x : ℂ) ^ 2) := by
    refine mul_left_cancel₀ (a := cexp (δ * (x : ℂ) ^ 2 / 2) * ((x : ℂ) ^ 2) ^ (-μ - 1 / 2))
      (mul_ne_zero (exp_ne_zero _)
      fun h₀ ↦ hx₂ (cpow_eq_zero_iff _ _ |>.1 h₀).1) ?_
    have key := hprod.symm.trans h
    rw [← hF'_def] at key
    linear_combination key
  have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id x).ofReal_comp.fun_pow 2
  have hmain := ((hF.hasDerivAt.comp x hsq).fun_div (hasDerivAt_id x).ofReal_comp hx₀).const_mul C
  refine (hmain.congr_of_eventuallyEq hK).congr_deriv ?_
  simp only [id_eq, ofReal_one, Function.comp_apply, ← hF'_def]
  rw [hK.eq_of_nhds, hF']
  field_simp
  ring

end Complex
