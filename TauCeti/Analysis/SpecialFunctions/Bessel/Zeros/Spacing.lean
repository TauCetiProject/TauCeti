/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zeros.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.Sturm
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic

/-!
# The spacing of the zeros of Bessel functions

Let `y` be a real solution on `(0, ∞)` of Bessel's equation of real order `ν`, and let `a < b` be
consecutive positive zeros of `y`. Then

* `b - a > π` if `|ν| > 1/2`, `b - a < π` if `|ν| < 1/2`, and `b - a = π` if `|ν| = 1/2`;
* if `c` is the next zero, then `c - b < b - a` if `|ν| > 1/2`, and `b - a < c - b` if `|ν| < 1/2`.

These statements are proved for every such `y`, then for the real cylinder functions
`α J_ν + β Y_ν` with real `α`, `β`, and for the positive zeros `j_{ν,m}` of `J_ν`.

The function `u = √x y` solves `u'' + (1 - (ν² - 1/4)/x²) u = 0` (DLMF 10.13.1 with `λ = 1`). The
coefficient is below `1` and strictly increasing for `|ν| > 1/2`, above `1` and strictly decreasing
for `|ν| < 1/2`, and equal to `1` for `|ν| = 1/2`. So the results are cases of Sturm's comparison
theorem, in the form of the theorems on the spacing of zeros in `TauCeti.Analysis.ODE.Sturm`.

## Main results

* `Real.hasDerivAt_sqrt_mul`, `Real.hasDerivAt_deriv_sqrt_mul_of_bessel_ode`: the normal form of
  Bessel's equation.
* `Real.pi_lt_sub_of_bessel_ode`, `Real.sub_lt_pi_of_bessel_ode`, `Real.sub_eq_pi_of_bessel_ode`:
  the gaps against `π`, for any real solution.
* `Real.sub_lt_sub_of_bessel_ode_of_half_lt`, `Real.sub_lt_sub_of_bessel_ode_of_lt_half`: the
  monotonicity of the gaps, for any real solution.
* `Real.differentiableAt_cylinder`, `Real.hasDerivAt_deriv_cylinder`: `α J_ν + β Y_ν` is a real
  solution on `(0, ∞)`.
* `Real.cylinder_zero_spacing`, `Real.cylinder_zero_spacing_monotone`: the results for
  `α J_ν + β Y_ν`.
* `Real.besselJZero_succ_sub_besselJZero`: the gaps `j_{ν,m+1} - j_{ν,m}` against `π`.
* `Real.strictAnti_besselJZero_sub`, `Real.strictMono_besselJZero_sub`: the gaps
  `j_{ν,m+1} - j_{ν,m}`, `m ≥ 1`, decrease strictly in `m` for `|ν| > 1/2` and increase strictly
  for `|ν| < 1/2`.

## References

* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, Theorem 9.3, p. 243.
* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  Theorem 7.2.1, p. 227.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999, p. 228.
* B. Braams, `lean-DLMF`, `DLMF/Bessel/SturmZeros.lean`, <https://github.com/bjbraams/lean-DLMF>:
  the proof of the bounds for `|ν| ≠ 1/2` follows the one there.
-/

public section

open Set Filter

namespace Real

variable {ν a b c x : ℝ} {y y' : ℝ → ℝ}

/-! ### The normal form of Bessel's equation -/

/-- The first derivative of `u = √x y`. -/
theorem hasDerivAt_sqrt_mul (hy : HasDerivAt y (y' x) x) (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ √t * y t) ((2 * √x)⁻¹ * y x + √x * y' x) x :=
  ((hasDerivAt_sqrt hx).mul hy).congr_deriv (by rw [one_div])

/-- **The normal form of Bessel's equation** (DLMF 10.13.1 with `λ = 1`): if `y` solves Bessel's
equation of order `ν` at `x > 0`, then `u = √x y`, with the derivative of
`Real.hasDerivAt_sqrt_mul`, solves `u'' = -(1 - (ν² - 1/4)/x²) u`. For `x < 0` both sides are `0`
by the convention for `√`. -/
theorem hasDerivAt_deriv_sqrt_mul_of_bessel_ode (hy : HasDerivAt y (y' x) x)
    (hy' : HasDerivAt y' ((ν ^ 2 / x ^ 2 - 1) * y x - y' x / x) x) (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ (2 * √t)⁻¹ * y t + √t * y' t)
      (-((1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (√x * y x))) x := by
  rcases hx.lt_or_gt with hx | hx
  · have h₀ : (fun t ↦ (2 * √t)⁻¹ * y t + √t * y' t) =ᶠ[nhds x] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds hx] with t ht
      simp [sqrt_eq_zero_of_nonpos (le_of_lt ht)]
    exact ((hasDerivAt_const x 0).congr_of_eventuallyEq h₀).congr_deriv
      (by simp [sqrt_eq_zero_of_nonpos hx.le])
  have hs := hasDerivAt_sqrt hx.ne'
  have hs₀ : √x ≠ 0 := (sqrt_pos.2 hx).ne'
  refine ((((hs.const_mul 2).inv (mul_ne_zero two_ne_zero hs₀)).mul hy).add
    (hs.mul hy')).congr_deriv ?_
  simp only [Pi.inv_apply]
  have hsq : x = √x ^ 2 := (sq_sqrt hx.le).symm
  generalize √x = r at hs₀ hsq
  subst hsq
  field_simp
  ring

private theorem one_fourth_lt_sq (hν : 1 / 2 < |ν|) : 0 < ν ^ 2 - 1 / 4 := by
  nlinarith [sq_abs ν]

private theorem sq_lt_one_fourth (hν : |ν| < 1 / 2) : ν ^ 2 - 1 / 4 < 0 := by
  nlinarith [sq_abs ν, abs_nonneg ν]

/-! ### The gaps between the zeros of a real solution -/

/-- For `|ν| > 1/2`, consecutive positive zeros `a < b` of a real solution of Bessel's equation of
order `ν` are more than `π` apart. -/
theorem pi_lt_sub_of_bessel_ode (hν : 1 / 2 < |ν|) (hy : ∀ x, 0 < x → HasDerivAt y (y' x) x)
    (hy' : ∀ x, 0 < x → HasDerivAt y' ((ν ^ 2 / x ^ 2 - 1) * y x - y' x / x) x) (ha : 0 < a)
    (hab : a < b) (hya : y a = 0) (hyb : y b = 0) (hy₀ : ∀ x ∈ Ioo a b, y x ≠ 0) : π < b - a := by
  have hu (x : ℝ) (hx : x ∈ Icc a b) :=
    hasDerivAt_sqrt_mul (hy x (ha.trans_le hx.1)) (ha.trans_le hx.1).ne'
  have hu' (x : ℝ) (hx : x ∈ Icc a b) := hasDerivAt_deriv_sqrt_mul_of_bessel_ode
    (hy x (ha.trans_le hx.1)) (hy' x (ha.trans_le hx.1)) (ha.trans_le hx.1).ne'
  have hq (x : ℝ) (hx : x ∈ Ioo a b) : 1 - (ν ^ 2 - 1 / 4) / x ^ 2 < 1 ^ 2 := by
    have := div_pos (one_fourth_lt_sq hν) (pow_pos (ha.trans hx.1) 2)
    linarith
  simpa using TauCeti.pi_div_lt_sub_of_hasDerivAt hu hu' (fun x hx ↦ (hq x hx).le)
    ((nonempty_Ioo.2 hab).imp fun x hx ↦ ⟨hx, hq x hx⟩) (by simp [hya]) (by simp [hyb])
    fun x hx ↦ mul_ne_zero (sqrt_pos.2 (ha.trans hx.1)).ne' (hy₀ x hx)

/-- For `|ν| < 1/2`, an interval `(a, b)` with `a > 0` on which a real solution of Bessel's equation
of order `ν` has no zero is shorter than `π`. -/
theorem sub_lt_pi_of_bessel_ode (hν : |ν| < 1 / 2) (hy : ∀ x, 0 < x → HasDerivAt y (y' x) x)
    (hy' : ∀ x, 0 < x → HasDerivAt y' ((ν ^ 2 / x ^ 2 - 1) * y x - y' x / x) x) (ha : 0 < a)
    (hy₀ : ∀ x ∈ Ioo a b, y x ≠ 0) : b - a < π := by
  rcases le_or_gt b a with hab | hab
  · linarith [pi_pos]
  have hu (x : ℝ) (hx : x ∈ Icc a b) :=
    hasDerivAt_sqrt_mul (hy x (ha.trans_le hx.1)) (ha.trans_le hx.1).ne'
  have hu' (x : ℝ) (hx : x ∈ Icc a b) := hasDerivAt_deriv_sqrt_mul_of_bessel_ode
    (hy x (ha.trans_le hx.1)) (hy' x (ha.trans_le hx.1)) (ha.trans_le hx.1).ne'
  have hq (x : ℝ) (hx : x ∈ Ioo a b) : 1 ^ 2 < 1 - (ν ^ 2 - 1 / 4) / x ^ 2 := by
    have := div_neg_of_neg_of_pos (sq_lt_one_fourth hν) (pow_pos (ha.trans hx.1) 2)
    linarith
  simpa using TauCeti.sub_lt_pi_div_of_hasDerivAt one_pos hu hu' (fun x hx ↦ (hq x hx).le)
    ((nonempty_Ioo.2 hab).imp fun x hx ↦ ⟨hx, hq x hx⟩)
    fun x hx ↦ mul_ne_zero (sqrt_pos.2 (ha.trans hx.1)).ne' (hy₀ x hx)

/-- For `|ν| = 1/2`, consecutive positive zeros `a < b` of a real solution of Bessel's equation of
order `ν` have distance `π`. -/
theorem sub_eq_pi_of_bessel_ode (hν : |ν| = 1 / 2) (hy : ∀ x, 0 < x → HasDerivAt y (y' x) x)
    (hy' : ∀ x, 0 < x → HasDerivAt y' ((ν ^ 2 / x ^ 2 - 1) * y x - y' x / x) x) (ha : 0 < a)
    (hab : a < b) (hya : y a = 0) (hyb : y b = 0) (hy₀ : ∀ x ∈ Ioo a b, y x ≠ 0) : b - a = π := by
  have hu (x : ℝ) (hx : x ∈ Icc a b) :=
    hasDerivAt_sqrt_mul (hy x (ha.trans_le hx.1)) (ha.trans_le hx.1).ne'
  have hu' (x : ℝ) (hx : x ∈ Icc a b) := hasDerivAt_deriv_sqrt_mul_of_bessel_ode
    (hy x (ha.trans_le hx.1)) (hy' x (ha.trans_le hx.1)) (ha.trans_le hx.1).ne'
  have hq (x : ℝ) : 1 - (ν ^ 2 - 1 / 4) / x ^ 2 = 1 ^ 2 := by
    rw [← sq_abs, hν]
    norm_num
  have hu₀ (x : ℝ) (hx : x ∈ Ioo a b) : √x * y x ≠ 0 :=
    mul_ne_zero (sqrt_pos.2 (ha.trans hx.1)).ne' (hy₀ x hx)
  refine le_antisymm ?_ ?_
  · simpa using TauCeti.sub_le_pi_div_of_hasDerivAt one_pos hu hu' (fun x _ ↦ (hq x).ge) hu₀
  · simpa using TauCeti.pi_div_le_sub_of_hasDerivAt hab hu hu' (fun x _ ↦ (hq x).le) (by simp [hya])
      (by simp [hyb]) hu₀

/-- For `|ν| > 1/2` the gaps decrease: let `b` be a zero of a real solution of Bessel's equation
of order `ν`, and `a > 0` the last zero before `b`. If there is no zero in `(b, c)`, then
`c - b < b - a`. -/
theorem sub_lt_sub_of_bessel_ode_of_half_lt (hν : 1 / 2 < |ν|)
    (hy : ∀ x, 0 < x → HasDerivAt y (y' x) x)
    (hy' : ∀ x, 0 < x → HasDerivAt y' ((ν ^ 2 / x ^ 2 - 1) * y x - y' x / x) x) (ha : 0 < a)
    (hya : IsGreatest {x | x < b ∧ y x = 0} a) (hyb : y b = 0)
    (hy₁ : ∀ x ∈ Ioo b c, y x ≠ 0) : c - b < b - a := by
  have hu (x : ℝ) (hx : x ∈ Icc a c) :=
    hasDerivAt_sqrt_mul (hy x (ha.trans_le hx.1)) (ha.trans_le hx.1).ne'
  have hu' (x : ℝ) (hx : x ∈ Icc a c) := hasDerivAt_deriv_sqrt_mul_of_bessel_ode
    (hy x (ha.trans_le hx.1)) (hy' x (ha.trans_le hx.1)) (ha.trans_le hx.1).ne'
  have hq : StrictMonoOn (fun x ↦ 1 - (ν ^ 2 - 1 / 4) / x ^ 2) (Ioo a c) := fun s hs t _ hst ↦
    sub_lt_sub_left (div_lt_div_of_pos_left (one_fourth_lt_sq hν) (pow_pos (ha.trans hs.1) 2)
      (pow_lt_pow_left₀ hst (ha.trans hs.1).le two_ne_zero)) 1
  refine TauCeti.sub_lt_sub_of_hasDerivAt_of_strictMonoOn hu hu' hq
    ⟨⟨hya.1.1, by simp [hya.1.2]⟩, fun x hx ↦ ?_⟩ (by simp [hyb])
    fun x hx ↦ mul_ne_zero (sqrt_pos.2 ((ha.trans hya.1.1).trans hx.1)).ne' (hy₁ x hx)
  by_contra! hax
  exact hax.not_ge (hya.2 ⟨hx.1, (mul_eq_zero.1 hx.2).resolve_left (sqrt_pos.2 (ha.trans hax)).ne'⟩)

/-- For `|ν| < 1/2` the gaps increase: let `b` be a zero of a real solution of Bessel's equation
of order `ν`, and `c` the first zero after `b`. If there is no zero in `(a, b)`, where `a > 0`, then
`b - a < c - b`. -/
theorem sub_lt_sub_of_bessel_ode_of_lt_half (hν : |ν| < 1 / 2)
    (hy : ∀ x, 0 < x → HasDerivAt y (y' x) x)
    (hy' : ∀ x, 0 < x → HasDerivAt y' ((ν ^ 2 / x ^ 2 - 1) * y x - y' x / x) x) (ha : 0 < a)
    (hyb : y b = 0) (hyc : IsLeast {x | b < x ∧ y x = 0} c)
    (hy₀ : ∀ x ∈ Ioo a b, y x ≠ 0) : b - a < c - b := by
  rcases le_or_gt b a with hba | hab
  · linarith [hyc.1.1]
  have hu (x : ℝ) (hx : x ∈ Icc a c) :=
    hasDerivAt_sqrt_mul (hy x (ha.trans_le hx.1)) (ha.trans_le hx.1).ne'
  have hu' (x : ℝ) (hx : x ∈ Icc a c) := hasDerivAt_deriv_sqrt_mul_of_bessel_ode
    (hy x (ha.trans_le hx.1)) (hy' x (ha.trans_le hx.1)) (ha.trans_le hx.1).ne'
  have hq : StrictAntiOn (fun x ↦ 1 - (ν ^ 2 - 1 / 4) / x ^ 2) (Ioo a c) := fun s hs t _ hst ↦ by
    have hs₀ : 0 < s := ha.trans hs.1
    have := div_lt_div_of_pos_left (neg_pos.2 (sq_lt_one_fourth hν)) (pow_pos hs₀ 2)
      (pow_lt_pow_left₀ hst hs₀.le two_ne_zero)
    rw [neg_div, neg_div] at this
    linarith
  exact TauCeti.sub_lt_sub_of_hasDerivAt_of_strictAntiOn hu hu' hq (by simp [hyb])
    ⟨⟨hyc.1.1, by simp [hyc.1.2]⟩, fun x hx ↦ hyc.2 ⟨hx.1, (mul_eq_zero.1 hx.2).resolve_left
      (sqrt_pos.2 ((ha.trans hab).trans hx.1)).ne'⟩⟩
    fun x hx ↦ mul_ne_zero (sqrt_pos.2 (ha.trans hx.1)).ne' (hy₀ x hx)

/-! ### Real cylinder functions -/

/-- For real `ν`, `α`, `β` the function `y = α J_ν + β Y_ν` is differentiable on `(0, ∞)`. -/
theorem differentiableAt_cylinder (ν α β : ℝ) (hx : 0 < x) :
    DifferentiableAt ℝ (fun t : ℝ ↦ α * besselJ ν t + β * (Complex.besselY ν t).re) x :=
  ((hasDerivAt_besselJ ν hx.ne').differentiableAt.const_mul α).add
    ((Complex.analyticOnNhd_besselY ν x
      (Complex.ofReal_mem_slitPlane.2 hx)).differentiableAt.hasDerivAt.real_of_complex
        |>.differentiableAt.const_mul β)

/-- For real `ν`, `α`, `β` the function `y = α J_ν + β Y_ν` solves Bessel's equation
`y'' = (ν²/x² - 1) y - y'/x` on `(0, ∞)`. -/
theorem hasDerivAt_deriv_cylinder (ν α β : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv fun t : ℝ ↦ α * besselJ ν t + β * (Complex.besselY ν t).re)
      ((ν ^ 2 / x ^ 2 - 1) * (α * besselJ ν x + β * (Complex.besselY ν x).re) -
        deriv (fun t : ℝ ↦ α * besselJ ν t + β * (Complex.besselY ν t).re) x / x) x := by
  have hz {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 ht
  have hY {t : ℝ} (ht : 0 < t) : HasDerivAt (fun t : ℝ ↦ (Complex.besselY ν t).re)
      (deriv (Complex.besselY ν) t).re t :=
    (Complex.analyticOnNhd_besselY ν t (hz ht)).differentiableAt.hasDerivAt.real_of_complex
  have hd {t : ℝ} (ht : 0 < t) :
      deriv (fun t : ℝ ↦ α * besselJ ν t + β * (Complex.besselY ν t).re) t =
        α * deriv (besselJ ν) t + β * (deriv (Complex.besselY ν) t).re :=
    (((hasDerivAt_besselJ ν ht.ne').differentiableAt.hasDerivAt.const_mul α).add
      ((hY ht).const_mul β)).deriv
  have hx₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have hode : deriv (deriv (Complex.besselY ν)) x = ((ν ^ 2 / x ^ 2 - 1 : ℝ) : ℂ) *
      Complex.besselY ν x - deriv (Complex.besselY ν) x / x := by
    have h := Complex.bessel_ode_div_sq hx₀ (Complex.besselY_ode ν (hz hx))
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h
    push_cast
    linear_combination h
  have hY' := (Complex.analyticOnNhd_besselY ν x
    (hz hx)).deriv.differentiableAt.hasDerivAt.real_of_complex
  rw [hode, Complex.sub_re, Complex.re_ofReal_mul, Complex.div_ofReal_re] at hY'
  refine ((((hasDerivAt_deriv_besselJ ν hx.ne').const_mul α).add
    (hY'.const_mul β)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [hd hx]
    ring
  · filter_upwards [lt_mem_nhds hx] with t ht
    exact hd ht

/-- **The spacing of the zeros of real cylinder functions.** Consecutive positive zeros `a < b` of
`α J_ν + β Y_ν`, for real `ν`, `α`, `β`, satisfy `b - a > π` for `|ν| > 1/2`, `b - a < π` for
`|ν| < 1/2`, and `b - a = π` for `|ν| = 1/2`. -/
theorem cylinder_zero_spacing {α β : ℝ} (ha : 0 < a) (hab : a < b)
    (hya : α * besselJ ν a + β * (Complex.besselY ν a).re = 0)
    (hyb : α * besselJ ν b + β * (Complex.besselY ν b).re = 0)
    (hy₀ : ∀ x ∈ Ioo a b, α * besselJ ν x + β * (Complex.besselY ν x).re ≠ 0) :
    (1 / 2 < |ν| → π < b - a) ∧ (|ν| < 1 / 2 → b - a < π) ∧ (|ν| = 1 / 2 → b - a = π) := by
  have hy (x : ℝ) (hx : 0 < x) := (differentiableAt_cylinder ν α β hx).hasDerivAt
  have hy' (x : ℝ) (hx : 0 < x) := hasDerivAt_deriv_cylinder ν α β hx
  exact ⟨fun h ↦ pi_lt_sub_of_bessel_ode h hy hy' ha hab hya hyb hy₀,
    fun h ↦ sub_lt_pi_of_bessel_ode h hy hy' ha hy₀,
    fun h ↦ sub_eq_pi_of_bessel_ode h hy hy' ha hab hya hyb hy₀⟩

/-- **Monotonicity of the gaps for real cylinder functions.** For three consecutive positive zeros
`a < b < c` of `α J_ν + β Y_ν`, with real `ν`, `α`, `β`, the second gap is smaller than the first
for `|ν| > 1/2` and larger for `|ν| < 1/2`. -/
theorem cylinder_zero_spacing_monotone {α β : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hya : α * besselJ ν a + β * (Complex.besselY ν a).re = 0)
    (hyb : α * besselJ ν b + β * (Complex.besselY ν b).re = 0)
    (hyc : α * besselJ ν c + β * (Complex.besselY ν c).re = 0)
    (hy₀ : ∀ x ∈ Ioo a b, α * besselJ ν x + β * (Complex.besselY ν x).re ≠ 0)
    (hy₁ : ∀ x ∈ Ioo b c, α * besselJ ν x + β * (Complex.besselY ν x).re ≠ 0) :
    (1 / 2 < |ν| → c - b < b - a) ∧ (|ν| < 1 / 2 → b - a < c - b) := by
  have hy (x : ℝ) (hx : 0 < x) := (differentiableAt_cylinder ν α β hx).hasDerivAt
  have hy' (x : ℝ) (hx : 0 < x) := hasDerivAt_deriv_cylinder ν α β hx
  exact ⟨fun h ↦ sub_lt_sub_of_bessel_ode_of_half_lt h hy hy' ha
      ⟨⟨hab, hya⟩, fun x hx ↦ not_lt.1 fun hax ↦ hy₀ x ⟨hax, hx.1⟩ hx.2⟩ hyb hy₁,
    fun h ↦ sub_lt_sub_of_bessel_ode_of_lt_half h hy hy' ha hyb
      ⟨⟨hbc, hyc⟩, fun x hx ↦ not_lt.1 fun hxc ↦ hy₁ x ⟨hx.1, hxc⟩ hx.2⟩ hy₀⟩

/-! ### The zeros of `J_ν` -/

/-- The spacing of consecutive positive zeros of `J_ν` (Temme, Theorem 9.3): more than `π` for
`|ν| > 1/2`, less than `π` for `|ν| < 1/2`, and exactly `π` for `|ν| = 1/2`. -/
theorem besselJZero_succ_sub_besselJZero (ν : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 < |ν| → π < besselJZero ν (m + 1) - besselJZero ν m) ∧
      (|ν| < 1 / 2 → besselJZero ν (m + 1) - besselJZero ν m < π) ∧
      (|ν| = 1 / 2 → besselJZero ν (m + 1) - besselJZero ν m = π) := by
  have h := cylinder_zero_spacing (ν := ν) (α := 1) (β := 0) (besselJZero_pos ν m)
    (besselJZero_lt_besselJZero_add_one ν hm) (by simp) (by simp)
  simp only [one_mul, zero_mul, add_zero] at h
  exact h fun x hx ↦ besselJ_ne_zero_of_mem_Ioo_besselJZero hx

private theorem besselJZero_sub_lt_sub (ν : ℝ) (n : ℕ) :
    (1 / 2 < |ν| → besselJZero ν (n + 3) - besselJZero ν (n + 2) <
        besselJZero ν (n + 2) - besselJZero ν (n + 1)) ∧
      (|ν| < 1 / 2 → besselJZero ν (n + 2) - besselJZero ν (n + 1) <
        besselJZero ν (n + 3) - besselJZero ν (n + 2)) := by
  have h := cylinder_zero_spacing_monotone (ν := ν) (α := 1) (β := 0) (besselJZero_pos ν (n + 1))
    (besselJZero_lt_besselJZero_add_one ν n.succ_pos)
    (besselJZero_lt_besselJZero_add_one ν (n + 1).succ_pos) (by simp) (by simp) (by simp)
  simp only [one_mul, zero_mul, add_zero] at h
  exact h (fun x hx ↦ besselJ_ne_zero_of_mem_Ioo_besselJZero hx)
    fun x hx ↦ besselJ_ne_zero_of_mem_Ioo_besselJZero hx

/-- For `|ν| > 1/2` the gaps `j_{ν,m+1} - j_{ν,m}`, `m ≥ 1`, decrease strictly. -/
theorem strictAnti_besselJZero_sub (hν : 1 / 2 < |ν|) :
    StrictAnti fun n ↦ besselJZero ν (n + 2) - besselJZero ν (n + 1) :=
  strictAnti_nat_of_succ_lt fun n ↦ (besselJZero_sub_lt_sub ν n).1 hν

/-- For `|ν| < 1/2` the gaps `j_{ν,m+1} - j_{ν,m}`, `m ≥ 1`, increase strictly. -/
theorem strictMono_besselJZero_sub (hν : |ν| < 1 / 2) :
    StrictMono fun n ↦ besselJZero ν (n + 2) - besselJZero ν (n + 1) :=
  strictMono_nat_of_lt_succ fun n ↦ (besselJZero_sub_lt_sub ν n).2 hν

end Real
