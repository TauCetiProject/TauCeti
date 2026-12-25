/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.NegInvariant
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.Moments.PowerTail
import TauCeti.Probability.Moments.Tail.Abelian

/-!
# Characteristic functions of laws with the same power-law tails

Let `μ` and `ν` be probability measures on `ℝ` whose tails obey the same power laws: for some
`α < 2` and constants `c₁`, `c₂`,

`x ^ α μ (x, ∞) → c₁`, `x ^ α ν (x, ∞) → c₁`, `x ^ α μ (-∞, -x) → c₂`, `x ^ α ν (-∞, -x) → c₂`

as `x → ∞`. This file compares their characteristic functions at the origin: `φ_μ(t) - φ_ν(t)` is
`o(|t| ^ α)` as `t → 0` in each of the following cases.

* `α < 1`.
* `1 < α < 2`, and `μ` and `ν` have the same mean. The means exist because `α > 1`.
* `α < 2`, and `μ` and `ν` are symmetric.

When `ν` is a stable law of index `α`, the conclusion is the first-order condition for normal
attraction of `μ` to `ν`, which is thus read off from the tails of `μ`.

The constants `c₁` and `c₂` may vanish. Without symmetry the index `α = 1` is excluded. The standard
Cauchy law and its translate by `1` have the same tail constants, and their characteristic functions
`exp (-|t|)` and `exp (i t - |t|)` differ by a quantity of order `|t|`.

Each case applies `TauCeti.isLittleO_integral_comp_mul_sub` to one function `g` that is `O(|x| ^ p)`
at the origin and `O(|x| ^ q)` at infinity for some `q < α < p`: these are `exp (i x) - 1`,
`exp (i x) - 1 - i x` and `cos x - 1`.

## Main results

* `TauCeti.isLittleO_charFun_sub_of_tendsto_tails_of_lt_one`: the case `α < 1`.
* `TauCeti.isLittleO_charFun_sub_of_tendsto_tails_of_one_lt`: the case `1 < α < 2`, for equal means.
* `TauCeti.isLittleO_charFun_sub_of_tendsto_tail_of_isNegInvariant`: the case `α < 2`, for
  symmetric laws.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Chapter II, §6.
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Cambridge University Press,
  1987, §8.1.
-/

public section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α c₁ c₂ : ℝ}

/-- The difference of the characteristic functions of two probability measures tends to zero at the
origin. -/
private theorem tendsto_charFun_sub_nhds_zero :
    Tendsto (fun t ↦ charFun μ t - charFun ν t) (𝓝 0) (𝓝 0) := by
  simpa using (by fun_prop : Continuous fun t : ℝ ↦ charFun μ t - charFun ν t).tendsto 0

/-- The Lipschitz bound `|exp (i x) - 1| ≤ |x|`. -/
private theorem norm_exp_ofReal_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - 1‖ ≤ |x| := by
  simpa [mul_comm] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)

/-- **Laws with the same power-law tails of index `α < 1`.** If `x ^ α μ (x, ∞)` and
`x ^ α ν (x, ∞)` have the same limit as `x → ∞`, and likewise for the left tails, then the
characteristic functions of `μ` and `ν` differ by `o(|t| ^ α)` at the origin. -/
theorem isLittleO_charFun_sub_of_tendsto_tails_of_lt_one (hα : α < 1)
    (hμ₁ : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c₁))
    (hμ₂ : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop (𝓝 c₂))
    (hν₁ : Tendsto (fun x : ℝ ↦ x ^ α * ν.real (Ioi x)) atTop (𝓝 c₁))
    (hν₂ : Tendsto (fun x : ℝ ↦ x ^ α * ν.real (Iio (-x))) atTop (𝓝 c₂)) :
    (fun t ↦ charFun μ t - charFun ν t) =o[𝓝 0] fun t : ℝ ↦ |t| ^ α := by
  rcases le_or_gt α 0 with hα0 | hα0
  · simpa only [Real.norm_eq_abs] using
      isLittleO_norm_rpow_of_nonpos tendsto_charFun_sub_nhds_zero hα0
  have hφ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
      ∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1) ∂ρ = charFun ρ t - 1 := by
    simp only [Complex.ofReal_mul]
    rw [integral_sub (integrable_exp_mul_mul_I t) (integrable_const _), charFun_apply_real]
    simp
  refine (isLittleO_integral_comp_mul_sub (g := fun x : ℝ ↦ Complex.exp (x * Complex.I) - 1)
    (K := 2) (p := 1) (q := 0) hα0 hα (by fun_prop) (fun x ↦ ?_) (fun x ↦ ?_)
    hμ₁ hμ₂ hν₁ hν₂).congr_left fun t ↦ by simp only [hφ]; ring
  · rw [rpow_one]
    linarith [norm_exp_ofReal_mul_I_sub_one_le x, abs_nonneg x]
  · refine (norm_sub_le _ _).trans ?_
    norm_num [Complex.norm_exp_ofReal_mul_I]

/-- **Laws with the same mean and the same power-law tails of index `1 < α < 2`.** If
`x ^ α μ (x, ∞)` and `x ^ α ν (x, ∞)` have the same limit as `x → ∞`, likewise for the left tails,
and `μ` and `ν` have the same mean, then their characteristic functions differ by `o(|t| ^ α)` at
the origin. -/
theorem isLittleO_charFun_sub_of_tendsto_tails_of_one_lt (hα1 : 1 < α) (hα : α < 2)
    (hμ₁ : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c₁))
    (hμ₂ : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop (𝓝 c₂))
    (hν₁ : Tendsto (fun x : ℝ ↦ x ^ α * ν.real (Ioi x)) atTop (𝓝 c₁))
    (hν₂ : Tendsto (fun x : ℝ ↦ x ^ α * ν.real (Iio (-x))) atTop (𝓝 c₂))
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) :
    (fun t ↦ charFun μ t - charFun ν t) =o[𝓝 0] fun t : ℝ ↦ |t| ^ α := by
  have hφ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ)
      (h₁ : Tendsto (fun x : ℝ ↦ x ^ α * ρ.real (Ioi x)) atTop (𝓝 c₁))
      (h₂ : Tendsto (fun x : ℝ ↦ x ^ α * ρ.real (Iio (-x))) atTop (𝓝 c₂)) :
      ∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * x : ℝ) * Complex.I) ∂ρ =
        charFun ρ t - 1 - (t * ∫ x, x ∂ρ : ℝ) * Complex.I := by
    have hx : Integrable (fun x : ℝ ↦ x) ρ := by
      refine (integrable_norm_iff aestronglyMeasurable_id).1 ?_
      simpa using (aemeasurable_id' (μ := ρ)).integrable_abs_rpow_of_isBigO_tails (p := 1)
        zero_le_one hα1 (by simpa only [Ioi_def] using h₁.isBigO_one ℝ)
        (by simpa only [Iio_def] using h₂.isBigO_one ℝ)
    have he : Integrable (fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I)) ρ := by
      simpa only [Complex.ofReal_mul] using integrable_exp_mul_mul_I (μ := ρ) t
    have hc : Integrable (fun _ : ℝ ↦ (1 : ℂ)) ρ := integrable_const 1
    have ht : Integrable (fun x : ℝ ↦ ((t * x : ℝ) : ℂ) * Complex.I) ρ :=
      (hx.const_mul t).ofReal.mul_const _
    have he1 : Integrable (fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I) - 1) ρ := he.sub hc
    rw [integral_sub he1 ht, integral_sub he hc, integral_mul_const, integral_complex_ofReal,
      integral_const_mul, charFun_apply_real]
    simp
  refine (isLittleO_integral_comp_mul_sub
    (g := fun x : ℝ ↦ Complex.exp (x * Complex.I) - 1 - x * Complex.I)
    (K := 2) (p := 2) (q := 1) hα1 hα (by fun_prop) (fun x ↦ ?_) (fun x ↦ ?_)
    hμ₁ hμ₂ hν₁ hν₂).congr_left fun t ↦ by
      simp only [hφ μ t hμ₁ hμ₂, hφ ν t hν₁ hν₂, hmean]; ring
  · rw [rpow_two, sq_abs]
    linarith [norm_exp_ofReal_mul_I_sub_one_sub_le x, sq_nonneg x]
  · refine (norm_sub_le _ _).trans ?_
    rw [rpow_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith [norm_exp_ofReal_mul_I_sub_one_le x]

/-- **Symmetric laws with the same power-law tail of index `α < 2`.** If `μ` and `ν` are invariant
under `x ↦ -x`, and `x ^ α μ (x, ∞)` and `x ^ α ν (x, ∞)` have the same limit as `x → ∞`, then the
characteristic functions of `μ` and `ν` differ by `o(|t| ^ α)` at the origin. The index `α = 1` is
allowed. -/
theorem isLittleO_charFun_sub_of_tendsto_tail_of_isNegInvariant [μ.IsNegInvariant]
    [ν.IsNegInvariant] (hα : α < 2)
    (hμ : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c₁))
    (hν : Tendsto (fun x : ℝ ↦ x ^ α * ν.real (Ioi x)) atTop (𝓝 c₁)) :
    (fun t ↦ charFun μ t - charFun ν t) =o[𝓝 0] fun t : ℝ ↦ |t| ^ α := by
  rcases le_or_gt α 0 with hα0 | hα0
  · simpa only [Real.norm_eq_abs] using
      isLittleO_norm_rpow_of_nonpos tendsto_charFun_sub_nhds_zero hα0
  have hφ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] [ρ.IsNegInvariant] (t : ℝ) :
      ((∫ x, (cos (t * x) - 1) ∂ρ : ℝ) : ℂ) = charFun ρ t - 1 := by
    have hcos : Integrable (fun x ↦ cos (t * x)) ρ :=
      .of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
        (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using abs_cos_le_one _)
    have him := isNegInvariant_iff_forall_charFun_im_eq_zero.1 ‹ρ.IsNegInvariant› t
    rw [integral_sub hcos (integrable_const _), integral_cos_mul_eq_re_charFun]
    apply Complex.ext <;> simp [him]
  refine (Complex.isLittleO_ofReal_left.2 (isLittleO_integral_comp_mul_sub
    (g := fun x : ℝ ↦ cos x - 1)
    (K := 2) (p := 2) (q := 0) hα0 hα (by fun_prop) (fun x ↦ ?_) (fun x ↦ ?_)
    hμ (by simpa only [Measure.measureReal_Iio_neg_eq_measureReal_Ioi] using hμ)
    hν (by simpa only [Measure.measureReal_Iio_neg_eq_measureReal_Ioi] using hν))).congr_left
    fun t ↦ by
      rw [Complex.ofReal_sub, hφ, hφ]; ring
  · rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [cos_le_one x]), rpow_two,
      sq_abs]
    linarith [one_sub_sq_div_two_le_cos (x := x), sq_nonneg x]
  · rw [Real.norm_eq_abs, rpow_zero, abs_le]
    constructor <;> linarith [cos_le_one x, neg_one_le_cos x]

end TauCeti
