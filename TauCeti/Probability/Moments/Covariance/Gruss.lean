/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# Grüss's inequality

For random variables `f` and `g` on a probability space with `m ≤ f ≤ M` and `r ≤ g ≤ R` almost
everywhere, Grüss's inequality bounds the difference between the mean of the product and the
product of the means:

`|∫ f g - (∫ f) (∫ g)| ≤ (M - m) (R - r) / 4`.

The left-hand side is the absolute value of the covariance of `f` and `g`. By the Cauchy–Schwarz
inequality for covariances its square is at most `Var f * Var g`, and Popoviciu's inequality
(`ProbabilityTheory.variance_le_sq_of_bounded`) bounds the two variances by `((M - m) / 2) ^ 2` and
`((R - r) / 2) ^ 2`.

The constant `1/4` is best possible. Under a law giving mass `1/2` to each of two points `a` and
`b`, the covariance of `f` and `g` is `(f a - f b) (g a - g b) / 4`
(`TauCeti.Probability.covariance_bernoulliMeasure`), so equality holds when `f` and `g` take their
upper bounds at `a` and their lower bounds at `b`.

## Main results

* `TauCeti.abs_covariance_le_of_bounded`: Grüss's inequality for the covariance.
* `TauCeti.abs_integral_mul_sub_le`: Grüss's inequality for the integrals.
* `TauCeti.exists_abs_integral_mul_sub_eq`: equality is attained for all bounds `m ≤ M`, `r ≤ R`.

## References

* D. S. Mitrinović, *Analytic Inequalities*, Springer, 1970, §2.13, (1), p. 70.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

section Bound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ} {m M r R : ℝ}

/-- **Grüss's inequality** for the covariance: if `m ≤ f ≤ M` and `r ≤ g ≤ R` almost everywhere
on a probability space, then `|cov[f, g]| ≤ (M - m) (R - r) / 4`. -/
theorem abs_covariance_le_of_bounded (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hfb : ∀ᵐ a ∂μ, f a ∈ Set.Icc m M)
    (hgb : ∀ᵐ a ∂μ, g a ∈ Set.Icc r R) :
    |cov[f, g; μ]| ≤ (M - m) * (R - r) / 4 := by
  have hmM : m ≤ M := hfb.exists.elim fun _ h ↦ h.1.trans h.2
  have hrR : r ≤ R := hgb.exists.elim fun _ h ↦ h.1.trans h.2
  have h₀ : 0 ≤ (M - m) * (R - r) := mul_nonneg (sub_nonneg.2 hmM) (sub_nonneg.2 hrR)
  refine abs_le_of_sq_le_sq ?_ (div_nonneg h₀ zero_le_four)
  calc cov[f, g; μ] ^ 2 ≤ Var[f; μ] * Var[g; μ] :=
        sq_covariance_le_variance_mul_variance (memLp_of_bounded hfb hf 2)
          (memLp_of_bounded hgb hg 2)
    _ ≤ ((M - m) / 2) ^ 2 * ((R - r) / 2) ^ 2 :=
        mul_le_mul (variance_le_sq_of_bounded hfb hf.aemeasurable)
          (variance_le_sq_of_bounded hgb hg.aemeasurable) (variance_nonneg _ _) (sq_nonneg _)
    _ = ((M - m) * (R - r) / 4) ^ 2 := by ring

/-- **Grüss's inequality**: if `m ≤ f ≤ M` and `r ≤ g ≤ R` almost everywhere on a probability
space, then `|∫ f g - (∫ f) (∫ g)| ≤ (M - m) (R - r) / 4`. The constant is best possible, by
`TauCeti.exists_abs_integral_mul_sub_eq`. -/
theorem abs_integral_mul_sub_le (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfb : ∀ᵐ a ∂μ, f a ∈ Set.Icc m M) (hgb : ∀ᵐ a ∂μ, g a ∈ Set.Icc r R) :
    |∫ a, f a * g a ∂μ - (∫ a, f a ∂μ) * ∫ a, g a ∂μ| ≤ (M - m) * (R - r) / 4 := by
  simpa only [covariance_eq_sub (memLp_of_bounded hfb hf 2) (memLp_of_bounded hgb hg 2),
    Pi.mul_apply] using abs_covariance_le_of_bounded hf hg hfb hgb

end Bound

/-- **Grüss's inequality is sharp**: for all bounds `m ≤ M` and `r ≤ R` there are functions with
values in `[m, M]` and `[r, R]` on a probability space with two points for which
`TauCeti.abs_integral_mul_sub_le` is an equality. -/
theorem exists_abs_integral_mul_sub_eq {m M r R : ℝ} (hm : m ≤ M) (hr : r ≤ R) :
    ∃ (μ : Measure Bool) (f g : Bool → ℝ), IsProbabilityMeasure μ ∧
      (∀ a, f a ∈ Set.Icc m M) ∧ (∀ a, g a ∈ Set.Icc r R) ∧
        |∫ a, f a * g a ∂μ - (∫ a, f a ∂μ) * ∫ a, g a ∂μ| = (M - m) * (R - r) / 4 := by
  refine ⟨Ber(true, false, unitInterval.half), (cond · M m), (cond · R r), inferInstance,
    by simp [hm], by simp [hr], ?_⟩
  have h := Probability.covariance_bernoulliMeasure true false unitInterval.half
    (cond · M m) (cond · R r)
  rw [covariance_eq_sub .of_discrete .of_discrete] at h
  simp only [Pi.mul_apply, Bool.cond_true, Bool.cond_false] at h
  have h₀ : 0 ≤ (M - m) * (R - r) := mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hr)
  rw [h, abs_of_nonneg] <;> norm_num <;> linarith

end TauCeti
