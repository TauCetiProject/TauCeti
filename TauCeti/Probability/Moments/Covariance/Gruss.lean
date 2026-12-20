/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The Cauchy–Schwarz and Grüss inequalities for covariances

For square-integrable real functions `X` and `Y` under a finite measure, the covariance satisfies
`cov[X, Y] ^ 2 ≤ Var[X] * Var[Y]`. Under a probability measure, Popoviciu's inequality bounds the
variance of a function with values in `[m, M]` by `((M - m) / 2) ^ 2`. Together they give the
**Grüss inequality** for measurable `f` with values in `[m, M]` and `g` with values in `[r, R]`:

`|∫ f g - (∫ f) (∫ g)| ≤ (M - m) (R - r) / 4`.

The constant `1 / 4` is the best possible: for all bounds `m ≤ M` and `r ≤ R`, equality holds for
some pair of functions on `Bool` with the uniform probability measure.

## Main results

* `TauCeti.sq_covariance_le_variance_mul_variance`: `cov[X, Y] ^ 2 ≤ Var[X] * Var[Y]`;
* `TauCeti.abs_integral_mul_sub_le`: the Grüss inequality;
* `TauCeti.exists_abs_integral_mul_sub_eq`: the Grüss inequality is sharp for all bounds.

## References

* D. S. Mitrinović, *Analytic Inequalities*, Springer, 1970, §2.13, (1).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Cauchy–Schwarz for covariances.** The square of the covariance of two square-integrable
functions under a finite measure is at most the product of their variances. -/
theorem sq_covariance_le_variance_mul_variance [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) : cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  rw [covariance, variance_eq_integral hX.aemeasurable, variance_eq_integral hY.aemeasurable]
  exact sq_integral_mul_le_integral_sq_mul_integral_sq (hX.sub (memLp_const _))
    (hY.sub (memLp_const _))

/-- **The Grüss inequality.** If `f` has values in `[m, M]` and `g` in `[r, R]` almost everywhere
for a probability measure `μ`, then the integral of `f * g` differs from the product of the
integrals of `f` and `g` by at most `(M - m) * (R - r) / 4`. -/
theorem abs_integral_mul_sub_le [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) {m M r R : ℝ}
    (hfb : ∀ᵐ a ∂μ, f a ∈ Icc m M) (hgb : ∀ᵐ a ∂μ, g a ∈ Icc r R) :
    |∫ a, f a * g a ∂μ - (∫ a, f a ∂μ) * ∫ a, g a ∂μ| ≤ (M - m) * (R - r) / 4 := by
  obtain ⟨a, hfa, hga⟩ := (hfb.and hgb).exists
  have hm : 0 ≤ M - m := sub_nonneg.2 (hfa.1.trans hfa.2)
  have hr : 0 ≤ R - r := sub_nonneg.2 (hga.1.trans hga.2)
  have hf2 : MemLp f 2 μ := memLp_of_bounded hfb hf 2
  have hg2 : MemLp g 2 μ := memLp_of_bounded hgb hg 2
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc (∫ a, f a * g a ∂μ - (∫ a, f a ∂μ) * ∫ a, g a ∂μ) ^ 2
      = cov[f, g; μ] ^ 2 := by simp only [covariance_eq_sub hf2 hg2, Pi.mul_apply]
    _ ≤ Var[f; μ] * Var[g; μ] := sq_covariance_le_variance_mul_variance hf2 hg2
    _ ≤ ((M - m) / 2) ^ 2 * ((R - r) / 2) ^ 2 := by
        gcongr
        · exact variance_le_sq_of_bounded hfb hf.aemeasurable
        · exact variance_le_sq_of_bounded hgb hg.aemeasurable
    _ = ((M - m) * (R - r) / 4) ^ 2 := by ring

/-- **The Grüss inequality is sharp.** For all `m ≤ M` and `r ≤ R` there are functions on `Bool`,
with values in `[m, M]` and `[r, R]`, for which equality holds in
`TauCeti.abs_integral_mul_sub_le` under the uniform probability measure. -/
theorem exists_abs_integral_mul_sub_eq {m M r R : ℝ} (hm : m ≤ M) (hr : r ≤ R) :
    ∃ f g : Bool → ℝ, (∀ a, f a ∈ Icc m M) ∧ (∀ a, g a ∈ Icc r R) ∧
      |∫ a, f a * g a ∂uniformOn univ - (∫ a, f a ∂uniformOn univ) * ∫ a, g a ∂uniformOn univ| =
        (M - m) * (R - r) / 4 := by
  have hint (h : Bool → ℝ) : ∫ a, h a ∂uniformOn univ = (h true + h false) / 2 := by
    rw [Probability.integral_uniformOn_univ, Fintype.sum_bool, Fintype.card_bool, smul_eq_mul,
      Nat.cast_ofNat, inv_mul_eq_div]
  -- Both functions take their largest value at `true`.
  refine ⟨fun a ↦ if a then M else m, fun a ↦ if a then R else r, by simp [hm], by simp [hr], ?_⟩
  have h0 : 0 ≤ (M - m) * (R - r) / 4 := by
    have := sub_nonneg.2 hm
    have := sub_nonneg.2 hr
    positivity
  rw [← abs_of_nonneg h0]
  refine congrArg _ ?_
  simp only [hint, ite_true, Bool.false_eq_true, ite_false]
  ring

end TauCeti
