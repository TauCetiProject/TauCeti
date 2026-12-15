/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Weighted
public import TauCeti.Probability.ImportanceSampling.Basic
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Decomposition.SingularPart

/-!
# Importance sampling: the optimal proposal

Under the support condition `p.withDensity (‖f ·‖ₑ) ≪ q`, the importance sampling estimate of
`μ = ∫ f dp` from samples of law `q` is unbiased, and its variance per sample is the second moment
`∫ (f w)² dq` minus `μ²`, where `w = dp/dq` is the importance weight `TauCeti.isWeight p q`. This
file shows that the second moment is bounded below independently of `q`, and that the bound is
attained by the proposal proportional to `|f| p`.

* `TauCeti.sq_lintegral_le_lintegral_mul_isWeight_sq` (Kahn–Marshall): for a σ-finite target `p`
  and every proposal `q` that is a probability measure (or the zero measure) satisfying the support
  condition,
  `(∫⁻ ‖f‖ₑ dp)² ≤ ∫⁻ ‖f w‖ₑ² dq`. So for integrable `f`, no such probability measure `q`
  gives the importance sampling estimate a variance per sample below `(∫ |f| dp)² - μ²`. The
  bound for a proposal of arbitrary mass, such as a sub-probability measure, is
  `TauCeti.sq_lintegral_le_measure_univ_mul_lintegral_mul_isWeight_sq`; it also assumes that `p`
  has a Lebesgue decomposition with respect to `q` (automatic when `q` is σ-finite).
* `TauCeti.optimalProposal p f`, the measure `(∫⁻ ‖f‖ₑ dp)⁻¹ • p.withDensity (‖f ·‖ₑ)`
  proportional to `|f| p`: the weighted measure `p.weighted (‖f ·‖₊)`. It is a probability
  measure when `0 < ∫⁻ ‖f‖ₑ dp < ∞`, and the zero measure otherwise.
* `TauCeti.isWeight_optimalProposal`: its importance weight is `(∫ |f| dp) / |f|`, almost
  everywhere for the optimal proposal.
* `TauCeti.lintegral_mul_isWeight_optimalProposal_sq`: the optimal proposal attains the bound,
  `∫⁻ ‖f w‖ₑ² dq = (∫⁻ ‖f‖ₑ dp)²`. When `f ≥ 0` and `0 < μ`, this second moment is `μ²`, so
  the importance sampling estimate under the optimal proposal has variance `0`.

The lower bound is the Cauchy–Schwarz inequality `(∫ |f| w dq)² ≤ q(α) ∫ (f w)² dq`, after
`∫ |f| dp = ∫ |f| w dq` (the support condition); it holds with no measurability assumption on `f`.
Under the optimal proposal, `|f w|` is the constant `∫ |f| dp` almost everywhere.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, chapter 9 (Importance sampling), §9.1,
  pp. 5–6, where the optimal proposal is attributed to H. Kahn and A. W. Marshall (1953).
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {p q : Measure α} {f : α → ℝ}

/-! ### The Kahn–Marshall lower bound -/

/-- **Kahn–Marshall lower bound, for a proposal of any mass.** For a σ-finite target `p` and a
proposal `q` such that `p` has a Lebesgue decomposition with respect to `q` (for example, `q`
σ-finite) and the support condition `p.withDensity (‖f ·‖ₑ) ≪ q` holds,
`(∫⁻ ‖f‖ₑ dp)² ≤ q(α) ∫⁻ ‖f w‖ₑ² dq`, where `w` is the importance weight `dp/dq`. -/
theorem sq_lintegral_le_measure_univ_mul_lintegral_mul_isWeight_sq [SigmaFinite p]
    [p.HaveLebesgueDecomposition q] (hfq : p.withDensity (‖f ·‖ₑ) ≪ q) :
    (∫⁻ x, ‖f x‖ₑ ∂p) ^ 2 ≤ q Set.univ * ∫⁻ x, ‖f x * isWeight p q x‖ₑ ^ 2 ∂q := by
  -- Pass to a measurable minorant `φ` of `‖f‖ₑ` with the same integral against `p`.
  obtain ⟨φ, hφ, hφf, hφeq⟩ := exists_measurable_le_lintegral_eq p fun x ↦ ‖f x‖ₑ
  have hφq : p.withDensity φ ≪ q :=
    (absolutelyContinuous_of_le (withDensity_mono (ae_of_all _ hφf))).trans hfq
  rw [hφeq, ← lintegral_rnDeriv_mul_of_withDensity_absolutelyContinuous hφ.aemeasurable hφq]
  calc (∫⁻ x, p.rnDeriv q x * φ x ∂q) ^ 2
      ≤ (∫⁻ _, 1 ∂q) * ∫⁻ x, (p.rnDeriv q x * φ x) ^ 2 ∂q :=
        sq_lintegral_le aemeasurable_const (by fun_prop) (ae_of_all _ fun x ↦ (one_mul _).ge)
    _ ≤ q Set.univ * ∫⁻ x, ‖f x * isWeight p q x‖ₑ ^ 2 ∂q := by
        rw [lintegral_one]
        gcongr 1
        refine lintegral_mono_ae ?_
        filter_upwards [rnDeriv_lt_top p q] with x hx
        rw [eNorm_mul, isWeight_def, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hx.ne, mul_comm]
        gcongr
        exact hφf x

/-- **Kahn–Marshall lower bound.** For a σ-finite target `p` and a proposal `q` that is a
probability measure (or the zero measure) satisfying the support condition
`p.withDensity (‖f ·‖ₑ) ≪ q`, the second moment of `f w` under `q` is at least `(∫⁻ ‖f‖ₑ dp)²`,
where `w` is the importance weight `dp/dq`. For a sub-probability proposal, use
`TauCeti.sq_lintegral_le_measure_univ_mul_lintegral_mul_isWeight_sq`. -/
theorem sq_lintegral_le_lintegral_mul_isWeight_sq [SigmaFinite p] [IsZeroOrProbabilityMeasure q]
    (hfq : p.withDensity (‖f ·‖ₑ) ≪ q) :
    (∫⁻ x, ‖f x‖ₑ ∂p) ^ 2 ≤ ∫⁻ x, ‖f x * isWeight p q x‖ₑ ^ 2 ∂q :=
  (sq_lintegral_le_measure_univ_mul_lintegral_mul_isWeight_sq hfq).trans
    (mul_le_of_le_one_left' prob_le_one)

/-! ### The optimal proposal -/

/-- The optimal importance sampling proposal for estimating `∫ f dp`: the measure proportional to
`|f| p`, normalized to a probability measure (`MeasureTheory.Measure.weighted` with weight
`‖f ·‖₊`). It is `(∫⁻ ‖f‖ₑ dp)⁻¹ • p.withDensity (‖f ·‖ₑ)`
(`TauCeti.optimalProposal_eq_smul_withDensity`), a probability measure when
`0 < ∫⁻ ‖f‖ₑ dp < ∞` (`TauCeti.isProbabilityMeasure_optimalProposal`), and the zero measure when
that integral is `0` or `∞` (`TauCeti.optimalProposal_eq_zero_iff`). -/
noncomputable def optimalProposal (p : Measure α) (f : α → ℝ) : Measure α :=
  p.weighted fun x ↦ ‖f x‖₊

theorem optimalProposal_def (p : Measure α) (f : α → ℝ) :
    optimalProposal p f = p.weighted fun x ↦ ‖f x‖₊ := (rfl)

theorem optimalProposal_eq_smul_withDensity (p : Measure α) (f : α → ℝ) :
    optimalProposal p f = (∫⁻ x, ‖f x‖ₑ ∂p)⁻¹ • p.withDensity (‖f ·‖ₑ) := by
  simp_rw [optimalProposal_def, weighted_def, eNorm_eq_nnNorm]

/-- The mass the optimal proposal assigns to a measurable set `s` is
`(∫⁻ ‖f‖ₑ dp)⁻¹ * ∫⁻_s ‖f‖ₑ dp`. -/
theorem optimalProposal_apply (p : Measure α) (f : α → ℝ) {s : Set α} (hs : MeasurableSet s) :
    optimalProposal p f s = (∫⁻ x, ‖f x‖ₑ ∂p)⁻¹ * ∫⁻ x in s, ‖f x‖ₑ ∂p := by
  simp_rw [optimalProposal_def, weighted_apply _ _ hs, eNorm_eq_nnNorm]

/-- The optimal proposal is a probability measure or the zero measure. -/
instance isZeroOrProbabilityMeasure_optimalProposal (p : Measure α) (f : α → ℝ) :
    IsZeroOrProbabilityMeasure (optimalProposal p f) :=
  isZeroOrProbabilityMeasure_weighted

/-- The optimal proposal is a probability measure when `0 < ∫⁻ ‖f‖ₑ dp < ∞`. -/
theorem isProbabilityMeasure_optimalProposal (h0 : ∫⁻ x, ‖f x‖ₑ ∂p ≠ 0)
    (htop : ∫⁻ x, ‖f x‖ₑ ∂p ≠ ∞) : IsProbabilityMeasure (optimalProposal p f) :=
  isProbabilityMeasure_weighted_iff.2 ⟨pos_iff_ne_zero.2 h0, htop⟩

/-- The optimal proposal is the zero measure exactly when `∫⁻ ‖f‖ₑ dp` is `0` or `∞`. -/
theorem optimalProposal_eq_zero_iff :
    optimalProposal p f = 0 ↔ ∫⁻ x, ‖f x‖ₑ ∂p = 0 ∨ ∫⁻ x, ‖f x‖ₑ ∂p = ∞ := by
  simp_rw [optimalProposal_def, weighted_eq_zero_iff, eNorm_eq_nnNorm]

/-- When `∫⁻ ‖f‖ₑ dp < ∞`, the optimal proposal satisfies the support condition of importance
sampling: every set it does not charge is `|f| p`-null. -/
theorem withDensity_absolutelyContinuous_optimalProposal (htop : ∫⁻ x, ‖f x‖ₑ ∂p ≠ ∞) :
    p.withDensity (‖f ·‖ₑ) ≪ optimalProposal p f :=
  withDensity_absolutelyContinuous_weighted htop

/-- **The importance weight of the optimal proposal.** For almost everywhere measurable `f`, the
importance weight of `p` against the optimal proposal is `(∫⁻ ‖f‖ₑ dp).toReal / |f|`, almost
everywhere for the optimal proposal. -/
theorem isWeight_optimalProposal (hf : AEMeasurable f p) :
    isWeight p (optimalProposal p f) =ᵐ[optimalProposal p f]
      fun x ↦ (∫⁻ y, ‖f y‖ₑ ∂p).toReal / |f x| := by
  filter_upwards [rnDeriv_weighted_right p hf.nnNorm] with x hx
  simp [isWeight_def, optimalProposal_def, hx, eNorm_eq_nnNorm]

/-- **The optimal proposal attains the Kahn–Marshall bound.** For almost everywhere measurable `f`
with `∫⁻ ‖f‖ₑ dp < ∞`, the second moment of `f w` under the optimal proposal, where `w` is its
importance weight, is `(∫⁻ ‖f‖ₑ dp)²`. When moreover `f ≥ 0` and `0 < ∫ f dp`, this is
`(∫ f dp)²`, the square of the mean of `f w` under the optimal proposal, so `f w` has variance `0`
there. -/
theorem lintegral_mul_isWeight_optimalProposal_sq (hf : AEMeasurable f p)
    (htop : ∫⁻ x, ‖f x‖ₑ ∂p ≠ ∞) :
    ∫⁻ x, ‖f x * isWeight p (optimalProposal p f) x‖ₑ ^ 2 ∂optimalProposal p f =
      (∫⁻ x, ‖f x‖ₑ ∂p) ^ 2 := by
  set c := ∫⁻ x, ‖f x‖ₑ ∂p
  rcases eq_or_ne c 0 with h0 | h0
  · rw [optimalProposal_eq_zero_iff.2 (.inl h0), lintegral_zero_measure, h0, zero_pow two_ne_zero]
  have := isProbabilityMeasure_optimalProposal h0 htop
  -- The weighted integrand `f w` has absolute value `c` almost everywhere.
  have hconst : (fun x ↦ ‖f x * isWeight p (optimalProposal p f) x‖ₑ ^ 2)
      =ᵐ[optimalProposal p f] fun _ ↦ c ^ 2 := by
    filter_upwards [isWeight_optimalProposal hf, ae_weighted_ne_zero hf.nnNorm] with x hx hfx
    have hfx' : |f x| ≠ 0 := abs_ne_zero.2 (nnNorm_ne_zero_iff.1 hfx)
    rw [hx, Real.eNorm_eq_ofReal_abs]
    simp only [abs_mul, abs_div, abs_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      mul_div_cancel₀ _ hfx']
    rw [ENNReal.ofReal_toReal htop]
  rw [lintegral_congr_ae hconst, lintegral_const, measure_univ, mul_one]

end TauCeti
