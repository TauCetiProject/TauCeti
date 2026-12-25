/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Integrals of the logarithm truncated from below

For a real function `y`, the logarithm truncated at `-1`, `max (log y) (-1)`, is integrable
under a finite measure as soon as `y` is, since `|max (log y) (-1)| ≤ |y| + 1`. This avoids the
integrability of `log y` itself, which fails when `y` comes close to `0` too often.

The truncation keeps the strict form of the inequality `∫ log y dμ ≤ log ∫ y dμ`: for `y > 0` one
has `max (log y) (-1) ≤ y - 1`, with equality only at `y = 1`. Hence if `∫ y dμ ≤ μ(X)` and `y` is
not almost everywhere `1`, then `∫ max (log y) (-1) dμ < 0`. For a likelihood ratio `y = q / p`
under the law with density `p`, this is the strict information inequality in a form that needs
no integrability of `log q` or `log p`; it is the identifiability step of Wald's consistency
proof for maximum likelihood.

## Main results

* `MeasureTheory.Integrable.max_log_neg_one`: `max (log y) (-1)` is integrable under a finite
  measure when `y` is.
* `MeasureTheory.Integrable.integral_max_log_neg_one_lt_zero`: the strict inequality
  `∫ max (log y) (-1) dμ < 0` for positive integrable `y ≠ 1` with `∫ y dμ ≤ μ(X)`.
* `MeasureTheory.integrable_max_log_sub_withDensity` gives integrability of the truncated
  log-likelihood ratio for positive densities of finite mass, even when the laws agree.
* `MeasureTheory.integral_max_log_sub_lt_zero_withDensity` gives strict negativity for distinct
  laws when the reference law is a probability and the other law has mass at most one.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §5.2,
  proof of Theorem 5.14, p. 48.
-/

public section

open Real

namespace MeasureTheory.Integrable

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {y : X → ℝ}

/-- Under a finite measure, the logarithm of an integrable real function, truncated from below
at `-1`, is integrable. No sign condition on `y` is needed (`Real.log` is even and `log 0 = 0`). -/
theorem max_log_neg_one [IsFiniteMeasure μ] (hy : Integrable y μ) :
    Integrable (fun x ↦ max (log (y x)) (-1)) μ := by
  refine (hy.abs.add (integrable_const 1)).mono'
    (hy.1.aemeasurable.log.max aemeasurable_const).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
  have hlog : log (y x) ≤ |y x| := by
    rw [← log_abs]
    exact log_le_self (abs_nonneg _)
  exact ⟨by linarith [abs_nonneg (y x), le_max_right (log (y x)) (-1)],
    max_le (by linarith) (by linarith [abs_nonneg (y x)])⟩

/-- **The strict information inequality, truncated.** Let `y` be integrable and almost
everywhere positive, with `∫ y dμ ≤ μ(X)` (as a real number). Unless `y = 1` almost everywhere,
the logarithm of `y` truncated from below at `-1` has negative integral. For an infinite measure
the hypotheses are inconsistent, since `μ.real univ = 0` while `∫ y dμ > 0`. -/
theorem integral_max_log_neg_one_lt_zero (hy : Integrable y μ) (hpos : ∀ᵐ x ∂μ, 0 < y x)
    (hle : ∫ x, y x ∂μ ≤ μ.real Set.univ) (hne : ¬y =ᵐ[μ] 1) :
    ∫ x, max (log (y x)) (-1) ∂μ < 0 := by
  -- For an infinite measure, `∫ y dμ ≤ 0` forces `y = 0` almost everywhere, so `μ = 0`.
  have : IsFiniteMeasure μ := by
    by_contra hfin
    rw [measureReal_def, not_isFiniteMeasure_iff.1 hfin, ENNReal.toReal_top] at hle
    have h0 : y =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun _ hx ↦ hx.le) hy).1
      (le_antisymm hle (integral_nonneg_of_ae (hpos.mono fun _ hx ↦ hx.le)))
    have hμ : μ = 0 := ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 (by
      filter_upwards [h0, hpos] with x hx hxpos
      exact (hx ▸ hxpos).false))
    exact hfin (hμ ▸ inferInstance)
  by_contra hcon
  push Not at hcon
  -- The gap `y - 1 - max (log y) (-1)` is nonnegative and has nonpositive integral.
  have hgap : 0 ≤ᵐ[μ] fun x ↦ y x - 1 - max (log (y x)) (-1) := by
    filter_upwards [hpos] with x hx
    have := log_le_sub_one_of_pos hx
    simp only [Pi.zero_apply, sub_nonneg]
    exact max_le this (by linarith)
  have hint : Integrable (fun x ↦ y x - 1 - max (log (y x)) (-1)) μ :=
    (hy.sub (integrable_const 1)).sub hy.max_log_neg_one
  have hzero : ∫ x, (y x - 1 - max (log (y x)) (-1)) ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hgap)
    rw [integral_sub (by exact hy.sub (integrable_const 1)) hy.max_log_neg_one,
      integral_sub hy (integrable_const 1), integral_const, smul_eq_mul, mul_one]
    linarith
  refine hne ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hgap hint).1 hzero, hpos] with x hx hxpos
  by_contra hx1
  have hlt := log_lt_sub_one_of_pos hxpos hx1
  have : max (log (y x)) (-1) < y x - 1 := max_lt hlt (by linarith)
  simp only [Pi.zero_apply] at hx
  linarith

end MeasureTheory.Integrable

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {q p : X → ℝ}

/-- The truncated log-likelihood ratio of two positive measurable densities of finite mass
is integrable under the reference law, including when the two laws coincide. -/
theorem integrable_max_log_sub_withDensity (hq : Measurable q)
    (hp : Measurable p) (hqpos : ∀ x, 0 < q x) (hppos : ∀ x, 0 < p x)
    [IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p x))]
    (hnorm : ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) Set.univ < ⊤) :
    Integrable (fun x ↦ max (log (q x) - log (p x)) (-1))
      (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  let : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (q x)) := ⟨hnorm⟩
  have hint : Integrable q ν := TauCeti.MeasureTheory.integrable_of_eq_withDensity
    rfl hq.aemeasurable (ae_of_all _ fun x ↦ (hqpos x).le)
  have hy : Integrable (fun x ↦ q x / p x) (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
    rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hp.aemeasurable
      (ae_of_all _ fun x ↦ (hppos x).le)]
    simpa only [smul_eq_mul, mul_div_cancel₀ _ (hppos _).ne'] using hint
  simpa only [log_div (hqpos _).ne' (hppos _).ne'] using hy.max_log_neg_one

/-- **The strict information inequality for densities, truncated.** For positive measurable
densities `q` and `p` with `q` of mass at most one and `p ν` a probability, the truncated
log-likelihood ratio has negative integral under `p ν` if the laws differ. -/
theorem integral_max_log_sub_lt_zero_withDensity (hq : Measurable q)
    (hp : Measurable p) (hqpos : ∀ x, 0 < q x) (hppos : ∀ x, 0 < p x)
    [IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p x))]
    (hnorm : ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) Set.univ ≤ 1)
    (hne : ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) ≠
      ν.withDensity fun x ↦ ENNReal.ofReal (p x)) :
    ∫ x, max (log (q x) - log (p x)) (-1) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p x)) < 0 := by
  set P := ν.withDensity fun x ↦ ENNReal.ofReal (p x) with hP
  have hm' : Measurable fun x ↦ ENNReal.ofReal (p x) := hp.ennreal_ofReal
  have hlt : ∀ᵐ x ∂ν, ENNReal.ofReal (p x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  -- The likelihood ratio `y = q / p` has `p y = q`.
  have hy (x : X) : (ENNReal.ofReal (p x)).toReal • (q x / p x) = q x := by
    rw [ENNReal.toReal_ofReal (hppos x).le, smul_eq_mul, mul_div_cancel₀ _ (hppos x).ne']
  have hmass : ∫⁻ x, ENNReal.ofReal (q x) ∂ν ≤ 1 := by
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hnorm
  have hint : Integrable q ν := ⟨hq.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (hqpos x).le)).2
      (hmass.trans_lt ENNReal.one_lt_top)⟩
  have hyint : Integrable (fun x ↦ q x / p x) P := by
    rw [hP, integrable_withDensity_iff_integrable_smul' hm' hlt]
    simpa only [hy] using hint
  have hlog (x : X) : log (q x / p x) = log (q x) - log (p x) :=
    log_div (hqpos x).ne' (hppos x).ne'
  simp only [← hlog]
  refine hyint.integral_max_log_neg_one_lt_zero
    (ae_of_all _ fun x ↦ div_pos (hqpos x) (hppos x)) ?_ fun h ↦ hne ?_
  · rw [hP, integral_withDensity_eq_integral_toReal_smul hm' hlt]
    simp only [hy, probReal_univ]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (hqpos x).le)
      hq.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass)
  · refine withDensity_congr_ae ?_
    rw [hP, Filter.EventuallyEq, ae_withDensity_iff hm'] at h
    filter_upwards [h] with x hx
    have h1 := hx (ENNReal.ofReal_pos.2 (hppos x)).ne'
    rw [Pi.one_apply, div_eq_one_iff_eq (hppos x).ne'] at h1
    rw [h1]

end MeasureTheory
