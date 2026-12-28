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

* `MeasureTheory.Integrable.max_log_const`: `max (log y) c` is integrable under a finite
  measure when `y` is.
* `MeasureTheory.Integrable.integral_max_log_neg_one_lt_zero`: the strict inequality
  `∫ max (log y) (-1) dμ < 0` for positive integrable `y ≠ 1` with `∫ y dμ ≤ μ(X)`.
* `MeasureTheory.integrable_max_log_sub_withDensity` gives integrability of the truncated
  log-likelihood ratio for positive densities of finite mass, even when the laws agree.
* `MeasureTheory.integral_max_log_sub_lt_zero_withDensity` gives strict negativity for distinct
  finite measures when the other measure has at most the mass of the reference measure.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §5.2,
  proof of Theorem 5.14, p. 48.
-/

public section

open Real

namespace MeasureTheory.Integrable

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {y : X → ℝ}

/-- Under a finite measure, the logarithm of an integrable real function, truncated from below
at any constant, is integrable. No sign condition on `y` is needed. -/
theorem max_log_const [IsFiniteMeasure μ] (hy : Integrable y μ) (c : ℝ) :
    Integrable (fun x ↦ max (log (y x)) c) μ := by
  refine integrable_of_le_of_le
    (hy.aemeasurable.log.max aemeasurable_const).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ le_max_right _ _) (ae_of_all _ fun x ↦ max_le_max ?_ le_rfl)
    (integrable_const c) (hy.abs.sup (integrable_const c))
  rw [← log_abs]
  exact log_le_self (abs_nonneg _)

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
  have hbound : (fun x ↦ max (log (y x)) (-1)) ≤ᵐ[μ] fun x ↦ y x - 1 := by
    filter_upwards [hpos] with x hx
    exact max_le (log_le_sub_one_of_pos hx) (by linarith)
  have heq : ∫ x, max (log (y x)) (-1) ∂μ = ∫ x, y x - 1 ∂μ := by
    refine le_antisymm (integral_mono_ae (hy.max_log_const (-1))
      (hy.sub (integrable_const 1)) hbound) ?_
    rw [integral_sub hy (integrable_const 1), integral_const, smul_eq_mul, mul_one]
    exact (sub_nonpos.2 hle).trans hcon
  refine hne ?_
  filter_upwards [(integral_eq_iff_of_ae_le (hy.max_log_const (-1))
    (hy.sub (integrable_const 1)) hbound).1 heq, hpos] with x hx hxpos
  by_contra hx1
  exact (max_lt (log_lt_sub_one_of_pos hxpos hx1) (by linarith : -1 < y x - 1)).ne hx

end MeasureTheory.Integrable

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {q p : X → ℝ}

private theorem integrable_div_withDensity_ofReal (hq : AEMeasurable q ν)
    (hp : AEMeasurable p ν) (hqpos : ∀ᵐ x ∂ν, 0 < q x) (hppos : ∀ᵐ x ∂ν, 0 < p x)
    (hnorm : ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) Set.univ < ⊤) :
    Integrable (fun x ↦ q x / p x) (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  let : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (q x)) := ⟨hnorm⟩
  have hint : Integrable q ν := TauCeti.MeasureTheory.integrable_of_eq_withDensity
    rfl hq (hqpos.mono fun _ hx ↦ hx.le)
  rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hp (hppos.mono fun _ hx ↦ hx.le)]
  refine hint.congr ?_
  filter_upwards [hppos] with x hx
  exact (mul_div_cancel₀ _ hx.ne').symm

/-- The truncated log-likelihood ratio of two a.e. positive, a.e. measurable
densities of finite mass is integrable under the reference law at any truncation level. -/
theorem integrable_max_log_sub_withDensity (hq : AEMeasurable q ν)
    (hp : AEMeasurable p ν) (hqpos : ∀ᵐ x ∂ν, 0 < q x) (hppos : ∀ᵐ x ∂ν, 0 < p x)
    [IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p x))]
    (hnorm : ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) Set.univ < ⊤) (c : ℝ) :
    Integrable (fun x ↦ max (log (q x) - log (p x)) c)
      (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  have hy := integrable_div_withDensity_ofReal hq hp hqpos hppos hnorm
  refine (hy.max_log_const c).congr ((withDensity_absolutelyContinuous ν _).ae_le ?_)
  filter_upwards [hqpos, hppos] with x hq' hp'
  rw [log_div hq'.ne' hp'.ne']

/-- **The strict information inequality for densities, truncated.** For a.e. positive, a.e.
measurable densities `q` and `p` with `q ν` of mass at most that of the finite measure `p ν`, the
truncated
log-likelihood ratio has negative integral under `p ν` if the laws differ. -/
theorem integral_max_log_sub_lt_zero_withDensity (hq : AEMeasurable q ν)
    (hp : AEMeasurable p ν) (hqpos : ∀ᵐ x ∂ν, 0 < q x) (hppos : ∀ᵐ x ∂ν, 0 < p x)
    [IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p x))]
    (hnorm : ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) Set.univ ≤
      ν.withDensity (fun x ↦ ENNReal.ofReal (p x)) Set.univ)
    (hne : ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) ≠
      ν.withDensity fun x ↦ ENNReal.ofReal (p x)) :
    ∫ x, max (log (q x) - log (p x)) (-1) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p x)) < 0 := by
  have hyint := integrable_div_withDensity_ofReal hq hp hqpos hppos
    (hnorm.trans_lt (measure_lt_top _ _))
  have hpos : ∀ᵐ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p x)), 0 < q x ∧ 0 < p x :=
    (withDensity_absolutelyContinuous ν _).ae_le (hqpos.and hppos)
  refine lt_of_eq_of_lt (integral_congr_ae ?_) (hyint.integral_max_log_neg_one_lt_zero
    (hpos.mono fun _ hx ↦ div_pos hx.1 hx.2) ?_ fun h ↦ hne ?_)
  · filter_upwards [hpos] with x hx
    rw [log_div hx.1.ne' hx.2.ne']
  · rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hp (hppos.mono fun _ hx ↦ hx.le)]
    have hmass := ENNReal.toReal_mono (measure_ne_top _ _) hnorm
    rw [← measureReal_def, TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_restrict_of_ae (hqpos.mono fun _ hx ↦ hx.le)) MeasurableSet.univ.nullMeasurableSet
      hq.restrict, Measure.restrict_univ] at hmass
    refine le_trans (integral_congr_ae ?_).le hmass
    filter_upwards [hppos] with x hx
    exact mul_div_cancel₀ _ hx.ne'
  · refine withDensity_congr_ae ?_
    rw [Filter.EventuallyEq, ae_withDensity_iff' hp.ennreal_ofReal] at h
    filter_upwards [h, hppos] with x hx hp'
    have h1 := hx (ENNReal.ofReal_pos.2 hp').ne'
    rw [Pi.one_apply, div_eq_one_iff_eq hp'.ne'] at h1
    rw [h1]

end MeasureTheory
