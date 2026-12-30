/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Integrals of truncated logarithms

If `f` is positive almost everywhere and `log f` is integrable, then truncating `f` below at
`ρ > 0` changes the integral of its logarithm by an amount tending to `0` as `ρ ↓ 0`:
`∫ log (max (f y) ρ) dμ(y) → ∫ log (f y) dμ(y)`. For the logarithmic kernel `f y = |x - y|` of
a measure on `ℝ` this is the truncation of the kernel at a non-atomic point `x`.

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

* `MeasureTheory.Measure.tendsto_integral_log_max`: the integral of the truncated logarithm
  converges to the integral of the logarithm.
* `MeasureTheory.Integrable.max_log_const`: `max (log y) c` is integrable under a finite
  measure when `y` is.
* `MeasureTheory.Integrable.integral_max_log_neg_one_lt_zero`: the strict inequality
  `∫ max (log y) (-1) dμ < 0` for positive integrable `y ≠ 1` with `∫ y dμ ≤ μ(X)`.
* `MeasureTheory.integrable_max_log_sub_withDensity` gives integrability of the truncated
  log-likelihood ratio for finite laws with positive numerator density, even when the laws agree.
* `MeasureTheory.integral_max_log_sub_neg_one_lt_zero_withDensity` gives strict negativity for
  distinct finite measures when the other measure has at most the reference mass.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §5.2,
  proof of Theorem 5.14, p. 48.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory.Measure

/-- **Truncated logarithms.** If `f` is positive almost everywhere and `log f` is integrable,
truncating `f` below at `ρ` changes the integral of its logarithm by an amount tending to `0`:
`∫ log (max (f y) ρ) dμ(y) → ∫ log (f y) dμ(y)` as `ρ ↓ 0`. For `0 < ρ ≤ 1` the truncated
logarithm is dominated by `|log f|`. For the logarithmic kernel `f y = |x - y|` this is the
truncation of the kernel at a non-atomic point `x`. -/
theorem tendsto_integral_log_max {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf : ∀ᵐ y ∂μ, 0 < f y) (hint : Integrable (fun y ↦ Real.log (f y)) μ) :
    Tendsto (fun ρ : ℝ ↦ ∫ y, Real.log (max (f y) ρ) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y, Real.log (f y) ∂μ)) := by
  -- Almost everywhere `f = exp (log f)`, so `f` is a.e. measurable.
  have hfm : AEMeasurable f μ := (Real.measurable_exp.comp_aemeasurable hint.aemeasurable).congr
    (hf.mono fun y hy ↦ Real.exp_log hy)
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ |Real.log (f y)|)
    (.of_forall fun ρ ↦ (Real.measurable_log.comp_aemeasurable
      (hfm.max aemeasurable_const)).aestronglyMeasurable) ?_ hint.abs ?_
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ hρ
    filter_upwards [hf] with y hpos
    rw [Real.norm_eq_abs]
    rcases le_total ρ (f y) with h | h
    · exact (congrArg (fun r ↦ |Real.log r|) (max_eq_left h)).le
    · have h1 : Real.log (f y) ≤ Real.log ρ := Real.log_le_log hpos h
      have h2 : Real.log ρ ≤ 0 := Real.log_nonpos hρ.1.le hρ.2
      rw [max_eq_right h, abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
      linarith
  · filter_upwards [hf] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hy] with ρ hρ
    rw [max_eq_left hρ.2.le]

end MeasureTheory.Measure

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

/-- For finite laws with a.e. positive numerator density, the truncated log-likelihood ratio
is integrable under the reference law at any truncation level. The reference law ignores
points where `p` is nonpositive. -/
theorem integrable_max_log_sub_withDensity (hq : AEMeasurable q ν)
    (hp : AEMeasurable p ν) (hqpos : ∀ᵐ x ∂ν, 0 < q x)
    [IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p x))]
    (hnorm : ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) Set.univ < ⊤) (c : ℝ) :
    Integrable (fun x ↦ max (log (q x) - log (p x)) c)
      (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  let : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (q x)) := ⟨hnorm⟩
  have hqi : Integrable q ν := TauCeti.MeasureTheory.integrable_of_eq_withDensity rfl hq
    (hqpos.mono fun _ hx ↦ hx.le)
  have hy := hqi.div_withDensity_ofReal hp
  refine (hy.max_log_const c).congr ?_
  filter_upwards [(withDensity_absolutelyContinuous ν _).ae_le hqpos,
    TauCeti.ae_pos_withDensity_ofReal hp] with x hx hp'
  rw [log_div hx.ne' hp'.ne']

/-- **The strict information inequality for densities, truncated.** Suppose `q` is a.e. positive
and the law with density `q` has at most the mass of the finite reference law with density
`ENNReal.ofReal ∘ p`. If the laws differ, the log-likelihood ratio truncated at `-1` has
negative integral under the reference law. -/
theorem integral_max_log_sub_neg_one_lt_zero_withDensity (hq : AEMeasurable q ν)
    (hp : AEMeasurable p ν) (hqpos : ∀ᵐ x ∂ν, 0 < q x)
    [IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (p x))]
    (hnorm : ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) Set.univ ≤
      ν.withDensity (fun x ↦ ENNReal.ofReal (p x)) Set.univ)
    (hne : ν.withDensity (fun x ↦ ENNReal.ofReal (q x)) ≠
      ν.withDensity fun x ↦ ENNReal.ofReal (p x)) :
    ∫ x, max (log (q x) - log (p x)) (-1) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p x)) < 0 := by
  let : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (q x)) :=
    ⟨hnorm.trans_lt (measure_lt_top _ _)⟩
  have hqi : Integrable q ν := TauCeti.MeasureTheory.integrable_of_eq_withDensity rfl hq
    (hqpos.mono fun _ hx ↦ hx.le)
  have hyint := hqi.div_withDensity_ofReal hp
  have hpos : ∀ᵐ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (p x)), 0 < q x ∧ 0 < p x :=
    Filter.Eventually.and ((withDensity_absolutelyContinuous ν _).ae_le hqpos)
      (TauCeti.ae_pos_withDensity_ofReal hp)
  refine lt_of_eq_of_lt (integral_congr_ae ?_) (hyint.integral_max_log_neg_one_lt_zero
    (hpos.mono fun _ hx ↦ div_pos hx.1 hx.2) ?_ fun h ↦ hne ?_)
  · filter_upwards [hpos] with x hx
    rw [log_div hx.1.ne' hx.2.ne']
  · rw [hyint.integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal]
    have hmass := ENNReal.toReal_mono (measure_ne_top _ _) hnorm
    rw [← measureReal_def, TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_restrict_of_ae (hqpos.mono fun _ hx ↦ hx.le)) MeasurableSet.univ.nullMeasurableSet
      hq.restrict, Measure.restrict_univ] at hmass
    refine le_trans (integral_mono_ae
      ((integrable_withDensity_iff_integrable_smul₀' hp.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).1 hyint) hqi ?_) hmass
    filter_upwards [hqpos] with x hx
    by_cases hp' : 0 < p x
    · rw [ENNReal.toReal_ofReal hp'.le, smul_eq_mul, mul_div_cancel₀ _ hp'.ne']
    · simp [ENNReal.ofReal_of_nonpos (not_lt.mp hp'), hx.le]
  · -- Equality on the support gives domination, and the mass bound forces equality.
    suffices hle : (ν.withDensity fun x ↦ ENNReal.ofReal (p x)) ≤
        ν.withDensity fun x ↦ ENNReal.ofReal (q x) from
      (Measure.eq_of_le_of_measure_univ_eq hle (le_antisymm (hle _) hnorm)).symm
    refine withDensity_mono ?_
    rw [Filter.EventuallyEq, ae_withDensity_iff' hp.ennreal_ofReal] at h
    filter_upwards [h] with x hx
    by_cases hp' : 0 < p x
    · have h1 := hx (ENNReal.ofReal_pos.2 hp').ne'
      rw [Pi.one_apply, div_eq_one_iff_eq hp'.ne'] at h1
      rw [h1]
    · simp [ENNReal.ofReal_of_nonpos (not_lt.mp hp')]

end MeasureTheory
