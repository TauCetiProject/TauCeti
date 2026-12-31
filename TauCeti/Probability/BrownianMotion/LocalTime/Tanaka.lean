/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.BrownianMotion.LocalTime.Basic
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.BrownianMotion.LocalTime.Existence
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Process.Indistinguishable

/-!
# Tanaka's formula

For every local time `L` of a real Brownian motion `B` relative to a filtration and every level `a`,
almost surely for all times `t`,

* `(B t - a)⁻ = (B 0 - a)⁻ - ∫₀ᵗ 1_{B ≤ a} dB + L t a / 2`
  (`TauCeti.Probability.IsBrownianLocalTime.ae_negPart_sub_eq`),
* `|B t - a| = |B 0 - a| + ∫₀ᵗ sign (B - a) dB + L t a`, with `sign 0 = 0`
  (`TauCeti.Probability.IsBrownianLocalTime.ae_abs_sub_eq`).

Both follow from the formula for the positive part,
`TauCeti.Probability.IsBrownianLocalTime.ae_posPart_sub_eq`, by the linearity of the stochastic
integral. The value of the sign at zero is immaterial, because `B` spends no time at a fixed level
(`TauCeti.Probability.IsBrownianLocalTime.ae_timeMeasure_setOf_eq_zero`). The existence of the local
time and Tanaka's formula are combined in
`TauCeti.Probability.IsFilteredPreBrownianReal.exists_brownian_localTime`.

The stochastic integrals are those of any predictable process agreeing with the stated integrand
almost everywhere on every finite horizon, since `B` itself need not be predictable.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter VI, Theorem 1.2.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §3.6.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {L : ℝ≥0 → ℝ → Ω → ℝ} {H I : ℝ≥0 → Ω → ℝ} {a : ℝ}

namespace IsBrownianLocalTime

/-- **Tanaka's formula for the negative part.** For every local time `L` of a Brownian motion `B`
and every level `a`, `(B t - a)⁻ = (B 0 - a)⁻ - ∫₀ᵗ 1_{B ≤ a} dB + L t a / 2`. -/
theorem ae_negPart_sub_eq (hL : IsBrownianLocalTime P B L) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) (hI : IsItoIntegral ℱ P B H I)
    (hH : ∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P]
      Function.uncurry fun s ω ↦ (Iic a).indicator 1 (B s ω)) :
    ∀ᵐ ω ∂P, ∀ t, (B t ω - a)⁻ = (B 0 ω - a)⁻ - I t ω + L t a ω / 2 := by
  have h0 := hB.eval_zero_ae_eq_zero
  have hone := IsItoIntegral.one (ℱ := ℱ) hc h0
  have hsub := hL.ae_posPart_sub_eq hB hc (a := a) (hone.sub hI) fun T ↦ by
    filter_upwards [hH T] with z hz
    simp only [Function.uncurry] at hz ⊢
    by_cases h : a < B z.1 z.2 <;> simp [hz, h, not_le.2, not_lt.1]
  filter_upwards [hsub, h0] with ω hω h0ω t
  have h1 := hω t
  have h2 := posPart_sub_negPart (B t ω - a)
  have h3 := posPart_sub_negPart (B 0 ω - a)
  simp only [Pi.sub_apply] at h1
  linarith

/-- A Brownian motion with a local time differs from a fixed level at almost every pair of a time
and an outcome. -/
private theorem ae_prod_ne (hL : IsBrownianLocalTime P B L) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure T).prod P, B z.1 z.2 ≠ a := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W, hp, -, -, hWeq⟩ := hB.exists_isStronglyPredictable_isBrownianReal_indist hc
  have hm : MeasurableSet {z : ℝ≥0 × Ω | W z.1 z.2 ≠ a} :=
    (hp.mono ℱ.predictable_le_prod).measurable (measurableSet_singleton a).compl
  have hWa : ∀ᵐ z ∂(timeMeasure T).prod P, W z.1 z.2 ≠ a := by
    rw [Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm hm]
    filter_upwards [hL.ae_timeMeasure_setOf_eq_zero, hWeq] with ω hω hωW
    simpa only [hωW, ae_iff, not_not] using hω T a
  filter_upwards [hWa, ProbabilityTheory.Indistinguishable.uncurry_ae_eq_prod hWeq (timeMeasure T)]
    with z hz hzW
  exact fun h ↦ hz (hzW.trans h)

/-- **Tanaka's formula.** For every local time `L` of a Brownian motion `B` and every level `a`,
`|B t - a| = |B 0 - a| + ∫₀ᵗ sign (B - a) dB + L t a`, where `sign 0 = 0`. -/
theorem ae_abs_sub_eq (hL : IsBrownianLocalTime P B L) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) (hI : IsItoIntegral ℱ P B H I)
    (hH : ∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P]
      Function.uncurry fun s ω ↦ Real.sign (B s ω - a)) :
    ∀ᵐ ω ∂P, ∀ t, |B t ω - a| = |B 0 ω - a| + I t ω + L t a ω := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have h0 := hB.eval_zero_ae_eq_zero
  have hpos := hL.ae_posPart_sub_eq hB hc (a := a)
    ((hI.add (IsItoIntegral.one (ℱ := ℱ) hc h0)).smul 2⁻¹) fun T ↦ by
      filter_upwards [hH T, hL.ae_prod_ne hB hc a T] with z hz hza
      simp only [Function.uncurry] at hz ⊢
      rcases lt_or_gt_of_ne hza with h | h
      · simp [hz, Real.sign_of_neg (sub_neg.2 h), h.le]
      · simp [hz, Real.sign_of_pos (sub_pos.2 h), h]
        norm_num
  filter_upwards [hpos, h0] with ω hω h0ω t
  have h1 := hω t
  have h2 := posPart_sub_negPart (B t ω - a)
  have h3 := posPart_sub_negPart (B 0 ω - a)
  have h4 := posPart_add_negPart (B t ω - a)
  have h5 := posPart_add_negPart (B 0 ω - a)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1
  linarith

end IsBrownianLocalTime

/-- **Existence of Brownian local time, with Tanaka's formula.** A Brownian motion `B` relative to a
filtration, with almost surely continuous paths, has a jointly continuous local time `L`, and for
every level `a` there is a stochastic integral of `sign (B - a)` such that
`|B t - a| = |B 0 - a| + ∫₀ᵗ sign (B - a) dB + L t a`. -/
theorem IsFilteredPreBrownianReal.exists_brownian_localTime
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    ∃ L, IsBrownianLocalTime P B L ∧ ∀ a, ∃ H I, IsItoIntegral ℱ P B H I ∧
      (∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P]
        Function.uncurry fun s ω ↦ Real.sign (B s ω - a)) ∧
      ∀ᵐ ω ∂P, ∀ t, |B t ω - a| = |B 0 ω - a| + I t ω + L t a ω := by
  obtain ⟨L, hL⟩ := hB.exists_isBrownianLocalTime hc
  refine ⟨L, hL, fun a ↦ ?_⟩
  obtain ⟨H, I, hI, hH⟩ := hB.exists_isItoIntegral_comp hc (g := fun x ↦ Real.sign (x - a))
    (measurable_real_sign.comp (measurable_id.sub_const a)) (C := 1) fun x ↦ by
      rcases Real.sign_apply_eq (x - a) with h | h | h <;> simp [h]
  exact ⟨H, I, hI, hH, hL.ae_abs_sub_eq hB hc hI hH⟩

end TauCeti.Probability
