/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
public import TauCeti.Probability.LocalLimit.Stable.CharFun
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Int
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.LocalLimit.CharFun

/-!
# Examples for characteristic functions in a stable domain

* The exponent `α / 2` for positive norming constants, the form used in local limit theorems.
* For standard Cauchy summands with the norming constants `n`, the bound with exponent `1 / 2`
  holds with `c = 1` for every `n ≥ 1` and every `|t| ≥ 1`.
* For positive norming constants, the characteristic functions of the normalized sums, cut off to
  `|t| ≤ T a n`, converge in `L¹` for every `T > 0` if the summands have a nonlattice law, and for
  `T = π / d` if they are integers with maximal span `d`.
* For integer-valued summands and norming constants with `|a n| ≥ 1` infinitely often, which holds
  whenever `|a n| → ∞`, the bound fails on `1 ≤ |t| ≤ δ |a n|` when `δ ≥ 2 π`, whatever the
  constant and the exponent, because the characteristic function equals `1` at `2 π`.
-/

open MeasureTheory ProbabilityTheory Filter TauCeti
open scoped Real Topology

namespace TauCeti.Examples.LocalLimitStableCharFun

/-- The bound with exponent `α / 2`, for positive norming constants. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (ν : Measure ℝ) [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    ∃ δ > 0, ∃ c > 0, ∀ᶠ n in atTop, ∀ t, 1 ≤ |t| → |t| ≤ δ * a n →
      ‖charFun (P.map (X 0)) (t / a n)‖ ^ n ≤ Real.exp (-c * |t| ^ (α / 2)) := by
  simpa only [abs_of_pos (ha _), neg_mul, one_div_mul_eq_div] using
    hindep.exists_norm_charFun_pow_le_exp hident hν hconv one_half_lt_one

/-- Convergence in `L¹` on every window `|t| ≤ T a n`, for nonlattice summands. The limit is only
assumed not to be a point mass. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX : ¬ (P.map (X 0)).IsLatticeLaw) (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    ∀ T > 0, Tendsto (fun n ↦ ∫ t, ‖(Set.Ioc (-(T * a n)) (T * a n)).indicator
      (charFun (P.map fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n)) t - charFun ν t‖)
      atTop (𝓝 0) := by
  have := (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).2 inferInstance
  obtain ⟨α, -, hνα, -⟩ :=
    hindep.exists_eq_stableMeasure_of_tendstoInDistribution hident (.of_forall ha) hν hconv
  intro T hT
  simpa only [abs_of_pos (ha _)] using hindep.tendsto_integral_norm_indicator_charFun_sub hident
    hνα.isStableLaw hconv hT fun u hu _ ↦ Measure.norm_charFun_lt_one_of_not_isLatticeLaw hX hu

/-- Convergence in `L¹` on the window `|t| ≤ (π / d) a n`, for integer summands of maximal span
`d`. The limit is only assumed not to be a point mass. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℤ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : ℤ} {d : ℕ}
    (hX : (P.map (X 0)).HasMaximalSpan c d) (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ ∫ t, ‖(Set.Ioc (-(π / d * a n)) (π / d * a n)).indicator
      (charFun (P.map fun ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)) t -
        charFun ν t‖) atTop (𝓝 0) := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.2 hX.pos
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hX0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff hX0).2 inferInstance
  have hindep' := hindep.comp (fun _ ↦ (Int.cast : ℤ → ℝ)) fun _ ↦ hcast
  have hident' (i : ℕ) := (hident i).comp hcast
  obtain ⟨α, -, hνα, -⟩ :=
    hindep'.exists_eq_stableMeasure_of_tendstoInDistribution hident' (.of_forall ha) hν hconv
  simpa only [abs_of_pos (ha _), Function.comp_apply] using
    hindep'.tendsto_integral_norm_indicator_charFun_sub hident' hνα.isStableLaw hconv
      (div_pos Real.pi_pos hd) fun u hu hπ ↦ by
        rw [← AEMeasurable.map_map_of_aemeasurable hcast.aemeasurable hX0]
        refine hX.norm_charFun_lt_one_of_abs_lt hu (hπ.trans_lt ?_)
        gcongr
        linarith [Real.pi_pos]

/-- For the standard Cauchy law, `‖φ(t / n)‖ ^ n = exp (-|t|) ≤ exp (-|t| ^ (1 / 2))` for
`|t| ≥ 1`. -/
example {n : ℕ} (hn : n ≠ 0) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖charFun (cauchyMeasure 0 1) (t / n)‖ ^ n ≤ Real.exp (-|t| ^ (1 / 2 : ℝ)) := by
  have hnorm : ‖charFun (cauchyMeasure 0 1) (t / n)‖ ^ n = Real.exp (-|t|) := by
    rw [Probability.charFun_cauchyMeasure, Complex.norm_exp, ← Real.exp_natCast_mul]
    congr 1
    simp [abs_div, mul_div_cancel₀, hn]
  rw [hnorm, Real.exp_le_exp, neg_le_neg_iff]
  exact Real.rpow_le_self_of_one_le ht (by norm_num)

/-- For integer-valued summands the bound fails at `t = 2 π a n`, so `δ < 2 π` is necessary if
`|a n| ≥ 1` infinitely often. -/
example (μ : Measure ℤ) [IsProbabilityMeasure μ] {a : ℕ → ℝ} (ha : ∃ᶠ n in atTop, 1 ≤ |a n|)
    {δ c : ℝ} (hδ : 2 * π ≤ δ) (hc : 0 < c) (s : ℝ) :
    ¬ ∀ᶠ n in atTop, ∀ t, 1 ≤ |t| → |t| ≤ δ * |a n| →
      ‖charFun (μ.map (Int.cast : ℤ → ℝ)) (t / a n)‖ ^ n ≤ Real.exp (-(c * |t| ^ s)) := by
  intro h
  obtain ⟨n, han, hn⟩ := (ha.and_eventually h).exists
  have ha0 : a n ≠ 0 := by
    intro h0
    norm_num [h0] at han
  have habs : |2 * π * a n| = 2 * π * |a n| := by rw [abs_mul, abs_of_pos Real.two_pi_pos]
  have hone : charFun (μ.map (Int.cast : ℤ → ℝ)) (2 * π) = 1 := by
    simpa using periodic_charFun_map_intCast (μ := μ) 0
  have h1 : 1 ≤ 2 * π * |a n| := by nlinarith [Real.two_le_pi]
  have := hn (2 * π * a n) (by rwa [habs]) (by rw [habs]; gcongr)
  rw [mul_div_cancel_right₀ _ ha0, hone, norm_one, one_pow, Real.one_le_exp_iff] at this
  have hpos : 0 < c * |2 * π * a n| ^ s := by positivity
  linarith

end TauCeti.Examples.LocalLimitStableCharFun
