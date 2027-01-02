/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Topology.UnitInterval.NNReal

/-!
# The likelihood ratio of two Bernoulli laws

The likelihood ratio of the Bernoulli laws `Ber(true, false, p)` and `Ber(true, false, q)` on `Bool`
is the function with value `p / q` at `true` and `(1 - p) / (1 - q)` at `false`, with quotients in
`[0, ∞]`. If the first law is absolutely continuous with respect to the second one, it is the
density of the first law with respect to the second one.

## Main definitions

* `TauCeti.bernoulliLikelihoodRatio p q`: the likelihood ratio of the Bernoulli laws of parameters
  `p` and `q`.

## Main statements

* `TauCeti.withDensity_bernoulliLikelihoodRatio`: the likelihood ratio is the density of the first
  law with respect to the second one, if the first law is absolutely continuous with respect to the
  second one.
* `TauCeti.bernoulliLikelihoodRatio_ne_top`, `TauCeti.ae_bernoulliLikelihoodRatio_ne_zero`: it is
  finite if the first law is absolutely continuous with respect to the second one, and positive
  almost everywhere for the first law.
* `TauCeti.inv_bernoulliLikelihoodRatio`: exchanging the two parameters inverts the likelihood
  ratio, unless both are `0` or both are `1`.
* `TauCeti.bernoulliLikelihoodRatio_self`: the likelihood ratio of equal parameters in `(0, 1)` is
  `1`.
* `TauCeti.lintegral_div_bernoulliLikelihoodRatio_le`: the integral of `Y` divided by the likelihood
  ratio, against the first law, is at most the integral of `Y` against the second one.

The expected logarithm of the likelihood ratio is
`TauCeti.erealIntegral_log_bernoulliLikelihoodRatio`, in
`TauCeti.InformationTheory.KullbackLeibler.Bernoulli`.

## Provenance

The likelihood ratio and its first-order condition are adapted from Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2025 Rémy Degenne: file `Statlib/EValues/Bernoulli.lean` by Rémy Degenne
and Gaëtan Serré, declaration `isNumeraire_bernoulli`.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace TauCeti

variable {p q : I}

/-- The likelihood ratio of the Bernoulli laws of parameters `p` and `q`: its value is `p / q` at
`true` and `(1 - p) / (1 - q)` at `false`. The quotients are those of `[0, ∞]`: if the denominator
is `0`, the value is `∞` for a positive numerator, and `0` for the numerator `0`. -/
noncomputable def bernoulliLikelihoodRatio (p q : I) (b : Bool) : ℝ≥0∞ :=
  cond b (ENNReal.ofReal p / ENNReal.ofReal q) (ENNReal.ofReal (1 - p) / ENNReal.ofReal (1 - q))

/-- The definition of the likelihood ratio. -/
theorem bernoulliLikelihoodRatio_def (p q : I) (b : Bool) :
    bernoulliLikelihoodRatio p q b =
      cond b (ENNReal.ofReal p / ENNReal.ofReal q)
        (ENNReal.ofReal (1 - p) / ENNReal.ofReal (1 - q)) := (rfl)

/-- The likelihood ratio at `true`. -/
@[simp]
theorem bernoulliLikelihoodRatio_true (p q : I) :
    bernoulliLikelihoodRatio p q true = ENNReal.ofReal p / ENNReal.ofReal q := (rfl)

/-- The likelihood ratio at `false`. -/
@[simp]
theorem bernoulliLikelihoodRatio_false (p q : I) :
    bernoulliLikelihoodRatio p q false = ENNReal.ofReal (1 - p) / ENNReal.ofReal (1 - q) := (rfl)

/-- Exchanging the two parameters inverts the likelihood ratio, unless both are `0` or both are
`1`. -/
theorem inv_bernoulliLikelihoodRatio (h0 : p ≠ 0 ∨ q ≠ 0) (h1 : p ≠ 1 ∨ q ≠ 1) (b : Bool) :
    (bernoulliLikelihoodRatio p q b)⁻¹ = bernoulliLikelihoodRatio q p b := by
  cases b
  · rw [bernoulliLikelihoodRatio_false, bernoulliLikelihoodRatio_false]
    exact ENNReal.inv_div (.inl ENNReal.ofReal_ne_top)
      (by simpa only [ne_eq, ofReal_one_sub_eq_zero_iff] using h1.symm)
  · rw [bernoulliLikelihoodRatio_true, bernoulliLikelihoodRatio_true]
    exact ENNReal.inv_div (.inl ENNReal.ofReal_ne_top)
      (by simpa only [ne_eq, ofReal_eq_zero_iff] using h0.symm)

/-- The likelihood ratio of equal parameters in `(0, 1)` is `1`. -/
@[simp]
theorem bernoulliLikelihoodRatio_self (h0 : p ≠ 0) (h1 : p ≠ 1) (b : Bool) :
    bernoulliLikelihoodRatio p p b = 1 := by
  cases b
  · rw [bernoulliLikelihoodRatio_false]
    exact ENNReal.div_self (by simpa only [ne_eq, ofReal_one_sub_eq_zero_iff] using h1)
      ENNReal.ofReal_ne_top
  · rw [bernoulliLikelihoodRatio_true]
    exact ENNReal.div_self (by simpa only [ne_eq, ofReal_eq_zero_iff] using h0)
      ENNReal.ofReal_ne_top

/-- The likelihood ratio is finite if the law of parameter `p` is absolutely continuous with respect
to that of parameter `q`, which is what the hypotheses say; they hold if `0 < q < 1`. -/
theorem bernoulliLikelihoodRatio_ne_top (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) (b : Bool) :
    bernoulliLikelihoodRatio p q b ≠ ∞ := by
  have h {a c : ℝ≥0∞} (ha : a ≠ ∞) (hac : c = 0 → a = 0) : a / c ≠ ∞ := fun hd ↦
    (ENNReal.div_eq_top_iff.1 hd).elim (fun hd ↦ hd.1 (hac hd.2)) fun hd ↦ ha hd.1
  cases b
  · rw [bernoulliLikelihoodRatio_false]
    exact h ENNReal.ofReal_ne_top (by simpa only [ofReal_one_sub_eq_zero_iff] using h1)
  · rw [bernoulliLikelihoodRatio_true]
    exact h ENNReal.ofReal_ne_top (by simpa only [ofReal_eq_zero_iff] using h0)

/-- The likelihood ratio is the density of the Bernoulli law of parameter `p` with respect to that
of parameter `q`. The hypotheses say that the first law is absolutely continuous with respect to the
second one; they hold if `0 < q < 1`. -/
theorem withDensity_bernoulliLikelihoodRatio (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    Ber(true, false, q).withDensity (bernoulliLikelihoodRatio p q) = Ber(true, false, p) := by
  have h0' : ENNReal.ofReal q = 0 → ENNReal.ofReal p = 0 := by
    simpa only [ofReal_eq_zero_iff] using h0
  have h1' : ENNReal.ofReal (1 - q) = 0 → ENNReal.ofReal (1 - p) = 0 := by
    simpa only [ofReal_one_sub_eq_zero_iff] using h1
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator_one hs,
    Probability.lintegral_bernoulliMeasure_eq_ofReal,
    Probability.lintegral_bernoulliMeasure_eq_ofReal]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp [ht, hf, ENNReal.mul_div_cancel' h0', ENNReal.mul_div_cancel' h1']

/-- The likelihood ratio is positive almost everywhere for the law in the numerator. -/
theorem ae_bernoulliLikelihoodRatio_ne_zero (p q : I) :
    ∀ᵐ b ∂Ber(true, false, p), bernoulliLikelihoodRatio p q b ≠ 0 := by
  rw [bernoulliMeasure_def, ae_add_measure_iff]
  constructor
  · rcases (nonneg p).eq_or_lt with hp | hp
    · simp [Set.Icc.coe_eq_zero.1 hp.symm]
    · refine Measure.ae_smul_measure ?_ _
      simpa [ae_dirac_eq] using hp
  · rcases (unitInterval.one_sub_nonneg p).eq_or_lt with hp | hp
    · simp [Set.Icc.coe_eq_one.1 (sub_eq_zero.1 hp.symm).symm]
    · refine Measure.ae_smul_measure ?_ _
      simpa [ae_dirac_eq] using hp

/-- **The first-order condition for the likelihood ratio.** The integral of the ratio of `Y` and the
likelihood ratio, against the law in the numerator, is at most the integral of `Y` against the law
in the denominator. In particular it is at most `1` for an e-variable `Y`. -/
theorem lintegral_div_bernoulliLikelihoodRatio_le (p q : I) (Y : Bool → ℝ≥0∞) :
    ∫⁻ b, Y b / bernoulliLikelihoodRatio p q b ∂Ber(true, false, p) ≤
      ∫⁻ b, Y b ∂Ber(true, false, q) := by
  have h {a c : ℝ≥0∞} (ha : a ≠ ∞) (hc : c ≠ ∞) (y : ℝ≥0∞) : a * (y / (a / c)) ≤ c * y := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    rw [div_eq_mul_inv, ENNReal.inv_div (.inl hc) (.inr ha0), mul_left_comm, mul_comm c]
    gcongr
    exact ENNReal.mul_div_le
  rw [Probability.lintegral_bernoulliMeasure_eq_ofReal,
    Probability.lintegral_bernoulliMeasure_eq_ofReal, bernoulliLikelihoodRatio_true,
    bernoulliLikelihoodRatio_false]
  exact add_le_add (h ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _)
    (h ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _)

end TauCeti
