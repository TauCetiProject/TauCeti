/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.JohnNirenberg.Oscillation
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Average

/-!
# Centered conditional oscillations and regular filtrations

The conditional oscillation `A_p` of a sequence `f : ℤ → Ω → E`
(`TauCeti.conditionalOscillation`) tests an `ℱₖ`-measurable set `A` against the increments
`fₙ - fₖ₋₁` from the value *preceding* time `k`. A test therefore also sees the jump `fₖ - fₖ₋₁`
that the information at time `k` reveals. Centering at the conditioning time instead tests `A`
against the increments `fₙ - fₖ` with `n > k`. This file defines the two centered oscillations

* `TauCeti.centeredConditionalOscillation μ ℱ f p`, the supremum of the power means
  `(⨍_A ‖fₙ - fₖ‖^p)^(1/p)` over `k < n` and `ℱₖ`-measurable sets `A` of positive finite measure;
* `TauCeti.centeredMaximalConditionalOscillation μ ℱ f p`, the same supremum with the running
  oscillation `⨆ n > k, ‖fₙ - fₖ‖` inside the average,

and compares them with `A_p` and its maximal version `B_p`
(`TauCeti.maximalConditionalOscillation`). As for `A_p ≤ B_p`, the centered oscillation is at most
its maximal version
(`TauCeti.centeredConditionalOscillation_le_centeredMaximalConditionalOscillation`).

A centered test at time `k` is a test of `A_p` or `B_p` at time `k + 1`, since `ℱₖ ⊆ ℱₖ₊₁`, so
the centered oscillations are never larger
(`TauCeti.centeredConditionalOscillation_le_conditionalOscillation` and
`TauCeti.centeredMaximalConditionalOscillation_le_maximalConditionalOscillation`).

Conversely, suppose the filtration is regular with constant `K`: every `ℱₖ`-measurable set `A` of
positive finite measure lies in an `ℱₖ₋₁`-measurable set `G` with `μ G ≤ K μ A`. The increments
`fₙ - fₖ₋₁` with `n ≥ k` are centered at the conditioning time `k - 1` of `G`, so a test of `A_q`
on `A` is bounded by the same increment averaged over `G`, at the cost of the factor
`μ G / μ A ≤ K` inside the power mean. Hence, for `q ≥ 0`, `A_q ≤ K^(1/q)` times the centered
oscillation (`TauCeti.conditionalOscillation_le_mul_centeredConditionalOscillation`), and likewise
for the running oscillations
(`TauCeti.maximalConditionalOscillation_le_mul_centeredMaximalConditionalOscillation`). On a
regular filtration the two normalizations are thus equivalent up to the factor `K^(1/q)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Section 3.2.d, pp. 187–191.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} [SeminormedAddCommGroup E] {μ : Measure Ω}
  {F : Filtration ℤ m} {f : ℤ → Ω → E} {p q : ℝ} {k : ℤ} {A : Set Ω}

/-- The centered conditional `p`-oscillation of a sequence `f` indexed by `ℤ`: the supremum, over
times `k < n` and `ℱₖ`-measurable sets `A` of positive finite measure, of the `p`-th power mean
over `A` of the increment `‖fₙ - fₖ‖` from the conditioning time `k`. -/
noncomputable def centeredConditionalOscillation (μ : Measure Ω) (F : Filtration ℤ m)
    (f : ℤ → Ω → E) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (A : Set Ω) (_ : MeasurableSet[F k] A) (_ : 0 < μ A) (_ : μ A < ∞) (n : ℤ)
    (_ : k < n), (⨍⁻ ω in A, ‖f n ω - f k ω‖ₑ ^ p ∂μ) ^ p⁻¹

/-- The centered maximal conditional `p`-oscillation of a sequence `f` indexed by `ℤ`: the
supremum, over times `k` and `ℱₖ`-measurable sets `A` of positive finite measure, of the `p`-th
power mean over `A` of the running oscillation `⨆ n > k, ‖fₙ - fₖ‖` after the conditioning time
`k`. -/
noncomputable def centeredMaximalConditionalOscillation (μ : Measure Ω) (F : Filtration ℤ m)
    (f : ℤ → Ω → E) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (A : Set Ω) (_ : MeasurableSet[F k] A) (_ : 0 < μ A) (_ : μ A < ∞),
    (⨍⁻ ω in A, (⨆ n > k, ‖f n ω - f k ω‖ₑ) ^ p ∂μ) ^ p⁻¹

/-- The centered conditional oscillation is at most `c` exactly when every test of it is. -/
theorem centeredConditionalOscillation_le_iff {c : ℝ≥0∞} :
    centeredConditionalOscillation μ F f p ≤ c ↔ ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A →
      0 < μ A → μ A < ∞ → ∀ n, k < n → (⨍⁻ ω in A, ‖f n ω - f k ω‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ c := by
  simp only [centeredConditionalOscillation, iSup_le_iff]

/-- The centered maximal conditional oscillation is at most `c` exactly when every test of it
is. -/
theorem centeredMaximalConditionalOscillation_le_iff {c : ℝ≥0∞} :
    centeredMaximalConditionalOscillation μ F f p ≤ c ↔ ∀ (k : ℤ) (A : Set Ω),
      MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
        (⨍⁻ ω in A, (⨆ n > k, ‖f n ω - f k ω‖ₑ) ^ p ∂μ) ^ p⁻¹ ≤ c := by
  simp only [centeredMaximalConditionalOscillation, iSup_le_iff]

/-- Each test of the centered conditional oscillation is bounded by it. -/
theorem le_centeredConditionalOscillation (hA : MeasurableSet[F k] A) (h₀ : 0 < μ A)
    (h_top : μ A < ∞) {n : ℤ} (hkn : k < n) :
    (⨍⁻ ω in A, ‖f n ω - f k ω‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ centeredConditionalOscillation μ F f p :=
  centeredConditionalOscillation_le_iff.1 le_rfl k A hA h₀ h_top n hkn

/-- Each test of the centered maximal conditional oscillation is bounded by it. -/
theorem le_centeredMaximalConditionalOscillation (hA : MeasurableSet[F k] A) (h₀ : 0 < μ A)
    (h_top : μ A < ∞) :
    (⨍⁻ ω in A, (⨆ n > k, ‖f n ω - f k ω‖ₑ) ^ p ∂μ) ^ p⁻¹ ≤
      centeredMaximalConditionalOscillation μ F f p :=
  centeredMaximalConditionalOscillation_le_iff.1 le_rfl k A hA h₀ h_top

/-- The centered conditional oscillation is at most the centered maximal conditional
oscillation: each increment `‖fₙ - fₖ‖` with `n > k` is at most the running oscillation after
time `k`. -/
theorem centeredConditionalOscillation_le_centeredMaximalConditionalOscillation
    (μ : Measure Ω) (F : Filtration ℤ m) (f : ℤ → Ω → E) (p : ℝ) :
    centeredConditionalOscillation μ F f p ≤ centeredMaximalConditionalOscillation μ F f p := by
  refine centeredConditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦
    le_trans ?_ (le_centeredMaximalConditionalOscillation hA h₀ h_top)
  have hle (ω : Ω) : ‖f n ω - f k ω‖ₑ ≤ ⨆ n > k, ‖f n ω - f k ω‖ₑ :=
    le_iSup₂_of_le n hkn le_rfl
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · -- For a negative exponent both powers reverse the order.
    exact ENNReal.rpow_le_rpow_of_nonpos (setLAverage_mono_ae _ <| ae_of_all _ fun ω ↦
      ENNReal.rpow_le_rpow_of_nonpos (hle ω) hp.le) (inv_lt_zero.2 hp).le
  · simp
  · exact ENNReal.rpow_le_rpow (setLAverage_mono_ae _ <| ae_of_all _ fun ω ↦
      ENNReal.rpow_le_rpow (hle ω) hp.le) (inv_nonneg.2 hp.le)

/-- The centered conditional oscillation is at most the conditional oscillation: a centered test
at time `k` is a test of the conditional oscillation at time `k + 1`. -/
theorem centeredConditionalOscillation_le_conditionalOscillation (μ : Measure Ω)
    (F : Filtration ℤ m) (f : ℤ → Ω → E) (p : ℝ) :
    centeredConditionalOscillation μ F f p ≤ conditionalOscillation μ F f p := by
  refine centeredConditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦ ?_
  have h := le_conditionalOscillation (f := f) (p := p) (F.mono (le_add_of_nonneg_right
    zero_le_one) _ hA) h₀ h_top (Order.add_one_le_iff.2 hkn)
  rwa [add_sub_cancel_right] at h

/-- The centered maximal conditional oscillation is at most the maximal conditional oscillation:
a centered test at time `k` is a test of the maximal conditional oscillation at time `k + 1`. -/
theorem centeredMaximalConditionalOscillation_le_maximalConditionalOscillation (μ : Measure Ω)
    (F : Filtration ℤ m) (f : ℤ → Ω → E) (p : ℝ) :
    centeredMaximalConditionalOscillation μ F f p ≤ maximalConditionalOscillation μ F f p := by
  refine centeredMaximalConditionalOscillation_le_iff.2 fun k A hA h₀ h_top ↦ ?_
  have h := le_maximalConditionalOscillation (f := f) (p := p)
    (F.mono (le_add_of_nonneg_right zero_le_one) _ hA) h₀ h_top
  -- The running oscillation from time `k + 1` is the one after time `k`.
  simpa only [ge_iff_le, gt_iff_lt, Order.add_one_le_iff, add_sub_cancel_right] using h

/-- **Regular filtrations.** Suppose that every `ℱₖ`-measurable set `A` of positive finite
measure lies in an `ℱₖ₋₁`-measurable set `G` with `μ G ≤ K μ A`. Then for `q ≥ 0` the conditional
`q`-oscillation is at most `K^(1/q)` times the centered conditional `q`-oscillation. -/
theorem conditionalOscillation_le_mul_centeredConditionalOscillation (hq : 0 ≤ q) {K : ℝ≥0}
    (hK : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
      ∃ G, MeasurableSet[F (k - 1)] G ∧ A ⊆ G ∧ μ G ≤ K * μ A) :
    conditionalOscillation μ F f q ≤ (K : ℝ≥0∞) ^ q⁻¹ * centeredConditionalOscillation μ F f q := by
  refine conditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦ ?_
  obtain ⟨G, hG, hAG, hGK⟩ := hK k A hA h₀ h_top
  have hG_top : μ G < ∞ := hGK.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h_top)
  refine (rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (inv_nonneg.2 hq) hAG hG_top.ne
    hGK).trans ?_
  gcongr
  exact le_centeredConditionalOscillation hG (h₀.trans_le (measure_mono hAG)) hG_top (by omega)

/-- **Regular filtrations.** Suppose that every `ℱₖ`-measurable set `A` of positive finite
measure lies in an `ℱₖ₋₁`-measurable set `G` with `μ G ≤ K μ A`. Then for `q ≥ 0` the maximal
conditional `q`-oscillation is at most `K^(1/q)` times the centered maximal conditional
`q`-oscillation. -/
theorem maximalConditionalOscillation_le_mul_centeredMaximalConditionalOscillation (hq : 0 ≤ q)
    {K : ℝ≥0} (hK : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
      ∃ G, MeasurableSet[F (k - 1)] G ∧ A ⊆ G ∧ μ G ≤ K * μ A) :
    maximalConditionalOscillation μ F f q ≤
      (K : ℝ≥0∞) ^ q⁻¹ * centeredMaximalConditionalOscillation μ F f q := by
  refine maximalConditionalOscillation_le_iff.2 fun k A hA h₀ h_top ↦ ?_
  obtain ⟨G, hG, hAG, hGK⟩ := hK k A hA h₀ h_top
  have h := le_centeredMaximalConditionalOscillation (f := f) (p := q) hG
    (h₀.trans_le (measure_mono hAG)) (hGK.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h_top))
  -- The running oscillation after time `k - 1` is the one from time `k`.
  simp only [gt_iff_lt, Order.sub_one_lt_iff] at h
  exact (rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (inv_nonneg.2 hq) hAG
    (hGK.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h_top)).ne hGK).trans (by gcongr)

end TauCeti
