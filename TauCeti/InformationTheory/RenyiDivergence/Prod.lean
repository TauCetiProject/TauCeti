/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.Prod

/-!
# Additivity of the Rényi divergence over products

For probability measures, the Rényi divergence is additive over products:
`renyiDiv α (P.prod P') (Q.prod Q') = renyiDiv α P Q + renyiDiv α P' Q'` and
`renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i, renyiDiv α (P i) (Q i)`. Both identities hold for
every real order `α`, including the orders `α = 1` and `α ≤ 0` where the divergence takes junk
values.

The Hellinger integral is multiplicative over products (`TauCeti.hellingerIntegral_prod`,
`TauCeti.hellingerIntegral_pi`), and the logarithm turns the product into a sum. An exceptional
factor needs care: for probability measures the Hellinger integral lies in `[0, 1]` when
`0 ≤ α ≤ 1` and in `[1, ∞]` otherwise, so a factor `0` makes the product `0` and a factor `∞` makes
it `∞`, and the divergence of the product is `∞` together with one of the summands.

## Main results

* `TauCeti.renyiDiv_eq_add_of_hellingerIntegral_eq_mul`: the divergence of a pair whose Hellinger
  integral is the product of those of two pairs of probability measures is the sum of their
  divergences.
* `TauCeti.renyiDiv_prod`: additivity over binary products.
* `TauCeti.renyiDiv_pi`: additivity over finite products, for dependent products.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Theorem 28, (42), p. 15.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

universe u v

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- If the Hellinger integral of order `α` of one pair of probability measures is infinite, then
the Hellinger integral of order `α` of every pair of probability measures is at least `1`. -/
private lemma one_le_hellingerIntegral_of_eq_top {P Q : Measure X} {P' Q' : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure P']
    [IsProbabilityMeasure Q'] {α : ℝ} (h : hellingerIntegral α P Q = ∞) :
    1 ≤ hellingerIntegral α P' Q' := by
  rcases le_or_gt α 0 with hα | hα
  · exact one_le_hellingerIntegral_of_nonpos hα
  rcases le_or_gt α 1 with hα1 | hα1
  · exact absurd h (hellingerIntegral_lt_top hα.le hα1).ne
  · exact one_le_hellingerIntegral hα1.le

/-- If the Hellinger integral of order `α` of a pair `P`, `Q` is the product of the Hellinger
integrals of two pairs of probability measures, and the Rényi divergence of the first pair is
infinite, then so is the Rényi divergence of `P` from `Q`. -/
private lemma renyiDiv_eq_top_of_hellingerIntegral_eq_mul {P Q : Measure X} {P₁ Q₁ : Measure Y}
    {P₂ Q₂ : Measure Z} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂] {α : ℝ}
    (h : hellingerIntegral α P Q = hellingerIntegral α P₁ Q₁ * hellingerIntegral α P₂ Q₂)
    (h₁ : renyiDiv α P₁ Q₁ = ∞) : renyiDiv α P Q = ∞ := by
  -- The Hellinger integral of the first pair is `0`, and then so is the product, or `∞`, and then
  -- the second factor is at least `1` and the product is `∞`.
  rw [renyiDiv_eq_top_iff, h]
  rcases renyiDiv_eq_top_iff.mp h₁ with ha | ha
  · exact .inl (by rw [ha, zero_mul])
  · exact .inr (by
      rw [ha, ENNReal.top_mul (zero_lt_one.trans_le (one_le_hellingerIntegral_of_eq_top ha)).ne'])

/-- If the Hellinger integral of order `α` of a pair `P`, `Q` is the product of the Hellinger
integrals of two pairs of probability measures, then the Rényi divergence of `P` from `Q` is the
sum of their Rényi divergences, for every real `α`. -/
theorem renyiDiv_eq_add_of_hellingerIntegral_eq_mul {P Q : Measure X} {P₁ Q₁ : Measure Y}
    {P₂ Q₂ : Measure Z} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂] {α : ℝ}
    (h : hellingerIntegral α P Q = hellingerIntegral α P₁ Q₁ * hellingerIntegral α P₂ Q₂) :
    renyiDiv α P Q = renyiDiv α P₁ Q₁ + renyiDiv α P₂ Q₂ := by
  by_cases h₁ : renyiDiv α P₁ Q₁ = ∞
  · rw [h₁, top_add, renyiDiv_eq_top_of_hellingerIntegral_eq_mul h h₁]
  by_cases h₂ : renyiDiv α P₂ Q₂ = ∞
  · rw [h₂, add_top, renyiDiv_eq_top_of_hellingerIntegral_eq_mul (h.trans (mul_comm _ _)) h₂]
  -- Finite summands: the logarithm of the product is the sum of the logarithms.
  obtain ⟨ha0, hatop⟩ := renyiDiv_ne_top_iff.mp h₁
  obtain ⟨hb0, hbtop⟩ := renyiDiv_ne_top_iff.mp h₂
  have h0 : hellingerIntegral α P Q ≠ 0 := by rw [h]; exact mul_ne_zero ha0 hb0
  have htop : hellingerIntegral α P Q ≠ ∞ := by rw [h]; exact ENNReal.mul_ne_top hatop hbtop
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 htop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top ha0 hatop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hb0 hbtop, h, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos ha0 hatop).ne' (ENNReal.toReal_pos hb0 hbtop).ne', add_div]
  rcases le_or_gt 0 α with hα | hα
  · exact ENNReal.ofReal_add (log_toReal_hellingerIntegral_div_nonneg hα)
      (log_toReal_hellingerIntegral_div_nonneg hα)
  -- For `α < 0` both Hellinger integrals are at least `1`, and all three terms are `0`.
  have hle (H : ℝ≥0∞) (h1 : 1 ≤ H) (hH : H ≠ ∞) : Real.log H.toReal / (α - 1) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos
      (Real.log_nonneg (by simpa using ENNReal.toReal_mono hH h1)) (by linarith)
  have ha := hle _ (one_le_hellingerIntegral_of_nonpos (P := P₁) (Q := Q₁) hα.le) hatop
  have hb := hle _ (one_le_hellingerIntegral_of_nonpos (P := P₂) (Q := Q₂) hα.le) hbtop
  rw [ENNReal.ofReal_of_nonpos ha, ENNReal.ofReal_of_nonpos hb,
    ENNReal.ofReal_of_nonpos (add_nonpos ha hb), add_zero]

/-- **Additivity of the Rényi divergence over binary products** of probability measures, for
every real order `α` (cf. van Erven and Harremoës, Theorem 28). -/
theorem renyiDiv_prod (α : ℝ) (P Q : Measure X) (P' Q' : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] :
    renyiDiv α (P.prod P') (Q.prod Q') = renyiDiv α P Q + renyiDiv α P' Q' :=
  renyiDiv_eq_add_of_hellingerIntegral_eq_mul (hellingerIntegral_prod α P Q P' Q')

/-- **Additivity of the Rényi divergence over finite products** of probability measures, for
every real order `α` (cf. van Erven and Harremoës, Theorem 28). For an empty index type both sides
are `0`. -/
theorem renyiDiv_pi {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
    (α : ℝ) (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i, renyiDiv α (P i) (Q i) := by
  classical
  -- Induction over the finset of factors, for every pair whose Hellinger integral is the product
  -- of the Hellinger integrals of the factors; the product over a finset `s` is realized by the
  -- product measures over the subtype of `s`.
  suffices key : ∀ (s : Finset ι) {W : Type (max u v)} [MeasurableSpace W] (R S : Measure W),
      hellingerIntegral α R S = ∏ i ∈ s, hellingerIntegral α (P i) (Q i) →
        renyiDiv α R S = ∑ i ∈ s, renyiDiv α (P i) (Q i) from
    key Finset.univ _ _ (hellingerIntegral_pi α P Q)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro W _ R S h
    rw [Finset.prod_empty] at h
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (by simp [h]) (by simp [h]), h,
      Finset.sum_empty, ENNReal.toReal_one, Real.log_one, zero_div, ENNReal.ofReal_zero]
  | insert a s ha ih =>
    intro W _ R S h
    have hs : hellingerIntegral α (Measure.pi fun i : s ↦ P i) (Measure.pi fun i : s ↦ Q i) =
        ∏ i ∈ s, hellingerIntegral α (P i) (Q i) :=
      (hellingerIntegral_pi α _ _).trans
        (Finset.prod_coe_sort s fun i ↦ hellingerIntegral α (P i) (Q i))
    rw [Finset.sum_insert ha, ← ih _ _ hs]
    exact renyiDiv_eq_add_of_hellingerIntegral_eq_mul (by rw [h, Finset.prod_insert ha, hs])

end TauCeti
