/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pi
import TauCeti.InformationTheory.RenyiDivergence.Limit

/-!
# Additivity of the Rényi divergence over products

For probability measures, the Rényi divergence is additive over products:
`renyiDiv α (P.prod P') (Q.prod Q') = renyiDiv α P Q + renyiDiv α P' Q'` and
`renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i, renyiDiv α (P i) (Q i)`. Both identities hold for
every real order `α`. At the order `1` they are the additivity of the Kullback–Leibler divergence
(`TauCeti.klDiv_pi`), and at the order `0` the limits of the identities at the positive orders. The
orders `α < 0`, where the divergence is `0` or `∞`, are not used.

At the other orders, the Hellinger integral is multiplicative over products
(`TauCeti.hellingerIntegral_prod`, `TauCeti.hellingerIntegral_pi`), and the logarithm turns the
product into a sum. An exceptional factor needs care: for probability measures the Hellinger
integral lies in `[0, 1]` when `0 ≤ α ≤ 1` and in `[1, ∞]` otherwise, so a factor `0` makes the
product `0` and a factor `∞` makes it `∞`, and the divergence of the product is `∞` together with
one of the summands.

## Main results

* `TauCeti.renyiDiv_prod`: additivity over binary products.
* `TauCeti.renyiDiv_pi`: additivity over finite products, for dependent products.

## References

* Tim van Erven and Peter Harremoës, *Rényi divergence and Kullback-Leibler divergence*,
  arXiv:1206.2459, version 2 (2014), published in IEEE Transactions on Information Theory 60
  (2014): Theorem 28, (42), p. 15.
-/

public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal

namespace TauCeti

universe u v

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- If the Hellinger integral of order `α ≠ 0, 1` of a pair `P`, `Q` of probability measures is the
product of the Hellinger integrals of two pairs of probability measures, and the Rényi divergence
of the first pair is infinite, then so is the Rényi divergence of `P` from `Q`. -/
private lemma renyiDiv_eq_top_of_hellingerIntegral_eq_mul {P Q : Measure X} {P₁ Q₁ : Measure Y}
    {P₂ Q₂ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₂] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (h : hellingerIntegral α P Q = hellingerIntegral α P₁ Q₁ * hellingerIntegral α P₂ Q₂)
    (h₁ : renyiDiv α P₁ Q₁ = ∞) : renyiDiv α P Q = ∞ := by
  -- The Hellinger integral of the first pair is `0`, and then so is the product, or `∞`, and then
  -- the second factor is at least `1` and the product is `∞`.
  rw [renyiDiv_eq_top_iff hα₀ hα₁, h]
  rcases (renyiDiv_eq_top_iff hα₀ hα₁).mp h₁ with ha | ha
  · exact .inl (by rw [ha, zero_mul])
  · -- An infinite Hellinger integral of probability measures forces `α < 0` or `α > 1`.
    have h1 : 1 ≤ hellingerIntegral α P₂ Q₂ := by
      rcases le_or_gt α 0 with hα | hα
      · exact one_le_hellingerIntegral_of_nonpos hα
      rcases le_or_gt α 1 with hα1 | hα1
      · exact absurd ha (hellingerIntegral_lt_top hα.le hα1).ne
      · exact one_le_hellingerIntegral hα1.le
    exact .inr (by rw [ha, ENNReal.top_mul (zero_lt_one.trans_le h1).ne'])

/-- If the Hellinger integral of order `α` of a pair `P`, `Q` is the product of the Hellinger
integrals of two pairs of probability measures, then the Rényi divergence of `P` from `Q` is the
sum of their Rényi divergences, for every real `α ≠ 0, 1`. -/
private lemma renyiDiv_eq_add_of_hellingerIntegral_eq_mul {P Q : Measure X} {P₁ Q₁ : Measure Y}
    {P₂ Q₂ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₂] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (h : hellingerIntegral α P Q = hellingerIntegral α P₁ Q₁ * hellingerIntegral α P₂ Q₂) :
    renyiDiv α P Q = renyiDiv α P₁ Q₁ + renyiDiv α P₂ Q₂ := by
  by_cases h₁ : renyiDiv α P₁ Q₁ = ∞
  · rw [h₁, top_add, renyiDiv_eq_top_of_hellingerIntegral_eq_mul hα₀ hα₁ h h₁]
  by_cases h₂ : renyiDiv α P₂ Q₂ = ∞
  · rw [h₂, add_top, renyiDiv_eq_top_of_hellingerIntegral_eq_mul hα₀ hα₁
      (h.trans (mul_comm _ _)) h₂]
  -- Finite summands: the logarithm of the product is the sum of the logarithms.
  obtain ⟨ha0, hatop⟩ := (renyiDiv_ne_top_iff hα₀ hα₁).mp h₁
  obtain ⟨hb0, hbtop⟩ := (renyiDiv_ne_top_iff hα₀ hα₁).mp h₂
  have h0 : hellingerIntegral α P Q ≠ 0 := by rw [h]; exact mul_ne_zero ha0 hb0
  have htop : hellingerIntegral α P Q ≠ ∞ := by rw [h]; exact ENNReal.mul_ne_top hatop hbtop
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ h0 htop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ ha0 hatop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ hb0 hbtop, h, ENNReal.toReal_mul,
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
  simp [ENNReal.ofReal_of_nonpos, ha, hb, add_nonpos ha hb]

/-- Additivity over finite products at the orders different from `0` and `1`. -/
private lemma renyiDiv_pi_of_ne {ι : Type u} [Fintype ι] {X : ι → Type v}
    [∀ i, MeasurableSpace (X i)] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (P Q : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i, renyiDiv α (P i) (Q i) := by
  classical
  -- Induction over the finset of factors, for every pair whose Hellinger integral is the product
  -- of the Hellinger integrals of the factors; the product over a finset `s` is realized by the
  -- product measures over the subtype of `s`.
  suffices key : ∀ (s : Finset ι) {W : Type (max u v)} [MeasurableSpace W] (R S : Measure W)
      [IsProbabilityMeasure R] [IsProbabilityMeasure S],
      hellingerIntegral α R S = ∏ i ∈ s, hellingerIntegral α (P i) (Q i) →
        renyiDiv α R S = ∑ i ∈ s, renyiDiv α (P i) (Q i) from
    key Finset.univ _ _ (hellingerIntegral_pi α P Q)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro W _ R S _ _ h
    rw [Finset.prod_empty] at h
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ (by simp [h]) (by simp [h])]
    simp [h]
  | insert a s ha ih =>
    intro W _ R S _ _ h
    have hs : hellingerIntegral α (Measure.pi fun i : s ↦ P i) (Measure.pi fun i : s ↦ Q i) =
        ∏ i ∈ s, hellingerIntegral α (P i) (Q i) :=
      (hellingerIntegral_pi α _ _).trans
        (Finset.prod_coe_sort s fun i ↦ hellingerIntegral α (P i) (Q i))
    rw [Finset.sum_insert ha, ← ih _ _ hs]
    exact renyiDiv_eq_add_of_hellingerIntegral_eq_mul hα₀ hα₁
      (by rw [h, Finset.prod_insert ha, hs])

/-- **Additivity of the Rényi divergence over binary products** of probability measures, for
every real order `α` (cf. van Erven and Harremoës, Theorem 28). -/
theorem renyiDiv_prod (α : ℝ) (P Q : Measure X) (P' Q' : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] :
    renyiDiv α (P.prod P') (Q.prod Q') = renyiDiv α P Q + renyiDiv α P' Q' := by
  have key {β : ℝ} (hβ₀ : β ≠ 0) (hβ₁ : β ≠ 1) :
      renyiDiv β (P.prod P') (Q.prod Q') = renyiDiv β P Q + renyiDiv β P' Q' :=
    renyiDiv_eq_add_of_hellingerIntegral_eq_mul hβ₀ hβ₁ (hellingerIntegral_prod β P Q P' Q')
  rcases eq_or_ne α 0 with rfl | hα₀
  · refine tendsto_nhds_unique (tendsto_renyiDiv_nhdsGT_zero _ _)
      (((tendsto_renyiDiv_nhdsGT_zero P Q).add (tendsto_renyiDiv_nhdsGT_zero P' Q')).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ using (key hβ.1.ne' hβ.2.ne).symm
  rcases eq_or_ne α 1 with rfl | hα₁
  · simp only [renyiDiv_one, klDiv_prod_prod]
  · exact key hα₀ hα₁

/-- **Additivity of the Rényi divergence over finite products** of probability measures, for
every real order `α` (cf. van Erven and Harremoës, Theorem 28). For an empty index type both sides
are `0`. -/
theorem renyiDiv_pi {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
    (α : ℝ) (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i, renyiDiv α (P i) (Q i) := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · refine tendsto_nhds_unique (tendsto_renyiDiv_nhdsGT_zero _ _)
      ((tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_renyiDiv_nhdsGT_zero (P i) (Q i)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
      using (renyiDiv_pi_of_ne hβ.1.ne' hβ.2.ne P Q).symm
  rcases eq_or_ne α 1 with rfl | hα₁
  · simp only [renyiDiv_one, klDiv_pi]
  · exact renyiDiv_pi_of_ne hα₀ hα₁ P Q

end TauCeti
