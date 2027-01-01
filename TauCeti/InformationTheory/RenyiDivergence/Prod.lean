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
`TauCeti.hellingerIntegral_pi`), and the logarithm turns the product into a sum
(`TauCeti.renyiDiv_eq_add_of_hellingerIntegral_eq_mul`). An exceptional factor needs care: for
probability measures the Hellinger integral lies in `[0, 1]` when `0 ≤ α ≤ 1` and in `[1, ∞]`
otherwise, so a factor `0` makes the product `0` and a factor `∞` makes it `∞`, and the divergence
of the product is `∞` together with one of the summands.

## Main results

* `TauCeti.renyiDiv_prod`: additivity over binary products.
* `TauCeti.renyiDiv_pi`: additivity over finite products, for dependent products.
* `TauCeti.renyiDiv_pi_const`: the divergence of the laws of independent observations.

## References

* Tim van Erven and Peter Harremoës, *Rényi divergence and Kullback-Leibler divergence*,
  arXiv:1206.2459, version 2 (2014), published in IEEE Transactions on Information Theory 60
  (2014): Theorem 28, (42), p. 15.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

universe u v

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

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
    rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (by simp [h]) (by simp [h])]
    simp [h]
  | insert a s ha ih =>
    intro W _ R S h
    have hs : hellingerIntegral α (Measure.pi fun i : s ↦ P i) (Measure.pi fun i : s ↦ Q i) =
        ∏ i ∈ s, hellingerIntegral α (P i) (Q i) :=
      (hellingerIntegral_pi α _ _).trans
        (Finset.prod_coe_sort s fun i ↦ hellingerIntegral α (P i) (Q i))
    rw [Finset.sum_insert ha, ← ih _ _ hs]
    exact renyiDiv_eq_add_of_hellingerIntegral_eq_mul (by rw [h, Finset.prod_insert ha, hs])

/-- The Rényi divergence of the laws of independent observations indexed by a finite type `ι`, with
common laws `P` and `Q`, is the number of observations times the divergence of `P` from `Q`, for
every real order `α`. -/
theorem renyiDiv_pi_const (ι : Type*) [Fintype ι] (α : ℝ) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    renyiDiv α (Measure.pi fun _ : ι ↦ P) (Measure.pi fun _ : ι ↦ Q) =
      Fintype.card ι * renyiDiv α P Q := by
  simp [renyiDiv_pi]

end TauCeti
