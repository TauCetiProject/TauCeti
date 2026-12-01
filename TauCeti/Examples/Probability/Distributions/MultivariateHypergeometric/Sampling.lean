/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Sampling
import Mathlib.Tactic.NormNum

/-!
# A uniform two-item sample from two categories of sizes two and three

Among the ten two-element subsets, exactly three have no marked item, six have one,
and one has two. The count vectors record both category totals.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Examples

/-- In the population with two marked and three unmarked items, the joint count masses for
two draws without replacement are `3/10`, `6/10`, and `1/10`. -/
theorem uniform_two_subset_marked_count_masses :
    let f := fun i : Fin 5 ↦ decide (i.val < 2)
    let μ := (uniformOn ((univ : Finset (Fin 5)).powersetCard 2 : Set (Finset (Fin 5)))).map
      (fun s j ↦ #(s.filter (fun i ↦ f i = j)))
    μ {fun b ↦ if b then 0 else 2} = 3 / 10 ∧
      μ {fun b ↦ if b then 1 else 1} = 6 / 10 ∧
      μ {fun b ↦ if b then 2 else 0} = 1 / 10 := by
  intro f μ
  have hK : (fun b ↦ #((univ : Finset (Fin 5)).filter (fun i ↦ f i = b))) =
      (fun b ↦ if b then 2 else 3) := by
    funext b
    cases b <;> decide
  have hμ : μ = Probability.multivariateHypergeometricMeasure (fun b ↦ if b then 2 else 3) 2 := by
    rw [← hK]
    exact Probability.map_card_filter_uniformOn_powersetCard_univ f 2
  rw [hμ]
  norm_num [Probability.multivariateHypergeometricMeasure_singleton,
    Probability.multivariateHypergeometricWeight_def, Fintype.sum_bool, Fintype.prod_bool,
    Nat.choose]

-- The empty population has exactly one subset of size zero. Its count vector is zero.
example (f : Fin 0 → Bool) :
    (uniformOn ((univ : Finset (Fin 0)).powersetCard 0 : Set (Finset (Fin 0)))).map
        (fun s j ↦ #(s.filter (fun i ↦ f i = j))) = Measure.dirac 0 := by
  rw [Probability.map_card_filter_uniformOn_powersetCard_univ,
    Probability.multivariateHypergeometricMeasure_zero_sample]

-- A sample larger than its population has zero measure; in particular this holds on the empty
-- population for every positive sample size.
example {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    (f : α → β) {n : ℕ} (hn : Fintype.card α < n) :
    (uniformOn ((univ : Finset α).powersetCard n : Set (Finset α))).map
        (fun s j ↦ #(s.filter (fun i ↦ f i = j))) = 0 := by
  rw [Probability.map_card_filter_uniformOn_powersetCard_univ]
  apply Probability.multivariateHypergeometricMeasure_eq_zero_of_lt
  simpa [sum_card_fiberwise_eq_card_filter] using hn

-- A sparse population in an infinite carrier: one of the three possible draws is marked.
example :
    let s : Finset ℕ := {7, 11, 101}
    let f := fun i : ℕ ↦ decide (i = 101)
    ((uniformOn (s.powersetCard 1 : Set (Finset ℕ))).map (fun u j ↦ #(u.filter (f · = j))))
      {fun b ↦ if b then 1 else 0} = 1 / 3 := by
  intro s f
  rw [Probability.map_card_filter_uniformOn_powersetCard]
  have hK : (fun j ↦ #(s.filter (f · = j))) = (fun b ↦ if b then 1 else 2) := by
    funext b
    cases b <;> decide
  rw [hK]
  norm_num [Probability.multivariateHypergeometricMeasure_singleton,
    Probability.multivariateHypergeometricWeight_def, Fintype.sum_bool, Fintype.prod_bool,
    Nat.choose]

end TauCeti.Examples
