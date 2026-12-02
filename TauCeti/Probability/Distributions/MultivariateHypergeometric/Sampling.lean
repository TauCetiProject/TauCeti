/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Aggregation

/-!
# Category counts in a uniform sample without replacement

Selecting a uniformly distributed subset of a given size and counting its items by category
gives the multivariate hypergeometric law. First distinguish all items by their own indices,
then aggregate these singleton categories through the given labelling.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {α β : Type*} [Fintype β]
  [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]

/-- The membership vector of a uniform fixed-size subset has the multivariate hypergeometric
law of a population with one item of every category. -/
private theorem map_indicator_uniformOn_powersetCard_univ [Fintype α] [DecidableEq α] (n : ℕ) :
    (uniformOn ((univ : Finset α).powersetCard n : Set (Finset α))).map
        (fun s i ↦ if i ∈ s then (1 : ℕ) else 0) =
      multivariateHypergeometricMeasure (fun _ : α ↦ 1) n := by
  classical
  set v : Finset α → α → ℕ := fun s i ↦ if i ∈ s then 1 else 0 with hv_def
  have hv : Function.Injective v := by
    intro s t h
    ext i
    simpa [hv_def] using congrArg (fun w : α → ℕ ↦ w i = 1) h
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    multivariateHypergeometricMeasure_singleton]
  by_cases hk : ∀ i, k i ≤ 1
  · have ht : ∃ t, v t = k := by
      refine ⟨univ.filter (fun i ↦ k i = 1), ?_⟩
      funext i
      have := hk i
      by_cases hi : k i = 1 <;> simp [hv_def, hi]
      omega
    obtain ⟨t, rfl⟩ := ht
    have hsum : ∑ i, v t i = #t := by simp [hv_def]
    have hprod : ∏ i, ((1 : ℕ).choose (v t i) : ℝ≥0∞) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      by_cases hi : i ∈ t <;> simp [hv_def, hi]
    have hpre : v ⁻¹' {v t} = {t} := Set.ext fun s ↦ hv.eq_iff
    rw [hpre, ← Finset.coe_singleton, uniformOn_apply_finset,
      card_powersetCard, card_univ, hsum]
    by_cases h : #t = n
    · have hmem : t ∈ (univ : Finset α).powersetCard n := mem_powersetCard.mpr ⟨subset_univ _, h⟩
      simp [h, hmem, multivariateHypergeometricWeight_def, hprod, hsum]
    · have hmem : t ∉ (univ : Finset α).powersetCard n := by simpa [mem_powersetCard] using h
      simp [h, hmem]
  · have hpre : v ⁻¹' {k} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      apply hk
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hs
      intro i
      rw [← hs]
      by_cases hi : i ∈ s <;> simp [hv_def, hi]
    have hw : multivariateHypergeometricWeight (fun _ : α ↦ 1) k = 0 := by
      by_contra hn
      exact hk ((multivariateHypergeometricWeight_ne_zero_iff _ _).mp hn)
    simp [hpre, hw]

/-- Counts of the categories in a uniform subset of size `n` have the multivariate
hypergeometric law with population sizes given by the fibres of the category map. -/
private theorem map_card_filter_uniformOn_powersetCard_univ [Fintype α] [DecidableEq β]
    (f : α → β) (n : ℕ) :
    (uniformOn ((univ : Finset α).powersetCard n : Set (Finset α))).map
        (fun s j ↦ #(s.filter (fun i ↦ f i = j))) =
      multivariateHypergeometricMeasure (fun j ↦ #(univ.filter (fun i ↦ f i = j))) n := by
  classical
  have h := map_funOnFinite_map_multivariateHypergeometricMeasure f (fun _ : α ↦ 1) n
  rw [← map_indicator_uniformOn_powersetCard_univ, Measure.map_map
    (measurable_of_countable _) (measurable_of_countable _)] at h
  convert h using 2
  · ext s j
    simp only [Function.comp_apply, FunOnFinite.map_apply_apply, sum_ite_mem, sum_const,
      smul_eq_mul, mul_one]
    congr 1
    ext i
    simp [and_comm]
  · ext j
    simp [FunOnFinite.map_apply_apply]

/-- The category-count law for sampling from a finite subpopulation in an arbitrary carrier. -/
theorem map_card_filter_uniformOn_powersetCard [DecidableEq β] (s : Finset α) (f : α → β) (n : ℕ) :
    (uniformOn (s.powersetCard n : Set (Finset α))).map (fun u j ↦ #(u.filter (f · = j))) =
      multivariateHypergeometricMeasure (fun j ↦ #(s.filter (f · = j))) n := by
  classical
  let : MeasurableSpace (Finset s) := ⊤
  let e := Function.Embedding.subtype (· ∈ s)
  have he : (univ : Finset s).map e = s := s.attach_map_val
  have hmap := e.map_finsetMap_uniformOn_powersetCard (univ : Finset s) n
  rw [he] at hmap
  have hcount := map_card_filter_uniformOn_powersetCard_univ (fun i : s ↦ f i) n
  have hm := Set.aemeasurable_uniformOn (s.powersetCard n : Set (Finset α))
    (fun u j ↦ #(u.filter (f · = j)))
  rw [← hmap] at hm ⊢
  rw [hm.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable]
  have hfiber (u : Finset s) (j : β) :
      #((u.map e).filter (f · = j)) = #(u.filter (fun i : s ↦ f i = j)) := by
    rw [filter_map, card_map]
    apply congrArg card (filter_congr ?_)
    intro i _
    simp only [Function.comp_apply, e, Function.Embedding.coe_subtype]
  have hcard (j : β) : #(s.filter (f · = j)) = #(univ.filter (fun i : s ↦ f i = j)) := by
    calc
      _ = #(((univ : Finset s).map e).filter (f · = j)) :=
        congrArg (fun t : Finset α ↦ #(t.filter (f · = j))) he.symm
      _ = _ := hfiber _ _
  simpa only [Function.comp_def, hfiber, hcard] using hcount

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

variable {Ω α β : Type*} [MeasurableSpace Ω] [Fintype β] [DecidableEq β]
  [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]

/-- Counting categories in a random uniform fixed-size subset has the multivariate
hypergeometric law. -/
theorem card_filter_multivariateHypergeometricMeasure {P : Measure Ω} {S : Ω → Finset α}
    {s : Finset α} {n : ℕ} (hS : HasLaw S (uniformOn (s.powersetCard n : Set (Finset α))) P)
    (f : α → β) :
    HasLaw (fun ω j ↦ #((S ω).filter (fun i ↦ f i = j)))
      (TauCeti.Probability.multivariateHypergeometricMeasure
        (fun j ↦ #(s.filter (fun i ↦ f i = j))) n) P := by
  have hcount : HasLaw (fun s : Finset α ↦ fun j ↦ #(s.filter (fun i ↦ f i = j)))
      (TauCeti.Probability.multivariateHypergeometricMeasure
        (fun j ↦ #(s.filter (fun i ↦ f i = j))) n)
      (uniformOn (s.powersetCard n : Set (Finset α))) :=
    ⟨Set.aemeasurable_uniformOn _ _,
      TauCeti.Probability.map_card_filter_uniformOn_powersetCard s f n⟩
  exact hcount.fun_comp hS

end ProbabilityTheory.HasLaw
