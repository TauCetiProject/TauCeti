/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Copula.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Topology.Order.Chain
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.TFAE

/-!
# Characterizations of comonotonicity

A finite real random vector is comonotone exactly when its joint distribution function is the
minimum of its marginal distribution functions. Equivalently, its law is the comonotone law of
its own margins, or it is carried by a chain for the coordinatewise order.

`MeasureTheory.Measure.comonotone_tfae` gives these three characterizations. The carrying chain
need not be measurable; the comonotone law itself admits a closed carrying chain.

## References

* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls*, ETH Zürich preprint, November 1998, Theorem 2, p. 14, for the
  two-dimensional characterization. Here the index type is any nonempty finite type.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {ι : Type*}

/-- The comonotone law is carried by a closed coordinatewise chain. -/
theorem exists_isClosed_isChain_comonotoneLaw [Countable ι] (μ : ι → Measure ℝ) :
    ∃ S : Set (ι → ℝ), IsClosed S ∧ IsChain (· ≤ ·) S ∧ (comonotoneLaw μ) Sᶜ = 0 := by
  let Q : ℝ → ι → ℝ := fun t i ↦ (μ i).quantile t
  have hchain : IsChain (· ≤ ·) (Q '' Ioo 0 1) := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩ _
    rcases le_total t s with h | h
    · exact Or.inl fun i ↦ (μ i).monotoneOn_quantile ht hs h
    · exact Or.inr fun i ↦ (μ i).monotoneOn_quantile hs ht h
  refine ⟨closure (Q '' Ioo 0 1), isClosed_closure, hchain.closure, ?_⟩
  rw [comonotoneLaw_def, Measure.map_apply (by fun_prop) isClosed_closure.measurableSet.compl,
    Measure.restrict_apply (isClosed_closure.measurableSet.compl.preimage (by fun_prop))]
  apply measure_mono_null (t := ∅) ?_ measure_empty
  rintro t ⟨ht, ht01⟩
  exact ht (subset_closure (mem_image_of_mem Q ht01))

variable [Fintype ι] [Nonempty ι]

/-- A law attaining the upper Fréchet-Hoeffding bound everywhere is the comonotone law of its
own margins. -/
theorem _root_.MeasureTheory.Measure.eq_comonotoneLaw_of_measureReal_Iic_eq_inf'
    (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν]
    (hν : ∀ x, ν.real (Iic x) =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ cdf (ν.map fun y ↦ y i) (x i)) :
    ν = comonotoneLaw (fun i ↦ ν.map fun y ↦ y i) := by
  refine Measure.ext_pi_of_Iic fun x ↦ (measureReal_eq_measureReal_iff).1 ?_
  rw [hν, measureReal_comonotoneLaw_Iic]

/-- A probability law carried by a coordinatewise chain attains the upper Fréchet-Hoeffding
bound at every point. No measurability of the carrying set is required. -/
theorem _root_.MeasureTheory.Measure.measureReal_Iic_eq_inf'_cdf_map_of_isChain
    (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] {S : Set (ι → ℝ)}
    (hS : IsChain (· ≤ ·) S) (hνS : ν Sᶜ = 0) (x : ι → ℝ) :
    ν.real (Iic x) =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ cdf (ν.map fun y ↦ y i) (x i) := by
  let A (i : ι) := S ∩ {y : ι → ℝ | y i ≤ x i}
  have hnested (i j : ι) : A i ⊆ A j ∨ A j ⊆ A i := by
    by_cases hij : A i ⊆ A j
    · exact Or.inl hij
    obtain ⟨p, hp, hpj⟩ := Set.not_subset.1 hij
    refine Or.inr fun q hq ↦ ⟨hq.1, ?_⟩
    rcases hS.total hp.1 hq.1 with h | h
    · exact False.elim (hpj ⟨hp.1, (h j).trans hq.2⟩)
    · exact (h i).trans hp.2
  obtain ⟨j, hj⟩ := Finset.univ.exists_minimalFor A Finset.univ_nonempty
  have hmin (i : ι) : A j ⊆ A i :=
    (hnested j i).elim id (fun h ↦ hj.2 (Finset.mem_univ i) h)
  have hset : Iic x ∩ S = (fun y : ι → ℝ ↦ y j) ⁻¹' Iic (x j) ∩ S := by
    ext y
    constructor
    · exact fun hy ↦ ⟨hy.1 j, hy.2⟩
    · exact fun hy ↦ ⟨fun i ↦ (hmin i ⟨hy.2, hy.1⟩).2, hy.2⟩
  have heq : ν.real (Iic x) = cdf (ν.map fun y ↦ y j) (x j) := by
    rw [Measure.cdf_map ν _ (measurable_pi_apply j).aemeasurable, measureReal_def,
      measureReal_def, ← measure_inter_conull hνS, hset, measure_inter_conull hνS]
  exact le_antisymm
    (Finset.le_inf' _ _ fun i _ ↦ ν.measureReal_Iic_le_cdf_map x i)
    (heq ▸ Finset.inf'_le _ (Finset.mem_univ j))

/-- **Comonotonicity.** For a nonempty finite real random vector, attaining the upper
Fréchet-Hoeffding bound everywhere, being the comonotone law of its own margins, and being
carried by a coordinatewise chain are equivalent. -/
theorem _root_.MeasureTheory.Measure.comonotone_tfae
    (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] :
    List.TFAE [
      ∀ x, ν.real (Iic x) =
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ cdf (ν.map fun y ↦ y i) (x i),
      ν = comonotoneLaw (fun i ↦ ν.map fun y ↦ y i),
      ∃ S : Set (ι → ℝ), IsChain (· ≤ ·) S ∧ ν Sᶜ = 0] := by
  tfae_have 1 → 2 := ν.eq_comonotoneLaw_of_measureReal_Iic_eq_inf'
  tfae_have 2 → 3 := by
    intro hν
    obtain ⟨S, _, hS, hnull⟩ := exists_isClosed_isChain_comonotoneLaw (fun i ↦ ν.map fun y ↦ y i)
    exact ⟨S, hS, hν ▸ hnull⟩
  tfae_have 3 → 1 := by
    rintro ⟨S, hS, hnull⟩ x
    exact ν.measureReal_Iic_eq_inf'_cdf_map_of_isChain hS hnull x
  tfae_finish

end TauCeti
