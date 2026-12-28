/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.MeasureTheory.Constructions.Setoid.Exchangeable
public import TauCeti.Order.Setoid.Partition.Sizes
import TauCeti.Combinatorics.Enumerative.Bell.Setoid

/-!
# An exchangeable partition law without an exchangeable extension

The uniform law on the partitions of four labels into two pairs is exchangeable
(`TauCeti.Examples.isPartitionExchangeable_uniformOn_twoPairs`). It is not the restriction of an
exchangeable measure on the partitions of five labels
(`TauCeti.Examples.not_exists_isPartitionExchangeable_map_comap_castSucc`), and hence not of one on
the partitions of `ℕ` (`TauCeti.Examples.not_exists_isPartitionExchangeable_map_comap_val`).

Under an exchangeable extension to five labels, deleting any one of the labels would almost surely
leave two pairs. No partition of five labels has this property. Fix a label `a`. If its block has
another member, deleting that member forces the block to have size three; if there is a label
outside the block, deleting it forces the block to have size two. So the block of `a` is `{a}` or
everything, and neither leaves a pair containing `a`.

So symmetric weights on the partitions of `Fin n` need not come from symmetric consistent weights on
the partitions of all initial segments.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Examples

/-- The partitions of four labels into two pairs. -/
def twoPairs : Set (Setoid (Fin 4)) :=
  {p | p.sizes = {2, 2}}

/-- A partition of four labels lies in `twoPairs` when its block sizes are `2` and `2`. -/
theorem mem_twoPairs {p : Setoid (Fin 4)} : p ∈ twoPairs ↔ p.sizes = {2, 2} := Iff.rfl

/-- There is a partition of four labels into two pairs. -/
theorem nonempty_twoPairs : twoPairs.Nonempty :=
  Setoid.exists_sizes_eq_iff.2 (by simp)

/-- The uniform law on the partitions of four labels into two pairs is exchangeable. -/
theorem isPartitionExchangeable_uniformOn_twoPairs :
    (uniformOn twoPairs).IsPartitionExchangeable := by
  refine Measure.isPartitionExchangeable_iff_measure_singleton.2 fun p σ => ?_
  have h (q : Setoid (Fin 4)) [Decidable (q ∈ twoPairs)] : uniformOn twoPairs {q} =
      (Measure.count twoPairs)⁻¹ * if q ∈ twoPairs then 1 else 0 := by
    rw [uniformOn, cond_apply (Set.toFinite _).measurableSet]
    split_ifs with hq
    · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hq), Measure.count_singleton]
    · rw [Set.inter_singleton_eq_empty.2 hq, measure_empty]
  classical
  simp only [h, mem_twoPairs, Setoid.sizes_comap_perm]

/-- No partition of five labels leaves two pairs whichever label is deleted. -/
theorem exists_comap_succAbove_notMem_twoPairs (q : Setoid (Fin 5)) :
    ∃ i : Fin 5, q.comap i.succAbove ∉ twoPairs := by
  classical
  by_contra! h
  -- After deleting the label `j + 1`, the block of the label `0` has two elements.
  have hcard (j : Fin 4) :
      (Finset.univ.filter fun b => decide (q 0 (j.succ.succAbove b)) = true).card = 2 := by
    have hmem := (Setoid.mem_sizes_iff (q.comap j.succ.succAbove)).2 ⟨0, rfl⟩
    rw [mem_twoPairs.1 (h j.succ)] at hmem
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, Setoid.comap_rel] using hmem
  -- This is a condition on the block of `0`, a subset of the five labels.
  have key : ∀ r : Fin 5 → Bool, r 0 = true →
      ¬ ∀ j : Fin 4, (Finset.univ.filter fun b => r (j.succ.succAbove b) = true).card = 2 := by
    decide
  exact key (fun x => decide (q 0 x)) (by simp) hcard

/-- The uniform law on the partitions of four labels into two pairs is not the restriction of an
exchangeable measure on the partitions of five labels. -/
theorem not_exists_isPartitionExchangeable_map_comap_castSucc :
    ¬ ∃ ν : Measure (Setoid (Fin 5)), ν.IsPartitionExchangeable ∧
      ν.map (Setoid.comap Fin.castSucc) = uniformOn twoPairs := by
  rintro ⟨ν, hν, hmap⟩
  have := isProbabilityMeasure_uniformOn twoPairs.toFinite nonempty_twoPairs
  -- By exchangeability, deleting any label leaves two pairs almost surely.
  have hae : ∀ᵐ q ∂ν, ∀ i : Fin 5, q.comap i.succAbove ∈ twoPairs := by
    refine ae_all_iff.2 fun i => ae_of_ae_map (Setoid.measurable_comap _).aemeasurable ?_
    rw [hν.map_comap_eq_map_comap i.succAbove_right_injective (Fin.castSucc_injective 4), hmap]
    exact ae_cond_mem twoPairs.toFinite.measurableSet
  have hν0 : NeZero ν := ⟨by
    rintro rfl
    exact IsProbabilityMeasure.ne_zero (uniformOn twoPairs) (by rw [← hmap, Measure.map_zero])⟩
  obtain ⟨q, hq⟩ := hae.exists
  obtain ⟨i, hi⟩ := exists_comap_succAbove_notMem_twoPairs q
  exact hi (hq i)

/-- The uniform law on the partitions of four labels into two pairs is not the restriction of an
exchangeable measure on the partitions of `ℕ`. -/
theorem not_exists_isPartitionExchangeable_map_comap_val :
    ¬ ∃ μ : Measure (Setoid ℕ), μ.IsPartitionExchangeable ∧
      μ.map (Setoid.comap (Fin.val : Fin 4 → ℕ)) = uniformOn twoPairs := by
  rintro ⟨μ, hμ, hmap⟩
  refine not_exists_isPartitionExchangeable_map_comap_castSucc
    ⟨μ.map (Setoid.comap Fin.val), hμ.map_comap Fin.val_injective, ?_⟩
  rw [Setoid.map_comap_map_comap, ← hmap]
  exact congrArg (μ.map ∘ Setoid.comap) (funext Fin.val_castSucc)

end TauCeti.Examples
