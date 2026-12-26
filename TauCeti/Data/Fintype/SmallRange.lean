/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic

/-!
# Counting functions with small range

A function into a nonempty finite type `β` visiting at most `r` values factors through `Fin r`.
Counting the two maps in this factorization bounds the number of such functions by
`|β|^r * r^|α|`. This deliberately coarse bound controls sums over matrix trace words with fewer
than the leading number of vertices.

A finer count remembers how many values are repeated. If the values of `f` on a finset `T` number at
most `|T| - k`, then some `k` elements of `T` take values already taken on the rest of `T`. Choosing
these `k` elements and, for each, an element of the rest with the same value bounds the number of
such functions by a binomial coefficient, a power of `|T| - k` and the number of functions on the
remaining elements.

## Main results

* `TauCeti.card_filter_card_image_le`: at most `|β|^r * r^|α|` functions `α → β` visit at most `r`
  values.
* `TauCeti.card_filter_card_image_union_le`: at most `|β|^r * r^(|ι₁| + |ι₂|)` pairs `(ι₁ → β) ×
  (ι₂ → β)` have combined range of size at most `r`.
* `TauCeti.card_filter_image_subset_image_le`: for disjoint `U` and `R`, at most
  `|R|^|U| * |β|^(|α| - |U|)` functions `α → β` take on `U` only values that they also take on `R`.
* `TauCeti.card_filter_card_image_add_le`: at most
  `(|T| choose k) * (|T| - k)^k * |β|^(|α| - k)` functions `α → β` take at most `|T| - k` values
  on `T`.
-/

public section

namespace TauCeti

open Finset

/-- There are at most `|β|^r * r^|α|` functions from `α` to a nonempty finite type `β` that
visit at most `r` values. The domain and `r` may be empty or zero. -/
theorem card_filter_card_image_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    [DecidableEq α] [DecidableEq β] (r : ℕ) :
    #{f : α → β | #(univ.image f) ≤ r} ≤ Fintype.card β ^ r * r ^ Fintype.card α := by
  classical
  have hsurj : Set.SurjOn (fun p : (Fin r → β) × (α → Fin r) ↦ p.1 ∘ p.2)
      (↑(univ : Finset ((Fin r → β) × (α → Fin r))))
      (↑({f : α → β | #(univ.image f) ≤ r} : Finset (α → β))) := by
    intro f hf
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := ↥(univ.image f)) (β := Fin r) (by
        rw [Fintype.card_coe, Fintype.card_fin]
        exact (mem_filter.mp hf).2)
    let g : α → Fin r := fun a ↦ e ⟨f a, mem_image_of_mem f (mem_univ a)⟩
    let h : Fin r → β := Function.extend e Subtype.val (fun _ ↦ Classical.choice ‹Nonempty β›)
    refine ⟨(h, g), mem_univ _, ?_⟩
    funext a
    simpa only [h, g, Function.comp_apply] using
      e.injective.extend_apply Subtype.val (fun _ ↦ Classical.choice ‹Nonempty β›)
        ⟨f a, mem_image_of_mem f (mem_univ a)⟩
  simpa using card_le_card_of_surjOn _ hsurj

/-- At most `|β|^r * r^(|ι₁| + |ι₂|)` pairs of functions from `ι₁` and `ι₂` into a nonempty
finite type `β` have combined range of size at most `r`. Either domain or `r` may be empty or
zero. -/
theorem card_filter_card_image_union_le {ι₁ ι₂ β : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype β] [Nonempty β] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq β] (r : ℕ) :
    #{p : (ι₁ → β) × (ι₂ → β) | #(univ.image p.1 ∪ univ.image p.2) ≤ r} ≤
      Fintype.card β ^ r * r ^ (Fintype.card ι₁ + Fintype.card ι₂) := by
  let e := (Equiv.sumArrowEquivProdArrow ι₁ ι₂ β).symm
  have himage (p : (ι₁ → β) × (ι₂ → β)) :
      univ.image (e p) = univ.image p.1 ∪ univ.image p.2 := by
    rcases p with ⟨f, g⟩
    ext x
    simp [e, Sum.exists]
  have hinj : #(filter (fun p : (ι₁ → β) × (ι₂ → β) ↦ #(univ.image p.1 ∪ univ.image p.2) ≤ r)
      univ) ≤ #{f : ι₁ ⊕ ι₂ → β | #(univ.image f) ≤ r} :=
    card_le_card_of_injOn e (fun p hp ↦ by
      rw [mem_coe, mem_filter] at hp ⊢
      exact ⟨mem_univ _, (himage p).symm ▸ hp.2⟩) e.injective.injOn
  simpa only [Fintype.card_sum] using hinj.trans (card_filter_card_image_le r)

/-- For disjoint finsets `U` and `R`, at most `|R|^|U| * |β|^(|α| - |U|)` functions `α → β` take on
`U` only values that they also take on `R`. -/
theorem card_filter_image_subset_image_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {U R : Finset α} (h : Disjoint U R) :
    #{f : α → β | U.image f ⊆ R.image f} ≤
      #R ^ #U * Fintype.card β ^ (Fintype.card α - #U) := by
  -- Such a function is recovered from its restriction to `Uᶜ` and, for each element of `U`, an
  -- element of `R` with the same value.
  let F (p : (U → R) × (↥Uᶜ → β)) (a : α) : β :=
    if ha : a ∈ U then
      p.2 ⟨p.1 ⟨a, ha⟩, mem_compl.2 (disjoint_right.1 h (p.1 ⟨a, ha⟩).property)⟩
    else p.2 ⟨a, mem_compl.2 ha⟩
  have hsurj : Set.SurjOn F (↑(univ : Finset ((U → R) × (↥Uᶜ → β))))
      (↑({f : α → β | U.image f ⊆ R.image f} : Finset (α → β))) := by
    intro f hf
    choose g hg hfg using fun u (hu : u ∈ U) ↦
      mem_image.1 ((mem_filter.1 hf).2 (mem_image_of_mem f hu))
    refine ⟨(fun u ↦ ⟨g u u.property, hg u u.property⟩, fun a ↦ f a), mem_univ _, ?_⟩
    funext a
    by_cases ha : a ∈ U <;> simp [F, ha, hfg]
  refine (card_le_card_of_surjOn F hsurj).trans_eq ?_
  simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, card_compl]

/-- At most `(|T| choose k) * (|T| - k)^k * |β|^(|α| - k)` functions `α → β` take at most
`|T| - k` values on the finset `T`: some `k` elements of `T` repeat values taken on the rest
of `T`. -/
theorem card_filter_card_image_add_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (T : Finset α) (k : ℕ) :
    #{f : α → β | #(T.image f) + k ≤ #T} ≤
      (#T).choose k * ((#T - k) ^ k * Fintype.card β ^ (Fintype.card α - k)) := by
  have hsub : ({f : α → β | #(T.image f) + k ≤ #T} : Finset (α → β)) ⊆
      (T.powersetCard k).biUnion fun U ↦ {f | U.image f ⊆ (T \ U).image f} := by
    intro f hf
    have hf : #(T.image f) + k ≤ #T := (mem_filter.1 hf).2
    -- `R` has one element of `T` for each value; the `k` repeating elements are taken outside `R`.
    obtain ⟨R, hRT, hinj, hR⟩ := exists_subset_injOn_image_eq_of_surjOn (f := f) T (T.image f)
      (by simpa using Set.surjOn_image f (T : Set α))
    have hRcard : #R = #(T.image f) := by rw [← hR, card_image_of_injOn hinj]
    obtain ⟨U, hU, hUcard⟩ := exists_subset_card_eq (s := T \ R) (n := k) (by
      rw [card_sdiff_of_subset hRT]; omega)
    have hUT : U ⊆ T := hU.trans sdiff_subset
    refine mem_biUnion.2 ⟨U, mem_powersetCard.2 ⟨hUT, hUcard⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    calc U.image f ⊆ T.image f := image_subset_image hUT
      _ = R.image f := hR.symm
      _ ⊆ (T \ U).image f := image_subset_image
        (subset_sdiff.2 ⟨hRT, (disjoint_sdiff.mono_right hU)⟩)
  refine (card_le_card hsub).trans ?_
  rw [← card_powersetCard]
  refine card_biUnion_le_card_mul _ _ _ fun U hU ↦ ?_
  obtain ⟨hUT, rfl⟩ := mem_powersetCard.1 hU
  rw [← card_sdiff_of_subset hUT]
  exact card_filter_image_subset_image_le disjoint_sdiff

end TauCeti
