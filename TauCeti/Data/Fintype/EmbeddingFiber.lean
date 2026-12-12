/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Set.PowersetCard
import TauCeti.Data.Set.PowersetCard
import TauCeti.Data.Fintype.Card.Embedding
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Embeddings with a prescribed image of a finite subset

Fix two subsets of cardinality `r` in finite types. There are at most
`r! * |β|^(|α| - r)` embeddings from `α` to `β` taking the first subset onto the second.
This separates the choices on a prescribed subset from the unconstrained remaining vertices,
as needed when bounding the number of copies affected by a hyperedge edit.

When the source is `Fin r` itself, `Set.powersetCard.card_filter_ofFinEmb_eq` counts the `r!`
injective `r`-tuples in a finite type with a prescribed unordered image `t`, and
`Finset.card_filter_ofFinEmb_eq_sum_factorial` decomposes any unordered predicate count on a finite
set of injective `r`-tuples by fiber multiplicity in `{1, …, r!}`.

For pairwise disjoint windows `B j` and an assignment `c` of `k` indices to them,
`TauCeti.card_filter_embedding_forall_mem_eq_prod_descFactorial` counts the injective `k`-tuples
of labels whose `p`th point lies in `B (c p)`: there are `∏ⱼ Nⱼ (Nⱼ - 1) ⋯ (Nⱼ - kⱼ + 1)` of
them, where `Nⱼ` labels have their point in `B j` and `kⱼ` indices are assigned to it. These are
the factorial count moments of a finite point configuration.
-/

public section

namespace TauCeti

/-- The embeddings taking one prescribed `r`-element subset onto another are bounded by the
`r!` bijections on those subsets and arbitrary choices on the complement. -/
theorem card_embedding_map_eq_le {α β : Type*} [Fintype α] [Fintype β] {r : ℕ}
    {s : Set.powersetCard α r} {t : Set.powersetCard β r} :
    Nat.card {f : α ↪ β // Set.powersetCard.map r f s = t} ≤
      r.factorial * Fintype.card β ^ (Fintype.card α - r) := by
  classical
  let code : {f : α ↪ β // Set.powersetCard.map r f s = t} →
      (s.val ↪ t.val) × (↥(s.valᶜ) → β) := fun f ↦
    (⟨fun a ↦ ⟨f.val a, by
        have hm : f.val a ∈ (Set.powersetCard.map r f.val s).val := by
          simp only [Set.powersetCard.val_map, Finset.mem_map]
          exact ⟨a, a.prop, rfl⟩
        simpa only [f.prop] using hm⟩,
      fun a b h ↦ Subtype.ext (f.val.injective (congrArg Subtype.val h))⟩,
      fun a ↦ f.val a)
  have hinj : Function.Injective code := by
    intro f g h
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ s.val
    · exact congrArg Subtype.val
        (congrFun (congrArg (fun p ↦ (p.1 : s.val → t.val)) h) ⟨a, ha⟩)
    · exact congrFun (congrArg Prod.snd h) ⟨a, Finset.mem_compl.mpr ha⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_embedding_eq,
    Fintype.card_fun, Fintype.card_coe, Set.powersetCard.card_eq, Finset.card_compl,
    Nat.descFactorial_self] using Nat.card_le_card_of_injective code hinj

open Finset Function in
/-- For pairwise disjoint windows `B j`, the injective `k`-tuples of labels `a` whose `p`th point
`x (a p)` lies in the window `B (c p)` number `∏ⱼ Nⱼ (Nⱼ - 1) ⋯ (Nⱼ - kⱼ + 1)`, where
`Nⱼ = #{i | x i ∈ B j}` and `kⱼ = #{p | c p = j}`. This is
`Nat.card_embedding_mem_eq_prod_descFactorial` for the cells of labels with their point in each
window, indexed by the windows. -/
theorem card_filter_embedding_forall_mem_eq_prod_descFactorial {ι S κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {B : κ → Set S}
    [∀ j, DecidablePred (· ∈ B j)] (hB : Pairwise (Disjoint on B)) (x : ι → S) {k : ℕ}
    (c : Fin k → κ) :
    #{a : Fin k ↪ ι | ∀ p, x (a p) ∈ B (c p)} =
      ∏ j, Nat.descFactorial #{i | x i ∈ B j} #{p | c p = j} := by
  classical
  -- The labels with their point in the window `B j` form pairwise disjoint cells `C j`.
  let C : κ → Finset ι := fun j ↦ {i | x i ∈ B j}
  have hC : Pairwise (Disjoint on C) := fun j j' h ↦
    disjoint_filter.2 fun _ _ hi hi' ↦ Set.disjoint_left.1 (hB h) hi hi'
  have hdisj : ((univ.image C : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint id := by
    simp only [coe_image, coe_univ, Set.image_univ]
    rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ hne
    exact hC fun h ↦ hne (h ▸ rfl)
  have hcard : Nat.card {a : Fin k ↪ ι // ∀ p, x (a p) ∈ B (c p)} =
      Nat.card {a : Fin k ↪ ι // ∀ p, a p ∈ (C ∘ c) p} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by simp [C])
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hcard,
    Nat.card_embedding_mem_eq_prod_descFactorial (C ∘ c) (fun p ↦ mem_image_of_mem C (mem_univ _))
      hdisj]
  -- Distinct windows give the same cell only when both cells are empty.
  refine prod_image' (fun j ↦ Nat.descFactorial #(C j) #{p | c p = j}) fun j _ ↦ ?_
  rcases (C j).eq_empty_or_nonempty with hj | hj
  · -- The indices assigned to the empty cell are those assigned to some window with no point.
    have hfib : occCount (C ∘ c) (C j) = ∑ j' ∈ univ with C j' = C j, #{p | c p = j'} := by
      rw [occCount_eq_card_filter, card_eq_sum_card_fiberwise (f := c)
        (t := {j' | C j' = C j}) fun p hp ↦ by simpa using hp]
      refine sum_congr rfl fun j' hj' ↦ ?_
      rw [filter_filter]
      congr 1
      exact filter_congr fun p _ ↦ ⟨And.right, fun h ↦ ⟨by simp [h, (mem_filter.1 hj').2], h⟩⟩
    rw [hfib, prod_congr rfl fun j' hj' ↦ by rw [(mem_filter.1 hj').2]]
    simp only [hj, card_empty]
    -- Both sides are `1` if no index is assigned to these windows and `0` otherwise.
    by_cases h0 : ∀ j' ∈ ({j' | C j' = ∅} : Finset κ), #{p | c p = j'} = 0
    · rw [sum_eq_zero h0, prod_eq_one fun j' hj' ↦ by rw [h0 j' hj', Nat.descFactorial_zero],
        Nat.descFactorial_zero]
    · push Not at h0
      obtain ⟨j', hj', hne⟩ := h0
      rw [prod_eq_zero hj' (Nat.descFactorial_eq_zero_iff_lt.2 (Nat.pos_of_ne_zero hne)),
        Nat.descFactorial_eq_zero_iff_lt]
      exact (Nat.pos_of_ne_zero hne).trans_le
        (single_le_sum (f := fun j' ↦ #{p | c p = j'}) (fun _ _ ↦ Nat.zero_le _) hj')
  · -- A nonempty cell determines its window.
    have hCj (j' : κ) : C j' = C j ↔ j' = j := by
      refine ⟨fun h ↦ by_contra fun hne ↦ hj.ne_empty ?_, fun h ↦ h ▸ rfl⟩
      have hd := hC hne
      rw [onFun, h] at hd
      exact disjoint_self.1 hd
    simp only [hCj, filter_eq', mem_univ, ↓reduceIte, prod_singleton, occCount_eq_card_filter,
      comp_apply]

end TauCeti

namespace Set.powersetCard

/-- Among injective `r`-tuples in a finite type, `r!` have a prescribed `r`-element subset `t` as
unordered image. -/
theorem card_filter_ofFinEmb_eq {β : Type*} [Fintype β] [DecidableEq β] {r : ℕ}
    (t : Set.powersetCard β r) :
    Finset.card (Finset.univ.filter fun x : {x : Fin r → β // Function.Injective x} ↦
      ofFinEmb r β ⟨x.val, x.property⟩ = t) = r.factorial := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← natCard_ofFinEmb_eq t]
  exact Nat.card_congr ((Equiv.subtypeInjectiveEquivEmbedding (Fin r) β).subtypeEquiv fun _ ↦
    Iff.rfl)

end Set.powersetCard

namespace Finset

/-- Partitioning a finite set `W` of injective `r`-tuples by unordered `r`-subset `ofFinEmb`
expresses the count of tuples in `W` satisfying an unordered predicate `P` as a weighted sum over
the `r!` possible positive fiber multiplicities `1, …, r!`. -/
theorem card_filter_ofFinEmb_eq_sum_factorial {β : Type*} [Fintype β] [DecidableEq β] {r : ℕ}
    (W : Finset {x : Fin r → β // Function.Injective x})
    (P : Set.powersetCard β r → Prop) [DecidablePred P] :
    (W.filter fun x ↦ P (Set.powersetCard.ofFinEmb r β ⟨x.val, x.property⟩)).card =
      ∑ k : Fin r.factorial, (k.val + 1) *
        (univ.filter fun s : Set.powersetCard β r ↦
          P s ∧ (W.filter fun x ↦ Set.powersetCard.ofFinEmb r β ⟨x.val, x.property⟩ = s).card =
            k.val + 1).card := by
  classical
  have hlhs : (W.filter fun x ↦ P (Set.powersetCard.ofFinEmb r β ⟨x.val, x.property⟩)).card =
      ∑ s : Set.powersetCard β r,
        if P s then (W.filter fun x ↦ Set.powersetCard.ofFinEmb r β ⟨x.val, x.property⟩ = s).card
        else 0 := by
    rw [← sum_filter, card_eq_sum_card_fiberwise
      (f := fun x : {x : Fin r → β // Function.Injective x} ↦
        Set.powersetCard.ofFinEmb r β ⟨x.val, x.property⟩)
      (t := univ.filter P) (fun x hx ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩)]
    refine sum_congr rfl fun s hs ↦ congrArg card (ext fun x ↦ ?_)
    simp only [mem_filter]
    exact ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩,
      fun hx ↦ ⟨⟨hx.1, hx.2 ▸ (mem_filter.1 hs).2⟩, hx.2⟩⟩
  have hrhs (k : Fin r.factorial) :
      (k.val + 1) * (univ.filter fun s : Set.powersetCard β r ↦
          P s ∧ (W.filter fun x ↦ Set.powersetCard.ofFinEmb r β ⟨x.val, x.property⟩ = s).card =
            k.val + 1).card =
        ∑ s : Set.powersetCard β r,
          if P s ∧ (W.filter fun x ↦ Set.powersetCard.ofFinEmb r β ⟨x.val, x.property⟩ = s).card =
            k.val + 1 then k.val + 1 else 0 := by
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_comm]
  rw [hlhs]
  simp_rw [hrhs]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  set ms := (W.filter fun x ↦ Set.powersetCard.ofFinEmb r β ⟨x.val, x.property⟩ = s).card
  have hms_le : ms ≤ r.factorial :=
    (card_le_card (filter_subset_filter _ (subset_univ W))).trans_eq
      (Set.powersetCard.card_filter_ofFinEmb_eq s)
  by_cases hPs : P s
  · rcases ms.eq_zero_or_pos with hm0 | hmpos
    · simp [hPs, hm0]
    · have hklt : ms - 1 < r.factorial := by omega
      let k₀ : Fin r.factorial := ⟨ms - 1, hklt⟩
      simp only [hPs, ↓reduceIte, true_and]
      rw [sum_eq_single k₀]
      · simp [k₀, Nat.sub_add_cancel hmpos]
      · intro k _ hkne
        simp only [ite_eq_right_iff]
        intro hmk
        exact absurd (Fin.ext (by dsimp [k₀]; omega)) hkne
      · intro hk
        exact absurd (mem_univ k₀) hk
  · simp [hPs]

end Finset
