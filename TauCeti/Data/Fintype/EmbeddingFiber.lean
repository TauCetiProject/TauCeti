/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Set.PowersetCard
import TauCeti.Data.Set.PowersetCard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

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

open Finset in
/-- Splitting an injective `(k + 1)`-tuple of labels into its first label and an injective
`k`-tuple avoiding it: the tuples whose `p`th label satisfies `P p` are counted by first choosing
the last `k` labels and then the first one outside their range. -/
theorem card_filter_embedding_fin_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (P : Fin (k + 1) → ι → Prop) [∀ p, DecidablePred (P p)] :
    #{a : Fin (k + 1) ↪ ι | ∀ p, P p (a p)} =
      ∑ e : Fin k ↪ ι, if ∀ q : Fin k, P q.succ (e q) then
        #{i : {i // i ∉ Set.range e} | P 0 i} else 0 := by
  classical
  rw [card_filter, ← (Equiv.embeddingFinSucc k ι).symm.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases h : ∀ q : Fin k, P q.succ (e q)
  · simp only [h, implies_true, ↓reduceIte, card_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.coe_embeddingFinSucc_symm, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, h, implies_true, and_true]
  · simp only [h, ↓reduceIte]
    refine sum_eq_zero fun i _ ↦ ?_
    simp only [Equiv.coe_embeddingFinSucc_symm, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, h, and_false, ↓reduceIte]

open Finset Function in
/-- For pairwise disjoint windows, an injective tuple `e` whose `q`th point lies in `B (c q)`
uses exactly the labels assigned to `j` among those with their point in `B j`; the labels outside
its range with their point in `B j` are the others. -/
private theorem card_filter_notMem_range_of_forall_mem {ι S κ : Type*} [Fintype ι]
    [DecidableEq ι] {B : κ → Set S}
    [∀ j, DecidablePred (· ∈ B j)] (hB : Pairwise (Disjoint on B)) (x : ι → S) {k : ℕ}
    {c : Fin k → κ} [DecidableEq κ] (e : Fin k ↪ ι) (he : ∀ q, x (e q) ∈ B (c q)) (j : κ) :
    #{i : {i // i ∉ Set.range e} | x i ∈ B j} = #{i | x i ∈ B j} - #{q | c q = j} := by
  classical
  have hused : #{i | x i ∈ B j ∧ i ∈ Set.range e} = #{q | c q = j} := by
    rw [← card_map e]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Set.mem_range]
    constructor
    · rintro ⟨hq, ⟨q, rfl⟩⟩
      refine ⟨q, ?_, rfl⟩
      by_contra hne
      exact Set.disjoint_left.1 (hB hne) (he q) hq
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq ▸ he q, ⟨q, rfl⟩⟩
  have hfree : #{i : {i // i ∉ Set.range e} | x i ∈ B j} =
      #{i | x i ∈ B j ∧ i ∉ Set.range e} := by
    rw [← card_map (Embedding.subtype _)]
    congr 1
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, Embedding.subtype_apply,
      Subtype.exists, exists_and_right, exists_eq_right]
    tauto
  have htot := card_filter_add_card_filter_not (s := ({i | x i ∈ B j} : Finset ι))
    (· ∈ Set.range e)
  simp only [filter_filter] at htot
  rw [hfree, ← htot, hused, Nat.add_sub_cancel_left]

open Finset Function in
/-- For pairwise disjoint windows `B j`, the injective `k`-tuples of labels `a` whose `p`th point
`x (a p)` lies in the window `B (c p)` number `∏ⱼ Nⱼ (Nⱼ - 1) ⋯ (Nⱼ - kⱼ + 1)`, where
`Nⱼ = #{i | x i ∈ B j}` and `kⱼ = #{p | c p = j}`. -/
theorem card_filter_embedding_forall_mem_eq_prod_descFactorial {ι S κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {B : κ → Set S}
    [∀ j, DecidablePred (· ∈ B j)] (hB : Pairwise (Disjoint on B)) (x : ι → S) {k : ℕ}
    (c : Fin k → κ) :
    #{a : Fin k ↪ ι | ∀ p, x (a p) ∈ B (c p)} =
      ∏ j, Nat.descFactorial #{i | x i ∈ B j} #{p | c p = j} := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    -- Choose the last `k` labels, then the first one among the free labels in `B (c 0)`.
    rw [card_filter_embedding_fin_succ fun p i ↦ x i ∈ B (c p),
      sum_congr rfl fun e _ ↦ ite_congr rfl
        (card_filter_notMem_range_of_forall_mem hB x e · (c 0)) fun _ ↦ rfl,
      sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, ih fun q ↦ c q.succ]
    -- Assigning the index `0` to `c 0` adds one factor to the falling factorial of that window.
    have hfac (j : κ) : Nat.descFactorial #{i | x i ∈ B j} #{p | c p = j} =
        Nat.descFactorial #{i | x i ∈ B j} #{q : Fin k | c q.succ = j} *
          if c 0 = j then #{i | x i ∈ B j} - #{q : Fin k | c q.succ = j} else 1 := by
      rw [Fin.card_filter_univ_succ]
      split_ifs <;> simp [Nat.descFactorial_succ, mul_comm]
    simp_rw [hfac, prod_mul_distrib, prod_ite_eq]
    simp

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

namespace Function.Embedding

/-- An injective map `a` from a finite type `α` to a finite type `ι` extends to a bijection
`α ⊕ Fin (card ι - card α) ≃ ι` that agrees with `a` on the left summand. -/
theorem exists_equiv_sum_apply_inl {α ι : Type*} [Fintype α] [Fintype ι] (a : α ↪ ι) :
    ∃ e : α ⊕ Fin (Fintype.card ι - Fintype.card α) ≃ ι, ∀ p, e (Sum.inl p) = a p := by
  classical
  have hc : Fintype.card {i // i ∉ Set.range a} = Fintype.card ι - Fintype.card α := by
    rw [Fintype.card_subtype_compl, Set.card_range_of_injective a.injective]
  exact ⟨(Equiv.sumCongr (Equiv.ofInjective a a.injective)
    (Fintype.equivFinOfCardEq hc).symm).trans (Equiv.sumCompl (· ∈ Set.range a)), fun p ↦ by simp⟩

end Function.Embedding
