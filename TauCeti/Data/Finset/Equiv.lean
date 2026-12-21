/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Set.Finite.Basic

/-!
# Equivalences of finite subsets

Relabelling indices transports complements and the range of a family restricted to a finset.

Two ordered pairs of finite subsets with equal individual and intersection cardinalities
lie in the same permutation orbit. This gives the
pair transitivity used to show that intersection counts of fixed-cardinality subsets
depend only on the size of their intersection.
-/

public section

/-- Relabelling a finset transports its complement by the same equivalence. -/
theorem Equiv.compl_finsetCongr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (s : Finset α) :
    (e.finsetCongr s)ᶜ = (sᶜ).map e.toEmbedding := by
  ext
  simp

namespace Finset

/-- Restricting a family to a relabelled finset gives the range of the reindexed family
on the original finset. -/
theorem image_coe_map {α β γ : Type*} (s : Finset α) (e : α ↪ β) (f : β → γ) :
    f '' (s.map e : Set β) = Set.range ((f ∘ e) ∘ (Subtype.val : ↥s → α)) := by
  rw [coe_map, ← Set.image_comp, Set.range_comp, Subtype.range_coe]

/-- A finite type is equivalent to its image under an embedding. -/
noncomputable def equivMapUniv {α β : Type*} [Fintype α] (a : α ↪ β) :
    α ≃ (Finset.univ.map a : Finset β) :=
  (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans (Finset.univ.equivMap a)

@[simp]
theorem equivMapUniv_val {α β : Type*} [Fintype α] (a : α ↪ β) (i : α) :
    (equivMapUniv a i).val = a i := by
  simp [equivMapUniv]

/-- Enumerate a nonempty finset by a positive finite ordinal. -/
noncomputable def embeddingOfNonempty {α : Type*} (s : Finset α) (hne : s.Nonempty) :
    Σ k : ℕ, {a : Fin (k + 1) ↪ α // Finset.univ.map a = s} :=
  let h := Nat.exists_eq_succ_of_ne_zero hne.card_ne_zero
  let he := Function.Embedding.exists_of_card_eq_finset ((Fintype.card_fin _).trans
    h.choose_spec.symm)
  ⟨h.choose, he.choose, he.choose_spec⟩

variable {α : Type*} [DecidableEq α]

/-- Pairs of subsets with the same cardinalities and intersection cardinality are carried
to one another by a permutation of the ground type. -/
theorem exists_perm_map_eq_and_map_eq {s t s' t' : Finset α}
    (hs : #s = #s') (ht : #t = #t') (hst : #(s ∩ t) = #(s' ∩ t')) :
    ∃ σ : Equiv.Perm α, s.map σ.toEmbedding = s' ∧ t.map σ.toEmbedding = t' := by
  -- Match the four membership fibers by cardinality, glue with ofFiberEquiv,
  -- then extend the resulting equivalence of unions to the ground type with extendSubtype.
  classical
  let f (u v : Finset α) (a : ↥(u ∪ v)) := (decide (a.val ∈ u), decide (a.val ∈ v))
  have hf (u v : Finset α) (b : Bool × Bool) :
      Fintype.card {a // f u v a = b} = #((u ∪ v).filter fun a ↦
        (decide (a ∈ u), decide (a ∈ v)) = b) := by
    dsimp only [f]
    rw [Fintype.card_subtype, univ_eq_attach,
      filter_attach (fun a ↦ (decide (a ∈ u), decide (a ∈ v)) = b), card_map, card_attach]
  have hfilter (u v : Finset α) (b : Bool × Bool) :
      ((u ∪ v).filter fun a ↦ (decide (a ∈ u), decide (a ∈ v)) = b) =
        match b with
        | (false, false) => ∅
        | (false, true) => v \ u
        | (true, false) => u \ v
        | (true, true) => u ∩ v := by
    rcases b with ⟨b, c⟩
    cases b <;> cases c <;> ext a <;> simp <;> tauto
  have hsd : #(s \ t) = #(s' \ t') := by
    have := card_sdiff_add_card_inter s t
    have := card_sdiff_add_card_inter s' t'
    omega
  have htd : #(t \ s) = #(t' \ s') := by
    have := card_sdiff_add_card_inter t s
    have := card_sdiff_add_card_inter t' s'
    rw [inter_comm t s, inter_comm t' s'] at *
    omega
  have hc (b : Bool × Bool) :
      Fintype.card {a // f s t a = b} = Fintype.card {a // f s' t' a = b} := by
    rw [hf, hf, hfilter, hfilter]
    rcases b with ⟨b, c⟩
    cases b <;> cases c
    · rfl
    · exact htd
    · exact hsd
    · exact hst
  let e := Equiv.ofFiberEquiv fun b ↦ Fintype.equivOfCardEq (hc b)
  let σ := e.extendSubtype
  have he (a : ↥(s ∪ t)) : f s' t' (e a) = f s t a := Equiv.ofFiberEquiv_map _ a
  have hm (a : ↥(s ∪ t)) : (σ a ∈ s' ↔ a.val ∈ s) ∧ (σ a ∈ t' ↔ a.val ∈ t) := by
    rw [Equiv.extendSubtype_apply_of_mem e a.val a.property]
    exact ⟨decide_eq_decide.mp (congrArg Prod.fst (he a)),
      decide_eq_decide.mp (congrArg Prod.snd (he a))⟩
  refine ⟨σ, eq_of_subset_of_card_le ?_ (by simp [hs]),
    eq_of_subset_of_card_le ?_ (by simp [ht])⟩
  · rintro _ hb
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
    exact (hm ⟨a, mem_union_left _ ha⟩).1.mpr ha
  · rintro _ hb
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
    exact (hm ⟨a, mem_union_right _ ha⟩).2.mpr ha

end Finset
