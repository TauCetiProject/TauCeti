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

For `s ⊆ t ⊆ u`, the difference `u \ s` is the disjoint union of `u \ t` and `t \ s`
(`Equiv.Finset.sdiffSum`).

On a finite type with decidable equality, finite subsets correspond to Boolean functions via
complemented membership (`Equiv.finsetEquivNotMemBool`).

The elements of a finset can be numbered by some `Fin m`, with maps defined on the whole types
(`Finset.exists_fin_leftInvOn`).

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

namespace Equiv

variable {α : Type*} [DecidableEq α] {s t u : Finset α}

/-- For `s ⊆ t ⊆ u`, the elements of `u \ s` are those of `u \ t` together with those of
`t \ s`. -/
@[expose] def Finset.sdiffSum (hst : s ⊆ t) (htu : t ⊆ u) : ↥(u \ t) ⊕ ↥(t \ s) ≃ ↥(u \ s) :=
  (Equiv.Finset.union _ _ (disjoint_sdiff_self_left.mono_right Finset.sdiff_subset)).trans
    (Finset.equivOfEq (Finset.sdiff_union_sdiff_cancel htu hst))

/-- On `u \ t`, the equivalence `Equiv.Finset.sdiffSum` is the inclusion into `u \ s`. -/
@[simp]
theorem Finset.sdiffSum_inl (hst : s ⊆ t) (htu : t ⊆ u) (x : ↥(u \ t)) :
    Finset.sdiffSum hst htu (.inl x) =
      ⟨x, Finset.sdiff_subset_sdiff subset_rfl hst x.property⟩ :=
  rfl

/-- On `t \ s`, the equivalence `Equiv.Finset.sdiffSum` is the inclusion into `u \ s`. -/
@[simp]
theorem Finset.sdiffSum_inr (hst : s ⊆ t) (htu : t ⊆ u) (x : ↥(t \ s)) :
    Finset.sdiffSum hst htu (.inr x) =
      ⟨x, Finset.sdiff_subset_sdiff htu subset_rfl x.property⟩ :=
  rfl

/-- The inverse of `Equiv.Finset.sdiffSum` sends an element of `t` to the summand `t \ s`. -/
@[simp]
theorem Finset.sdiffSum_symm_apply_of_mem (hst : s ⊆ t) (htu : t ⊆ u) {x : ↥(u \ s)}
    (hx : x.val ∈ t) :
    (Finset.sdiffSum hst htu).symm x =
      .inr ⟨x, Finset.mem_sdiff.2 ⟨hx, (Finset.mem_sdiff.1 x.property).2⟩⟩ := by
  simp [Equiv.symm_apply_eq]

/-- The inverse of `Equiv.Finset.sdiffSum` sends an element outside `t` to the summand
`u \ t`. -/
@[simp]
theorem Finset.sdiffSum_symm_apply_of_notMem (hst : s ⊆ t) (htu : t ⊆ u) {x : ↥(u \ s)}
    (hx : x.val ∉ t) :
    (Finset.sdiffSum hst htu).symm x =
      .inl ⟨x, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 x.property).1, hx⟩⟩ := by
  simp [Equiv.symm_apply_eq]

/-- Finite subsets of a finite type `α` correspond to Boolean functions `α → Bool` via
complemented membership: `S ↦ fun a => decide (a ∉ S)`. -/
def finsetEquivNotMemBool {α : Type*} [Fintype α] [DecidableEq α] :
    Finset α ≃ (α → Bool) where
  toFun S a := decide (a ∉ S)
  invFun σ := Finset.univ.filter fun a => !σ a
  left_inv S := by ext a; simp
  right_inv σ := funext fun a => by cases h : σ a <;> simp [h]

@[simp]
theorem finsetEquivNotMemBool_apply {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (a : α) :
    finsetEquivNotMemBool S a = decide (a ∉ S) := (rfl)

@[simp]
theorem mem_finsetEquivNotMemBool_symm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α → Bool) (a : α) :
    a ∈ finsetEquivNotMemBool.symm σ ↔ σ a = false := by
  simp [finsetEquivNotMemBool]

end Equiv

namespace Finset

/-- Restricting a family to a relabelled finset gives the range of the reindexed family
on the original finset. -/
theorem image_coe_map {α β γ : Type*} (s : Finset α) (e : α ↪ β) (f : β → γ) :
    f '' (s.map e : Set β) = Set.range ((f ∘ e) ∘ (Subtype.val : ↥s → α)) := by
  rw [coe_map, ← Set.image_comp, Set.range_comp, Subtype.range_coe]

/-- Enumerate a nonempty finset by a positive finite ordinal. -/
noncomputable def embeddingOfNonempty {α : Type*} (s : Finset α) (hne : s.Nonempty) :
    Σ k : ℕ, {a : Fin (k + 1) ↪ α // Finset.univ.map a = s} :=
  let h := Nat.exists_eq_succ_of_ne_zero hne.card_ne_zero
  let he := Function.Embedding.exists_of_card_eq_finset ((Fintype.card_fin _).trans
    h.choose_spec.symm)
  ⟨h.choose, he.choose, he.choose_spec⟩

/-- The elements of a finset `s` can be numbered by some `Fin m`: there are maps `g : α → Fin m` and
`h : Fin m → α`, defined on the whole types, such that `h (g a) = a` for every `a ∈ s`. -/
theorem exists_fin_leftInvOn {α : Type*} (s : Finset α) :
    ∃ (m : ℕ) (g : α → Fin m) (h : Fin m → α), Set.LeftInvOn h g s := by
  classical
  rcases isEmpty_or_nonempty α with _ | ⟨⟨a₀⟩⟩
  · exact ⟨0, isEmptyElim, Fin.elim0, fun a ↦ isEmptyElim a⟩
  · let e := (insert a₀ s).equivFin
    refine ⟨_, fun a ↦ e (if ha : a ∈ insert a₀ s then ⟨a, ha⟩ else ⟨a₀, by simp⟩),
      fun i ↦ e.symm i, fun a ha ↦ ?_⟩
    simp [mem_coe.1 ha]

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
