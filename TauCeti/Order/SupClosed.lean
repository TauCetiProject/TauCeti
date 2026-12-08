/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SupClosed
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Lattice.Prod
import Mathlib.Order.CompleteLattice.Finset

/-!
# Finite and disjoint joins of intersection-stable families

Finite joins of an inf-closed family are inf-closed, as are countable disjoint joins in a
frame. A property satisfying binary Mayer–Vietoris gluing extends from an inf-closed family
to its finite joins, provided it also holds at bottom. In a frame, a property that holds at bottom
and passes to joins of two disjoint elements and to joins of monotone families holds at the join of
every pairwise disjoint family on which it holds. Adjoining `⊥` to a family whose meets lie in
it whenever they are not `⊥` gives an inf-closed family (`TauCeti.infClosed_insert_bot`). These
are the lattice ingredients of Mayer–Vietoris induction on open sets.
-/

public section

namespace TauCeti

/-- Adjoining `⊥` to a family whose binary meets lie in it whenever they are not `⊥` gives a
family closed under all binary meets. -/
theorem infClosed_insert_bot {α : Type*} [SemilatticeInf α] [OrderBot α] {s : Set α}
    (h : ∀ a ∈ s, ∀ b ∈ s, a ⊓ b ≠ ⊥ → a ⊓ b ∈ s) : InfClosed (insert ⊥ s) := by
  rintro a ha b hb
  by_cases hab : a ⊓ b = ⊥
  · rw [hab]
    exact Set.mem_insert ⊥ s
  rcases ha with rfl | ha
  · simp at hab
  rcases hb with rfl | hb
  · simp at hab
  exact Set.mem_insert_of_mem _ (h a ha b hb hab)

/-- If `𝓡` is closed under the joins `V ⊔ W` for which `V ⊓ W` is in `𝓡`, and contains a set `𝓥`
closed under meets, then it contains the finite nonempty joins of elements of `𝓥`. -/
lemma finset_sup_mem_of_inf_closed {α : Type*} [DistribLattice α] [OrderBot α] {𝓡 𝓥 : Set α}
    (h𝓡 : ∀ V ∈ 𝓡, ∀ W ∈ 𝓡, V ⊓ W ∈ 𝓡 → V ⊔ W ∈ 𝓡) (h𝓥 : 𝓥 ⊆ 𝓡)
    (hinf : ∀ V ∈ 𝓥, ∀ W ∈ 𝓥, V ⊓ W ∈ 𝓥) {ι : Type*} {S : Finset ι} (hS : S.Nonempty) :
    ∀ V : ι → α, (∀ j ∈ S, V j ∈ 𝓥) → S.sup V ∈ 𝓡 := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro V hV
    simpa using h𝓥 (hV a (by simp))
  | cons a S ha _ ih =>
    intro V hV
    rw [Finset.sup_cons]
    refine h𝓡 _ (h𝓥 (hV a (by simp))) _ (ih V fun j hj ↦ hV j (by simp [hj])) ?_
    rw [Finset.sup_inf_distrib_left]
    exact ih _ fun j hj ↦ hinf _ (hV a (by simp)) _ (hV j (by simp [hj]))

/-- A property holding at bottom and on an inf-closed family, and preserved by binary joins
when it holds on the intersection, holds on every finite join of members of that family. -/
theorem finset_sup_of_inf_closed {α : Type*} [DistribLattice α] [OrderBot α]
    (P : α → Prop) {B : Set α} (hB_inf : InfClosed B) (hbot : P ⊥)
    (hbase : ∀ U ∈ B, P U)
    (hsup : ∀ U V, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (s : Finset α) (hs : ∀ V ∈ s, V ∈ B) : P (s.sup id) := by
  obtain rfl | hne := s.eq_empty_or_nonempty
  · simpa using hbot
  exact finset_sup_mem_of_inf_closed (𝓥 := B) (fun U hU V hV hUV ↦ hsup U V hU hV hUV)
    hbase (fun _ hU _ hV ↦ hB_inf hU hV) hne id hs

/-- A property of the elements of a frame that holds at bottom, passes to the join of two disjoint
elements and passes to the join of a monotone family indexed by the finite subsets of `ι` holds at
the join of every pairwise disjoint family indexed by `ι` on which it holds: that join is the
directed join of the finite partial joins. -/
theorem iSup_of_pairwise_disjoint {α ι : Type*} [Order.Frame α] (P : α → Prop) (hbot : P ⊥)
    (hsup : ∀ a b, Disjoint a b → P a → P b → P (a ⊔ b))
    (hdir : ∀ t : Finset ι → α, Monotone t → (∀ F, P (t F)) → P (⨆ F, t F)) {s : ι → α}
    (hs : Pairwise fun i j ↦ Disjoint (s i) (s j)) (h : ∀ i, P (s i)) : P (⨆ i, s i) := by
  classical
  rw [iSup_eq_iSup_finset]
  refine hdir _ (fun _ _ hFG ↦ biSup_mono fun _ hi ↦ hFG hi) fun F ↦ ?_
  induction F using Finset.induction_on with
  | empty => simpa using hbot
  | insert a F ha ih =>
    rw [Finset.iSup_insert]
    refine hsup _ _ ?_ (h a) ih
    simp only [disjoint_iSup_iff]
    exact fun i hi ↦ hs fun hai ↦ ha (hai ▸ hi)

end TauCeti

namespace InfClosed

/-- Finite joins of members of an inf-closed family are closed under infimum. -/
theorem exists_finset_sup_inf {α : Type*} [DistribLattice α] [OrderBot α]
    {B : Set α} (hB : InfClosed B) {s t : Finset α}
    (hs : ∀ U ∈ s, U ∈ B) (ht : ∀ U ∈ t, U ∈ B) :
    ∃ r : Finset α, (∀ U ∈ r, U ∈ B) ∧ r.sup id = s.sup id ⊓ t.sup id := by
  classical
  refine ⟨(s ×ˢ t).image (fun p ↦ p.1 ⊓ p.2), ?_, ?_⟩
  · intro W hW
    obtain ⟨⟨U, V⟩, hp, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨hU, hV⟩ := Finset.mem_product.mp hp
    exact hB (hs U hU) (ht V hV)
  · simpa only [Finset.sup_image, Function.comp_def, id_eq] using
      (Finset.sup_inf_sup s t id id).symm

/-- In a frame, the infimum of two countable disjoint joins of members of an inf-closed
family is again a countable disjoint join of members of that family. -/
theorem exists_disjoint_iSup_inf {α : Type*} [Order.Frame α]
    {B : Set α} (hB : InfClosed B) {s t : ℕ → α}
    (hs : Pairwise (fun i j ↦ Disjoint (s i) (s j)))
    (ht : Pairwise (fun i j ↦ Disjoint (t i) (t j)))
    (hFs : ∀ n, s n ∈ B) (hFt : ∀ n, t n ∈ B) :
    ∃ u : ℕ → α, Pairwise (fun i j ↦ Disjoint (u i) (u j)) ∧
      (∀ n, u n ∈ B) ∧ iSup u = iSup s ⊓ iSup t := by
  let f (p : ℕ × ℕ) := s p.1 ⊓ t p.2
  refine ⟨f ∘ Nat.unpair, ?_, fun n ↦ hB (hFs _) (hFt _), ?_⟩
  · intro i j hij
    by_cases hfst : (Nat.unpair i).1 = (Nat.unpair j).1
    · have hsnd : (Nat.unpair i).2 ≠ (Nat.unpair j).2 := by
        intro heq
        exact hij (Nat.pairEquiv.symm.injective (Prod.ext hfst heq))
      exact Disjoint.mono inf_le_right inf_le_right (ht hsnd)
    · exact Disjoint.mono inf_le_left inf_le_left (hs hfst)
  · rw [Function.comp_def, Nat.surjective_unpair.iSup_comp]
    exact iSup_inf_iSup.symm

end InfClosed
