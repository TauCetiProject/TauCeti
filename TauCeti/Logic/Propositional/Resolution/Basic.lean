/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import TauCeti.Logic.Propositional.Clause

/-!
# Resolvents and resolution derivations

The **resolvent** of the clauses `C` and `D` on the literal `l` is
`resolve C D l = C.erase l ∪ D.erase l.negate`; it is used when `l ∈ C` and `¬l ∈ D`. Since clauses
are finite sets of literals, repeated literals merge and no factoring rule is needed.

A clause has a resolution derivation from a clause set `S` when it can be obtained from clauses of
`S` by finitely many resolution steps. This file gives three presentations of derivations:

* the inductive predicate `Derivable S C`, convenient for proofs by induction;
* the type `Derivation S C` of derivation trees, with their number of nodes `Derivation.size`;
* the predicate `IsDerivation S L` on lists of clauses, the linear form in which every clause of the
  list, most recent first, is a clause of `S` or a resolvent of two clauses occurring after it.
  The length of such a list is the usual measure of the size of a resolution proof.

The three are equivalent, and a tree with `m` nodes gives a list of length at most `m`, while a
clause in a list of length `m` has a tree with at most `2 ^ m - 1` nodes.

The resolution rule is sound, so a derivable clause is entailed and a clause set from which the
empty clause is derivable is unsatisfiable. Derivability is monotone in the clause set, closed
under cuts, and finitary: a derivable clause is derivable from a finite subset. The subsumption
lemma says that replacing every clause of `S` by a subset of it replaces every derivable clause
by a derivable subset of it; it is the form in which derivations survive the deletion of
subsumed clauses.

The restricted relation `InputDerivable S D C` starts with `D` and requires each step to use
an input clause of `S` as the other premise. It implies ordinary derivability from `insert D S`.

## Main definitions

* `TauCeti.Propositional.resolve C D l`: the resolvent of `C` and `D` on `l`.
* `TauCeti.Propositional.InputDerivable S D C`: input resolution from `D` using clauses of `S`.
* `TauCeti.Propositional.Derivable S C`: `C` has a resolution derivation from `S`.
* `TauCeti.Propositional.Derivation S C`: resolution derivation trees of `C` from `S`, and
  `TauCeti.Propositional.Derivation.size`, their number of nodes.
* `TauCeti.Propositional.IsDerivation S L`: the list `L` is a resolution derivation from `S`,
  most recent clause first.

## Main results

* `TauCeti.Propositional.InputDerivable.derivable`: input derivations are resolution derivations
  from the inputs together with the initial clause.
* `TauCeti.Propositional.satisfies_resolve`: an assignment satisfying `C` and `D` satisfies every
  resolvent of them; `TauCeti.Propositional.Derivable.entails` and
  `TauCeti.Propositional.not_satisfiable_of_derivable_empty` are the soundness of resolution.
* `TauCeti.Propositional.card_resolve_le_two` and
  `TauCeti.Propositional.Derivable.card_le_two_of_forall_mem`: clauses of cardinality at most two
  are closed under `resolve` and `Derivable`.
* `TauCeti.Propositional.derivable_iff_nonempty_derivation`,
  `TauCeti.Propositional.derivable_iff_exists_isDerivation`: the three presentations agree.
* `TauCeti.Propositional.Derivation.exists_isDerivation_length_le_size`,
  `TauCeti.Propositional.IsDerivation.exists_derivation_size_le`: the comparison of the sizes of
  trees and lists.
* `TauCeti.Propositional.Derivable.mono`, `TauCeti.Propositional.Derivable.trans`: monotonicity
  and the cut rule.
* `TauCeti.Propositional.Derivable.vars_subset`: every variable of a clause derivable from a
  `CNF` formula occurs in that formula.
* `TauCeti.Propositional.Derivable.exists_finset`: a derivable clause is derivable from a finite
  subset of the clause set.
* `TauCeti.Propositional.Derivable.exists_derivable_subset`: the subsumption lemma.
* `TauCeti.Propositional.Derivable.sdiff_singleton_of_ssubset` allows deletion of a
  subsumed clause.

## References

* P. Beame, H. Kautz and A. Sabharwal, *Towards understanding and harnessing the potential of
  clause learning*, J. Artificial Intelligence Res. **22** (2004), 319–351, Proposition 4.
* R. Nieuwenhuis, A. Oliveras and C. Tinelli, *Solving SAT and SAT modulo theories: from an
  abstract Davis–Putnam–Logemann–Loveland procedure to DPLL(T)*, J. ACM **53** (2006),
  937–977, Example 2.6.
* J. A. Robinson, *A machine-oriented logic based on the resolution principle*, J. ACM **12**
  (1965), 23–41.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V]

/-! ### Resolvents -/

/-- The **resolvent** of the clauses `C` and `D` on the literal `l`: the literals of `C` other than
`l` together with the literals of `D` other than `¬l`. It is used when `l ∈ C` and `¬l ∈ D`. -/
def resolve (C D : Clause V) (l : Literal V) : Clause V :=
  C.erase l ∪ D.erase l.negate

variable {τ : V → Bool} {S T : Set (Clause V)} {C D C' D' : Clause V} {l k : Literal V}

theorem resolve_def : resolve C D l = C.erase l ∪ D.erase l.negate := (rfl)

@[simp]
theorem mem_resolve : k ∈ resolve C D l ↔ k ≠ l ∧ k ∈ C ∨ k ≠ l.negate ∧ k ∈ D := by
  simp [resolve_def]

/-- The cardinality of a resolvent is at most the sum of the premise cardinalities minus two.
The pivot membership hypotheses ensure that both erased literals are present. -/
theorem card_resolve_add_two_le (hl : l ∈ C) (hn : l.negate ∈ D) :
    (resolve C D l).card + 2 ≤ C.card + D.card := by
  have hleft : (C.erase l).card + 1 = C.card := Finset.card_erase_add_one hl
  have hright : (D.erase l.negate).card + 1 = D.card := Finset.card_erase_add_one hn
  have hcard : (resolve C D l).card ≤ (C.erase l).card + (D.erase l.negate).card := by
    rw [resolve_def]
    exact Finset.card_union_le _ _
  omega

/-- If `C` and `D` have cardinality at most two and contain `l` and `l.negate`, respectively,
then `resolve C D l` has cardinality at most two. -/
theorem card_resolve_le_two (hl : l ∈ C) (hn : l.negate ∈ D)
    (hC : C.card ≤ 2) (hD : D.card ≤ 2) : (resolve C D l).card ≤ 2 := by
  have hcard := card_resolve_add_two_le hl hn
  omega

/-- A resolvent consists of literals of its two premises. -/
theorem resolve_subset_union : resolve C D l ⊆ C ∪ D :=
  Finset.union_subset_union (Finset.erase_subset _ _) (Finset.erase_subset _ _)

/-- The resolvent is monotone in both premises. -/
theorem resolve_subset_resolve (hC : C' ⊆ C) (hD : D' ⊆ D) : resolve C' D' l ⊆ resolve C D l :=
  Finset.union_subset_union (Finset.erase_subset_erase _ hC) (Finset.erase_subset_erase _ hD)

/-- A subset of the left premise avoiding the resolved literal is contained in the resolvent. -/
theorem subset_resolve_of_subset_left (hC : C' ⊆ C) (hl : l ∉ C') : C' ⊆ resolve C D l :=
  fun _ hk ↦ mem_resolve.2 (Or.inl ⟨fun h ↦ hl (h ▸ hk), hC hk⟩)

/-- A subset of the right premise avoiding the negation of the resolved literal is contained in
the resolvent. -/
theorem subset_resolve_of_subset_right (hD : D' ⊆ D) (hl : l.negate ∉ D') :
    D' ⊆ resolve C D l :=
  fun _ hk ↦ mem_resolve.2 (Or.inr ⟨fun h ↦ hl (h ▸ hk), hD hk⟩)

/-- The variables of a resolvent are variables of its premises. -/
theorem vars_resolve_subset : (resolve C D l).vars ⊆ C.vars ∪ D.vars :=
  by simpa using Clause.vars_mono (resolve_subset_union (l := l))

/-- The variable of `l` does not occur in the resolvent on `l` of a clause without the negation
of `l` and a clause without `l`. -/
theorem fst_notMem_vars_resolve (hC : l.negate ∉ C) (hD : l ∉ D) :
    l.1 ∉ (resolve C D l).vars := by
  rw [resolve_def, Clause.vars_union, Finset.mem_union, not_or]
  exact ⟨mt Clause.fst_mem_vars_erase_iff.1 hC,
    mt Clause.fst_mem_vars_erase_iff.1 (by rwa [Literal.negate_negate])⟩

/-- Soundness of the resolution rule: an assignment satisfying `C` and `D` satisfies their
resolvent on any literal. -/
theorem satisfies_resolve (hC : Satisfies τ C) (hD : Satisfies τ D) (l : Literal V) :
    Satisfies τ (resolve C D l) := by
  by_cases h : τ l.1 = l.2
  · -- `l` is true, so the literal of `D` satisfied by `τ` is not `¬l`.
    obtain ⟨_, hk, hτk⟩ := satisfies_iff.1 hD
    refine satisfies_of_mem (mem_resolve.2 (Or.inr ⟨?_, hk⟩)) hτk
    rintro rfl
    simp [h] at hτk
  · -- `l` is false, so the literal of `C` satisfied by `τ` is not `l`.
    obtain ⟨_, hk, hτk⟩ := satisfies_iff.1 hC
    refine satisfies_of_mem (mem_resolve.2 (Or.inl ⟨?_, hk⟩)) hτk
    rintro rfl
    exact h hτk

/-! ### Derivability -/

/-- `Derivable S C`: the clause `C` has a **resolution derivation** from the clause set `S`. Every
clause of `S` is derivable, and so is the resolvent on `l` of derivable clauses `C` and `D` with
`l ∈ C` and `¬l ∈ D`. -/
inductive Derivable (S : Set (Clause V)) : Clause V → Prop
  /-- Every clause of `S` is derivable from `S`. -/
  | of_mem {C : Clause V} : C ∈ S → Derivable S C
  /-- The resolvent of two derivable clauses on a literal of the first whose negation is in the
  second is derivable. -/
  | resolve {C D : Clause V} {l : Literal V} :
      Derivable S C → Derivable S D → l ∈ C → l.negate ∈ D →
        Derivable S (Propositional.resolve C D l)

/-- If every clause in `S` has cardinality at most two, then `Derivable S C` implies that `C`
has cardinality at most two. -/
theorem Derivable.card_le_two_of_forall_mem (h : Derivable S C)
    (hS : ∀ D ∈ S, D.card ≤ 2) : C.card ≤ 2 := by
  induction h with
  | of_mem hC => exact hS _ hC
  | resolve _ _ hl hn ihC ihD => exact card_resolve_le_two hl hn ihC ihD

/-- Soundness of resolution: a derivable clause is entailed. -/
theorem Derivable.entails (h : Derivable S C) : Entails S C := by
  induction h with
  | of_mem hC => exact entails_of_mem hC
  | resolve _ _ _ _ ihC ihD =>
    exact entails_iff.2 fun _ hτ ↦ satisfies_resolve (ihC.satisfies hτ) (ihD.satisfies hτ) _

/-- A clause set from which the empty clause is derivable is unsatisfiable. -/
theorem not_satisfiable_of_derivable_empty (h : Derivable S ∅) : ¬Satisfiable S :=
  not_satisfiable_iff_entails_empty.2 h.entails

/-- Every variable of a clause `C` derivable from a CNF formula `F` occurs in `F`. -/
theorem Derivable.vars_subset {F : CNF V} (h : Derivable (F : Set (Clause V)) C) :
    C.vars ⊆ F.vars := by
  induction h with
  | of_mem hC => exact CNF.subset_vars_of_mem (Finset.mem_coe.1 hC)
  | @resolve C D l _ _ _ _ ihC ihD =>
    have hUnion : C.vars ∪ D.vars ⊆ F.vars := Finset.union_subset ihC ihD
    exact (vars_resolve_subset (l := l)).trans hUnion

/-- Derivability is monotone in the clause set. -/
theorem Derivable.mono (h : Derivable S C) (hST : S ⊆ T) : Derivable T C := by
  induction h with
  | of_mem hC => exact .of_mem (hST hC)
  | resolve _ _ hl hn ihC ihD => exact ihC.resolve ihD hl hn

/-- The cut rule: if every clause of `T` is derivable from `S`, then every clause derivable from
`T` is derivable from `S`. -/
theorem Derivable.trans (h : Derivable T C) (hT : ∀ D ∈ T, Derivable S D) : Derivable S C := by
  induction h with
  | of_mem hC => exact hT _ hC
  | resolve _ _ hl hn ihC ihD => exact ihC.resolve ihD hl hn

/-- Finiteness of derivations: a clause derivable from `S` is derivable from a finite subset
of `S`. -/
theorem Derivable.exists_finset (h : Derivable S C) :
    ∃ F : CNF V, (F : Set (Clause V)) ⊆ S ∧ Derivable (F : Set (Clause V)) C := by
  induction h with
  | @of_mem C hC => exact ⟨{C}, by simpa using hC, .of_mem (by simp)⟩
  | resolve _ _ hl hn ihC ihD =>
    obtain ⟨F, hFS, hF⟩ := ihC
    obtain ⟨G, hGS, hG⟩ := ihD
    refine ⟨F ∪ G, by simpa using Set.union_subset hFS hGS, ?_⟩
    exact (hF.mono (by simp)).resolve (hG.mono (by simp)) hl hn

/-- The subsumption lemma: if every clause of `S` has a subset in `T`, then every clause
derivable from `S` has a subset derivable from `T`. -/
theorem Derivable.exists_derivable_subset (h : Derivable S C) (hST : ∀ C ∈ S, ∃ D ∈ T, D ⊆ C) :
    ∃ D ⊆ C, Derivable T D := by
  induction h with
  | of_mem hC =>
    obtain ⟨D, hD, hDC⟩ := hST _ hC
    exact ⟨D, hDC, .of_mem hD⟩
  | @resolve C D l _ _ _ _ ihC ihD =>
    obtain ⟨C', hC'C, hC'⟩ := ihC
    obtain ⟨D', hD'D, hD'⟩ := ihD
    -- Resolve the two subsets on `l` if both still contain the clashing literals; otherwise one
    -- of them already lies in the resolvent.
    by_cases hl : l ∈ C'
    · by_cases hn : l.negate ∈ D'
      · exact ⟨_, resolve_subset_resolve hC'C hD'D, hC'.resolve hD' hl hn⟩
      · exact ⟨D', subset_resolve_of_subset_right hD'D hn, hD'⟩
    · exact ⟨C', subset_resolve_of_subset_left hC'C hl, hC'⟩

/-- A refutation survives deletion of a clause properly containing another premise. -/
theorem Derivable.sdiff_singleton_of_ssubset (h : Derivable S ∅) (hD : D ∈ S)
    (hDC : D ⊂ C) : Derivable (S \ {C}) ∅ := by
  suffices ∀ E ∈ S, ∃ A ∈ S \ {C}, A ⊆ E by
    simpa using h.exists_derivable_subset this
  intro E hE
  by_cases he : E = C
  · subst E
    exact ⟨D, ⟨hD, ne_of_lt hDC⟩, hDC.1⟩
  · exact ⟨E, ⟨hE, he⟩, Finset.Subset.refl _⟩

/-! ### Derivation trees -/

/-- `Derivation S C`: the **resolution derivation trees** of the clause `C` from the clause set
`S`. A leaf is a clause of `S`; an inner node resolves the clauses derived by its two subtrees on
a literal of the first whose negation is in the second. -/
inductive Derivation (S : Set (Clause V)) : Clause V → Type _
  /-- The tree consisting of a single leaf labelled by a clause of `S`. -/
  | ofMem {C : Clause V} (hC : C ∈ S) : Derivation S C
  /-- The tree whose root resolves the roots of two trees on `l`. -/
  | resolve {C D : Clause V} {l : Literal V} (p : Derivation S C) (q : Derivation S D)
      (hl : l ∈ C) (hn : l.negate ∈ D) : Derivation S (Propositional.resolve C D l)

namespace Derivation

/-- The **size** of a derivation tree: its number of nodes. -/
def size : ∀ {C : Clause V}, Derivation S C → ℕ
  | _, ofMem _ => 1
  | _, resolve p q _ _ => p.size + q.size + 1

@[simp]
theorem size_ofMem (hC : C ∈ S) : (ofMem hC).size = 1 := (rfl)

@[simp]
theorem size_resolve (p : Derivation S C) (q : Derivation S D) (hl : l ∈ C) (hn : l.negate ∈ D) :
    (resolve p q hl hn).size = p.size + q.size + 1 := (rfl)

/-- A derivation tree has at least one node. -/
theorem size_pos (t : Derivation S C) : 0 < t.size := by
  cases t <;> simp

/-- The root of a derivation tree is derivable. -/
theorem derivable (t : Derivation S C) : Derivable S C := by
  induction t with
  | ofMem hC => exact .of_mem hC
  | resolve _ _ hl hn ihp ihq => exact ihp.resolve ihq hl hn

end Derivation

/-- A derivable clause has a derivation tree. -/
theorem Derivable.nonempty_derivation (h : Derivable S C) : Nonempty (Derivation S C) := by
  induction h with
  | of_mem hC => exact ⟨.ofMem hC⟩
  | resolve _ _ hl hn ihC ihD => exact ⟨.resolve ihC.some ihD.some hl hn⟩

/-- A clause is derivable from `S` exactly when it has a derivation tree from `S`. -/
theorem derivable_iff_nonempty_derivation : Derivable S C ↔ Nonempty (Derivation S C) :=
  ⟨Derivable.nonempty_derivation, fun ⟨t⟩ ↦ t.derivable⟩

/-! ### Derivations as lists -/

/-- `IsDerivation S L`: the list `L` of clauses, most recent first, is a **resolution derivation**
from `S`. Every member of `L` is a clause of `S` or the resolvent on `l` of two members `A`, `B`
occurring after it, with `l ∈ A` and `¬l ∈ B`. -/
inductive IsDerivation (S : Set (Clause V)) : List (Clause V) → Prop
  /-- The empty list is a derivation. -/
  | nil : IsDerivation S []
  /-- A clause of `S` may be added at the head of a derivation. -/
  | cons_of_mem {C : Clause V} {L : List (Clause V)} :
      C ∈ S → IsDerivation S L → IsDerivation S (C :: L)
  /-- The resolvent of two members of a derivation may be added at its head. -/
  | cons_resolve {A B : Clause V} {l : Literal V} {L : List (Clause V)} :
      IsDerivation S L → A ∈ L → B ∈ L → l ∈ A → l.negate ∈ B →
        IsDerivation S (resolve A B l :: L)

attribute [simp] IsDerivation.nil

variable {L L₁ L₂ : List (Clause V)}

/-- A list with head `C` is a derivation exactly when its tail is one and `C` is a clause of `S` or
a resolvent of two members of the tail. -/
theorem isDerivation_cons_iff :
    IsDerivation S (C :: L) ↔
      (C ∈ S ∨ ∃ A ∈ L, ∃ B ∈ L, ∃ l ∈ A, l.negate ∈ B ∧ C = resolve A B l) ∧
        IsDerivation S L := by
  constructor
  · rintro (_ | ⟨hC, h⟩ | ⟨h, hA, hB, hl, hn⟩)
    · exact ⟨.inl hC, h⟩
    · exact ⟨.inr ⟨_, hA, _, hB, _, hl, hn, rfl⟩, h⟩
  · rintro ⟨hC | ⟨A, hA, B, hB, l, hl, hn, rfl⟩, h⟩
    · exact h.cons_of_mem hC
    · exact h.cons_resolve hA hB hl hn

/-- The tail of a derivation is a derivation. -/
theorem IsDerivation.of_cons (h : IsDerivation S (C :: L)) : IsDerivation S L :=
  (isDerivation_cons_iff.1 h).2

/-- The concatenation of two derivations is a derivation. -/
theorem IsDerivation.append (h₁ : IsDerivation S L₁) (h₂ : IsDerivation S L₂) :
    IsDerivation S (L₁ ++ L₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons_of_mem hC _ ih => exact ih.cons_of_mem hC
  | cons_resolve _ hA hB hl hn ih =>
    exact ih.cons_resolve (List.mem_append_left _ hA) (List.mem_append_left _ hB) hl hn

/-- Keeping the last occurrence of each clause preserves a derivation. Since the most recent
clause is first, this keeps the earliest justification of each clause. -/
theorem IsDerivation.dedup (h : IsDerivation S L) : IsDerivation S L.dedup := by
  induction h with
  | nil => exact .nil
  | cons_of_mem hC _ ih =>
    rw [List.dedup_cons]
    split
    · exact ih
    · exact ih.cons_of_mem hC
  | cons_resolve _ hA hB hl hn ih =>
    rw [List.dedup_cons]
    split
    · exact ih
    · exact ih.cons_resolve (List.mem_dedup.2 hA) (List.mem_dedup.2 hB) hl hn

/-- A derivation tree with `m` nodes yields a derivation list of length at most `m` headed by
the root of the tree. -/
theorem Derivation.exists_isDerivation_length_le_size (t : Derivation S C) :
    ∃ L, IsDerivation S (C :: L) ∧ (C :: L).length ≤ t.size := by
  induction t with
  | ofMem hC => exact ⟨[], IsDerivation.nil.cons_of_mem hC, by simp⟩
  | resolve p q hl hn ihp ihq =>
    obtain ⟨L₁, h₁, hlen₁⟩ := ihp
    obtain ⟨L₂, h₂, hlen₂⟩ := ihq
    refine ⟨_ ++ _, (h₁.append h₂).cons_resolve (by simp) (by simp) hl hn, ?_⟩
    simp only [List.length_cons, List.length_append, size_resolve] at hlen₁ hlen₂ ⊢
    omega

/-- Every member of a derivation list of length `m` has a derivation tree with at most
`2 ^ m - 1` nodes. -/
theorem IsDerivation.exists_derivation_size_le (h : IsDerivation S L) (hC : C ∈ L) :
    ∃ t : Derivation S C, t.size ≤ 2 ^ L.length - 1 := by
  induction h generalizing C with
  | nil => simp at hC
  | @cons_of_mem C' L hC' _ ih =>
    have h1 := Nat.one_le_two_pow (n := L.length)
    rcases List.mem_cons.1 hC with rfl | hC
    · exact ⟨.ofMem hC', by simp only [Derivation.size_ofMem, List.length_cons, pow_succ]; omega⟩
    · obtain ⟨t, ht⟩ := ih hC
      exact ⟨t, ht.trans (by simp only [List.length_cons, pow_succ]; omega)⟩
  | @cons_resolve A B l L _ hA hB hl hn ih =>
    have h1 := Nat.one_le_two_pow (n := L.length)
    rcases List.mem_cons.1 hC with rfl | hC
    · -- The two premises have trees of at most `2 ^ (m - 1) - 1` nodes each.
      obtain ⟨p, hp⟩ := ih hA
      obtain ⟨q, hq⟩ := ih hB
      refine ⟨.resolve p q hl hn, ?_⟩
      simp only [Derivation.size_resolve, List.length_cons, pow_succ]
      omega
    · obtain ⟨t, ht⟩ := ih hC
      exact ⟨t, ht.trans (by simp only [List.length_cons, pow_succ]; omega)⟩

/-- Every member of a derivation list is derivable. -/
theorem IsDerivation.derivable (h : IsDerivation S L) (hC : C ∈ L) : Derivable S C :=
  (h.exists_derivation_size_le hC).choose.derivable

/-- A clause is derivable from `S` exactly when it is a member of a derivation list from `S`. -/
theorem derivable_iff_exists_isDerivation : Derivable S C ↔ ∃ L, IsDerivation S L ∧ C ∈ L := by
  refine ⟨fun h ↦ ?_, fun ⟨L, hL, hC⟩ ↦ hL.derivable hC⟩
  obtain ⟨t⟩ := h.nonempty_derivation
  obtain ⟨L, hL, -⟩ := t.exists_isDerivation_length_le_size
  exact ⟨C :: L, hL, List.mem_cons_self⟩

/-- Input resolution starts at a clause `D` and repeatedly resolves the current result
with an input clause from `S`. Such chains arise in conflict analysis (Beame, Kautz and
Sabharwal, Proposition 4, and Nieuwenhuis, Oliveras and Tinelli, Example 2.6). -/
inductive InputDerivable (S : Set (Clause V)) (D : Clause V) : Clause V → Prop
  /-- The initial clause requires no resolution steps. -/
  | refl : InputDerivable S D D
  /-- Resolve an input clause against the current clause. -/
  | resolve {R E : Clause V} {l : Literal V} :
      InputDerivable S D E → R ∈ S → l ∈ R → l.negate ∈ E →
        InputDerivable S D (Propositional.resolve R E l)

/-- Input resolution uses only the input clauses and the initial clause as premises. -/
theorem InputDerivable.derivable (h : InputDerivable S D C) : Derivable (insert D S) C := by
  induction h with
  | refl => exact .of_mem (Set.mem_insert ..)
  | resolve _ hR hl hn ih => exact (Derivable.of_mem (Set.mem_insert_of_mem _ hR)).resolve ih hl hn

end TauCeti.Propositional
