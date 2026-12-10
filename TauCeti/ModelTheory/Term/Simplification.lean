/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Term.Rewriting
public import TauCeti.Combinatorics.Tree.HomeomorphicEmbedding
import TauCeti.Combinatorics.Tree.Kruskal
import TauCeti.Data.List.Forall2
import Mathlib.Data.Finset.Piecewise
import Mathlib.Basic.Finite.Sum

/-!
# Simplification orders are well-founded

A strict order on terms that is monotone and has the subterm property is a simplification order.
Dershowitz's theorem says that over finitely many function symbols and finitely many variables a
simplification order is well-founded. The proof reads a term as a plane tree whose nodes carry
function symbols and variables, and applies Kruskal's tree theorem.

## Main definitions

* `FirstOrder.Language.Term.toPlaneTree`: a term as a plane tree labelled by function symbols and
  variables.

## Main statements

* `FirstOrder.Language.IsMonotoneTermRel.func_eq_or_rel`: in a transitive monotone relation, a
  term whose arguments are equal to or below the arguments of a second term is equal to or below
  the second term.
* `FirstOrder.Language.Term.eq_or_rel_of_embeds_toPlaneTree`: if the tree of `s` embeds into the
  tree of `t`, then `s = t` or `s` lies below `t` in every transitive monotone relation with the
  subterm property.
* `FirstOrder.Language.wellFounded_of_isSimplification`: Dershowitz's theorem.

## References

* J. H. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀? A survey of some
  results in proof theory*, Annals of Pure and Applied Logic 53 (1991), 199-260: Definition 11.9
  (p. 49), Theorem 11.11 (p. 50).
* N. Dershowitz, *Termination of rewriting*, Journal of Symbolic Computation 3 (1987), 69-116:
  Theorem 8 (p. 81).
-/

public section

namespace FirstOrder.Language

open TauCeti Term

variable {L : Language} {α : Type*} {r : L.Term α → L.Term α → Prop}

/-- In a transitive monotone relation, a term whose arguments are equal to or below the
corresponding arguments of a second term with the same head symbol is equal to or below the
second term. -/
theorem IsMonotoneTermRel.func_eq_or_rel [IsTrans (L.Term α) r] (hmono : IsMonotoneTermRel r)
    {n : ℕ} (f : L.Functions n) {ss ts : Fin n → L.Term α}
    (h : ∀ i, ss i = ts i ∨ r (ss i) (ts i)) :
    func f ss = func f ts ∨ r (func f ss) (func f ts) := by
  classical
  -- Replace the arguments of `ss` by those of `ts` on a growing set of positions.
  suffices ∀ S : Finset (Fin n), func f ss = func f (S.piecewise ts ss) ∨
      r (func f ss) (func f (S.piecewise ts ss)) by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.piecewise_insert]
    have hu : S.piecewise ts ss a = ss a := Finset.piecewise_eq_of_notMem _ _ _ ha
    rcases h a with he | hr
    · rwa [← he, ← hu, Function.update_eq_self]
    · have hstep := hmono.func_update f (S.piecewise ts ss) a hr
      rw [← hu, Function.update_eq_self] at hstep
      rcases ih with ih | ih
      · rw [ih]
        exact .inr hstep
      · exact .inr (_root_.trans ih hstep)

namespace Term

/-- A term as a plane tree: a variable `x` is the leaf labelled `x`, and `func f ts` is the node
labelled by the symbol `f` with the trees of the arguments `ts 0, ..., ts (n - 1)` as children, in
order. -/
def toPlaneTree : L.Term α → PlaneTree ((Σ n, L.Functions n) ⊕ α)
  | var x => .node (.inr x) []
  | func f ts => .node (.inl ⟨_, f⟩) (List.ofFn fun i => toPlaneTree (ts i))

@[simp]
theorem toPlaneTree_var (x : α) : (var x : L.Term α).toPlaneTree = .node (.inr x) [] := by
  rw [toPlaneTree]

@[simp]
theorem toPlaneTree_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    (func f ts).toPlaneTree = .node (.inl ⟨n, f⟩) (List.ofFn fun i => (ts i).toPlaneTree) := by
  rw [toPlaneTree]

/-- If the tree of `s` embeds into the tree of `t` with equal labels, then `s = t` or `s` lies below
`t` in every transitive monotone relation with the subterm property. -/
theorem eq_or_rel_of_embeds_toPlaneTree [IsTrans (L.Term α) r] (hmono : IsMonotoneTermRel r)
    (hsub : HasSubtermProperty r) {s t : L.Term α}
    (h : PlaneTree.Embeds (· = ·) s.toPlaneTree t.toPlaneTree) : s = t ∨ r s t := by
  induction t generalizing s with
  | var x =>
    rw [toPlaneTree_var, PlaneTree.embeds_node_iff] at h
    rcases h with ⟨u, hu, -⟩ | ⟨hl, -⟩
    · simp at hu
    · cases s with
      | var y =>
        simp only [toPlaneTree_var, PlaneTree.label_node, Sum.inr.injEq] at hl
        exact .inl (congrArg var hl)
      | func g ss => simp at hl
  | func f ts ih =>
    rw [toPlaneTree_func, PlaneTree.embeds_node_iff] at h
    rcases h with ⟨u, hu, hsu⟩ | ⟨hl, hc⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
      refine .inr ?_
      rcases ih i hsu with rfl | hr
      exacts [hsub.rel_func f ts i, _root_.trans hr (hsub.rel_func f ts i)]
    · cases s with
      | var y => simp at hl
      | func g ss =>
        simp only [toPlaneTree_func, PlaneTree.label_node, Sum.inl.injEq, Sigma.mk.inj_iff,
          PlaneTree.children_node] at hl hc
        obtain ⟨rfl, hg⟩ := hl
        cases eq_of_heq hg
        obtain ⟨l, hl, hsl⟩ := List.sublistForall₂_iff.1 hc
        obtain ⟨g, hg, rfl⟩ := List.forall₂_ofFn_left_iff.1 hl
        have hgt := List.ofFn_injective (hsl.eq_of_length (by simp))
        subst hgt
        exact hmono.func_eq_or_rel _ fun i => ih i (hg i)

end Term

/-- **Dershowitz's theorem.** Over finitely many function symbols and finitely many variables, a
strict order on terms that is monotone and has the subterm property is well-founded. -/
theorem wellFounded_of_isSimplification [Finite (Σ n, L.Functions n)] [Finite α]
    (r : L.Term α → L.Term α → Prop) [IsStrictOrder (L.Term α) r]
    (hmono : IsMonotoneTermRel r) (hsub : HasSubtermProperty r) : WellFounded r := by
  have hwqo := (PlaneTree.wellQuasiOrdered_embeds_iff
    (α := (Σ n, L.Functions n) ⊕ α) (· = ·)).2 (Finite.wellQuasiOrdered _)
  refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨t, ht⟩ => ?_⟩
  obtain ⟨i, j, hij, he⟩ := hwqo fun k => (t k).toPlaneTree
  have : IsTrans (L.Term α) (flip r) :=
    ⟨fun _ _ _ (hab : r _ _) (hbc : r _ _) => (_root_.trans hbc hab :)⟩
  have hji : r (t j) (t i) := Nat.rel_of_forall_rel_succ_of_lt (flip r) (f := t) ht hij
  rcases Term.eq_or_rel_of_embeds_toPlaneTree hmono hsub he with hij' | hr
  · rw [hij'] at hji
    exact irrefl_of r _ hji
  · exact irrefl_of r _ (_root_.trans hr hji)

end FirstOrder.Language
