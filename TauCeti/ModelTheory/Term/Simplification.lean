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
import Mathlib.Basic.Finite.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Simplification orders are well-founded

A strict order on terms that is monotone and has the subterm property is a simplification order.
Dershowitz's theorem says that over finitely many function symbols and finitely many variables a
simplification order is well-founded. The proof reads a term as a plane tree whose nodes carry
function symbols and variables, and applies Kruskal's tree theorem.
We also show that comparing terms by decreasing node count is monotone in every argument.

Dershowitz's termination theorem drops the finiteness of the signature and of the variables: a
finite set of rewrite rules terminates when its rules decrease in a stable simplification order.
Such an order forces every variable of the right side of a rule to occur in its left side, so
along a rewrite sequence only the finitely many function symbols and variables of the first term
and of the rules occur, and Kruskal's theorem applies to plane trees with these labels.

## Main definitions

* `FirstOrder.Language.Term.toPlaneTree`: a term as a plane tree labelled by function symbols and
  variables.

## Main statements

* `TauCeti.isMonotoneTermRel_size_toPlaneTree_gt` proves monotonicity of reverse node count.
* `TauCeti.eq_or_rel_of_embeds_toPlaneTree`: if the tree of `s` embeds into the
  tree of `t`, then `s = t` or `s` lies below `t` in every transitive monotone relation with the
  subterm property.
* `TauCeti.wellFounded_of_isSimplification`: Dershowitz's theorem.
* `TauCeti.wellFounded_rewrites_of_isSimplification`: Dershowitz's termination theorem for finite
  sets of rules.

## References

* J. H. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀? A survey of some
  results in proof theory*, Annals of Pure and Applied Logic 53 (1991), 199-260: Definition 11.9,
  Theorem 11.11, Definition 11.12 and Corollary 11.13.
* N. Dershowitz, *Termination of rewriting*, Journal of Symbolic Computation 3 (1987), 69-116:
  Lemma 2 and Theorem 8.
-/

public section

namespace FirstOrder.Language.Term

open TauCeti

variable {L : Language} {α : Type*}

/-- A term as a plane tree: a variable `x` is the leaf labelled `x`, and `func f ts` is the node
labelled by the symbol `f` with the trees of the arguments `ts 0, ..., ts (n - 1)` as children, in
order. -/
def toPlaneTree : L.Term α → PlaneTree ((Σ n, L.Functions n) ⊕ α)
  | var x => .node (.inr x) []
  | func f ts => .node (.inl ⟨_, f⟩) (List.ofFn fun i => toPlaneTree (ts i))

/-- The tree of a variable `x` is the leaf labelled `x`. -/
@[simp]
theorem toPlaneTree_var (x : α) : (var x : L.Term α).toPlaneTree = .node (.inr x) [] := by
  rw [toPlaneTree]

/-- The tree of `func f ts` is the node labelled `f` whose children are the trees of the
arguments, in order. -/
@[simp]
theorem toPlaneTree_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    (func f ts).toPlaneTree = .node (.inl ⟨n, f⟩) (List.ofFn fun i => (ts i).toPlaneTree) := by
  rw [toPlaneTree]

/-- A function symbol labels a node of the tree of a term exactly when it occurs in the term. -/
@[simp]
theorem inl_mem_labels_toPlaneTree {t : L.Term α} {f : Σ n, L.Functions n} :
    Sum.inl f ∈ t.toPlaneTree.labels ↔ f ∈ t.functionsIn := by
  induction t with
  | var x => simp
  | func g ts ih => simp [List.mem_ofFn, ih]

/-- A variable labels a node of the tree of a term exactly when it occurs in the term. -/
@[simp]
theorem inr_mem_labels_toPlaneTree [DecidableEq α] {t : L.Term α} {x : α} :
    Sum.inr x ∈ t.toPlaneTree.labels ↔ x ∈ t.varFinset := by
  induction t with
  | var y => simp [varFinset]
  | func g ts ih => simp [List.mem_ofFn, ih, varFinset]

end FirstOrder.Language.Term

namespace TauCeti

open FirstOrder Language Term

variable {L : Language} {α : Type*} {r : L.Term α → L.Term α → Prop}

/-- Ordering terms by decreasing node count is monotone in every argument. -/
theorem isMonotoneTermRel_size_toPlaneTree_gt :
    IsMonotoneTermRel (InvImage (· > ·) (fun t : L.Term α => t.toPlaneTree.size)) :=
  (isMonotoneTermRel_invImage_lt (fun _ v => 1 + ∑ i, v i)
    (fun _ _ _ h => Nat.add_lt_add_left (Fintype.sum_strictMono h) 1)
    (fun f ts => by simp [List.sum_ofFn, Function.comp_def])).flip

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
        have hf := (List.forall₂_iff_get.1 (hc.forall₂_of_length_le (by simp))).2
        exact hmono.func_eq_or_rel _ fun i => ih i (by simpa using hf i (by simp) (by simp))

/-- In a monotone strict order with the subterm property, the tree of a term does not embed, with
equal labels, into the tree of a term below it. -/
theorem not_embeds_toPlaneTree_of_rel [IsStrictOrder (L.Term α) r] (hmono : IsMonotoneTermRel r)
    (hsub : HasSubtermProperty r) {s t : L.Term α} (h : r t s) :
    ¬ PlaneTree.Embeds (· = ·) s.toPlaneTree t.toPlaneTree := fun he => by
  rcases eq_or_rel_of_embeds_toPlaneTree hmono hsub he with rfl | hst
  · exact irrefl _ h
  · exact irrefl _ (_root_.trans hst h)

/-- **Dershowitz's theorem.** Over finitely many function symbols and finitely many variables, a
strict order on terms that is monotone and has the subterm property is well-founded. -/
theorem wellFounded_of_isSimplification [Finite (Σ n, L.Functions n)] [Finite α]
    (r : L.Term α → L.Term α → Prop) [IsStrictOrder (L.Term α) r]
    (hmono : IsMonotoneTermRel r) (hsub : HasSubtermProperty r) : WellFounded r := by
  have hwqo := (PlaneTree.wellQuasiOrdered_embeds_iff
    (α := (Σ n, L.Functions n) ⊕ α) (· = ·)).2 (Finite.wellQuasiOrdered _)
  refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨t, ht⟩ => ?_⟩
  obtain ⟨i, j, hij, he⟩ := hwqo fun k => (t k).toPlaneTree
  exact not_embeds_toPlaneTree_of_rel hmono hsub
    (Nat.rel_of_forall_rel_succ_of_lt (Function.swap r) (f := t) ht hij) he

/-- **Dershowitz's termination theorem.** A finite set of rules terminates if every rule decreases
in a stable and monotone strict order with the subterm property. The signature and the type of
variables are arbitrary. -/
theorem wellFounded_rewrites_of_isSimplification {R : L.Term α → L.Term α → Prop}
    (hR : {p : L.Term α × L.Term α | R p.1 p.2}.Finite) (r : L.Term α → L.Term α → Prop)
    [IsStrictOrder (L.Term α) r] (hmono : IsMonotoneTermRel r) (hstab : IsStableTermRel r)
    (hsub : HasSubtermProperty r) (hdec : ∀ l r', R l r' → r r' l) :
    WellFounded (flip (Rewrites R)) := by
  classical
  refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨t, ht⟩ => ?_⟩
  have hvar : ∀ l r', R l r' → r'.varFinset ⊆ l.varFinset := fun l r' h =>
    hstab.varFinset_subset_of_rel hsub (hdec l r' h)
  -- The function symbols of the right sides of the rules form a finite set `F`.
  let F := ⋃ (l) (r') (_ : R l r'), r'.functionsIn
  have hF : F.Finite :=
    (hR.biUnion fun p _ => p.2.functionsIn_finite).subset fun _ => by simp [F]
  -- Every label along the sequence lies in the finite set `S`: a variable of `t 0`, or a function
  -- symbol of `t 0` or of the right side of a rule.
  let S : Set ((Σ n, L.Functions n) ⊕ α) :=
    Sum.inl '' ((t 0).functionsIn ∪ F) ∪ Sum.inr '' ((t 0).varFinset : Set α)
  have hS : S.Finite :=
    (((t 0).functionsIn_finite.union hF).image _).union ((t 0).varFinset.finite_toSet.image _)
  have hsym : ∀ k, (t k).functionsIn ⊆ (t 0).functionsIn ∪ F ∧
      (t k).varFinset ⊆ (t 0).varFinset := by
    intro k
    induction k with
    | zero => exact ⟨Set.subset_union_left, subset_rfl⟩
    | succ k ih =>
      exact ⟨((ht k).functionsIn_subset hvar).trans (Set.union_subset ih.1 Set.subset_union_right),
        ((ht k).varFinset_subset hvar).trans ih.2⟩
  have hlab : ∀ k, ∀ a ∈ (t k).toPlaneTree.labels, a ∈ S := by
    rintro k (f | x) ha
    · exact .inl ⟨f, (hsym k).1 (inl_mem_labels_toPlaneTree.1 ha), rfl⟩
    · exact .inr ⟨x, (hsym k).2 (inr_mem_labels_toPlaneTree.1 ha), rfl⟩
  -- Labels are compared by equality on `S`, all labels outside `S` being identified; by
  -- Kruskal's theorem, two trees along the sequence embed for this well-quasi-order.
  have : Finite S := hS.to_subtype
  let e : (Σ n, L.Functions n) ⊕ α → Option S := fun a => if h : a ∈ S then some ⟨a, h⟩ else none
  have hq : WellQuasiOrdered (InvImage (· = ·) e) := fun g =>
    Finite.wellQuasiOrdered (· = ·) fun k => e (g k)
  obtain ⟨i, j, hij, he⟩ :=
    (PlaneTree.wellQuasiOrdered_embeds_iff _).2 hq fun k => (t k).toPlaneTree
  refine not_embeds_toPlaneTree_of_rel hmono hsub
    (Nat.rel_of_forall_rel_succ_of_lt (Function.swap r) (f := t)
      (fun k => (ht k).rel hmono hstab hdec) hij)
    (he.imp_of_mem_labels fun a _ b hb hab => ?_)
  -- On the labels of `t j`, which lie in `S`, the comparison is equality.
  simp only [InvImage, e, hlab j b hb, ↓reduceDIte] at hab
  split_ifs at hab
  simpa using hab

end TauCeti
