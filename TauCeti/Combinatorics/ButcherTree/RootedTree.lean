/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Basic
public import TauCeti.Order.Sigma
public import TauCeti.Order.SuccPred.Sigma
public import TauCeti.Order.SuccPred.Tree
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.WithTopBot

/-!
# Butcher trees as finite orders

A vertex is below another vertex when it is an ancestor of that vertex. The root is the
least element, and the vertices above each cover of the root form an immediate subtree.
In this description the ordering of siblings disappears, but two isomorphic subtrees
attached to the same root still give two distinct covers.

`TauCeti.ButcherTree.equivFiniteRootedTree` identifies unordered trees with finite
Mathlib rooted trees up to order isomorphism. The number of vertices is the order of the
Butcher tree, and the children correspond bijectively to the immediate subtrees.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*,
  2nd ed., Springer, 1993, Definitions II.2.4–2.5 and II.2.12.
* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed.,
  Springer, 2006, Definition III.1.1.
-/

public section

noncomputable section

namespace TauCeti

namespace OrderedTree

open Classical in
/-- The finite ancestry order of an ordered tree. At each node we adjoin a new least
element to the disjoint sum of the orders of the children. -/
def toFiniteRootedTree : OrderedTree → {T : RootedTree.{0} // Finite T}
  | node m ch =>
    let T := fun i ↦ toFiniteRootedTree (ch i)
    letI (i : Fin m) : Finite (T i).val := (T i).property
    ⟨{ α := WithBot (Σ i : Fin m, (T i).val) }, inferInstance⟩

open Classical in
/-- At a node, the root is the new bottom and each other vertex pairs a child index
with a vertex of that child's tree. -/
theorem toFiniteRootedTree_node (m : ℕ) (ch : Fin m → OrderedTree) :
    (node m ch).toFiniteRootedTree =
      letI (i : Fin m) : Finite (ch i).toFiniteRootedTree.val := (ch i).toFiniteRootedTree.property
      ⟨{ α := WithBot (Σ i, (ch i).toFiniteRootedTree.val) }, inferInstance⟩ := (rfl)

/-- Realizing a tree as an order preserves its number of vertices. -/
@[simp] theorem card_toFiniteRootedTree (τ : OrderedTree) :
    Nat.card τ.toFiniteRootedTree.val = τ.order := by
  induction τ with
  | node m ch ih =>
    have : ∀ i, Finite (ch i).toFiniteRootedTree.val :=
      fun i ↦ (ch i).toFiniteRootedTree.property
    rw [toFiniteRootedTree_node, order_node]
    -- The carrier of the new root and the disjoint sum is an option type.
    exact (Finite.card_option (α := Σ i, (ch i).toFiniteRootedTree.val)).trans
      (by simp [Nat.card_sigma, ih, add_comm])

/-- An order isomorphism out of a node amounts to matching its children bijectively
with the immediate subtrees of the target, up to order isomorphism. -/
theorem nonempty_orderIso_toFiniteRootedTree_node_iff (m : ℕ) (ch : Fin m → OrderedTree)
    (T : RootedTree) :
    Nonempty ((node m ch).toFiniteRootedTree.val ≃o T) ↔
      ∃ r : Fin m ≃ T.subtrees, ∀ i,
        Nonempty ((ch i).toFiniteRootedTree.val ≃o SubRootedTree.coeTree (r i).val) := by
  rw [toFiniteRootedTree_node]
  exact RootedTree.nonempty_orderIso_withBotSigma_iff (α := fun i ↦ (ch i).toFiniteRootedTree.val)

/-- The indices at a node enumerate the immediate subtrees of its ancestry order. -/
theorem exists_equiv_subtrees_toFiniteRootedTree_node (m : ℕ) (ch : Fin m → OrderedTree) :
    ∃ r : Fin m ≃ (node m ch).toFiniteRootedTree.val.subtrees, ∀ i,
      Nonempty ((ch i).toFiniteRootedTree.val ≃o SubRootedTree.coeTree (r i).val) :=
  (nonempty_orderIso_toFiniteRootedTree_node_iff m ch _).mp ⟨OrderIso.refl _⟩

/-- A reordering at any vertex preserves the ancestry order up to isomorphism. -/
theorem Swap.nonempty_orderIso_toFiniteRootedTree {τ υ : OrderedTree} (h : Swap τ υ) :
    Nonempty (τ.toFiniteRootedTree.val ≃o υ.toFiniteRootedTree.val) := by
  induction h with
  | @perm m ch e =>
    let T := (node m ch).toFiniteRootedTree.val
    obtain ⟨r, hr⟩ := exists_equiv_subtrees_toFiniteRootedTree_node m ch
    have h' := (nonempty_orderIso_toFiniteRootedTree_node_iff m (ch ∘ e) T).mpr
      ⟨e.trans r, fun i ↦ hr (e i)⟩
    exact ⟨h'.some.symm⟩
  | @child m ch i υ _ ih =>
    let T := (node m ch).toFiniteRootedTree.val
    obtain ⟨r, hr⟩ := exists_equiv_subtrees_toFiniteRootedTree_node m ch
    suffices Nonempty ((node m (Function.update ch i υ)).toFiniteRootedTree.val ≃o T) from
      ⟨this.some.symm⟩
    refine (nonempty_orderIso_toFiniteRootedTree_node_iff ..).mpr ⟨r, fun j ↦ ?_⟩
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨ih.some.symm.trans (hr i).some⟩
    · rw [Function.update_of_ne h]
      exact hr j

private theorem mk_eq_of_nonempty_orderIso_toFiniteRootedTree {τ υ : OrderedTree}
    (h : Nonempty (τ.toFiniteRootedTree.val ≃o υ.toFiniteRootedTree.val)) :
    ButcherTree.mk τ = ButcherTree.mk υ := by
  induction τ generalizing υ with
  | node m ch ih =>
    obtain ⟨n, d⟩ := υ
    obtain ⟨r, hr⟩ := (nonempty_orderIso_toFiniteRootedTree_node_iff ..).mp h
    obtain ⟨s, hs⟩ := exists_equiv_subtrees_toFiniteRootedTree_node n d
    let e := r.trans s.symm
    have he (i) : ButcherTree.mk (ch i) = ButcherTree.mk (d (e i)) := by
      have hi := hs (e i)
      rw [show s (e i) = r i from s.apply_symm_apply _] at hi
      exact ih i ⟨(hr i).some.trans hi.some.symm⟩
    simp only [ButcherTree.mk_node, ButcherTree.node_inj, ← Fin.univ_val_map]
    rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
    exact congrArg (fun f ↦ Finset.univ.val.map f) (funext he)

/-- Every finite rooted tree is realized by an ordering of its children at each vertex. -/
theorem exists_nonempty_orderIso_toFiniteRootedTree (T : RootedTree) [hT : Finite T] :
    ∃ τ : OrderedTree, Nonempty (τ.toFiniteRootedTree.val ≃o T) := by
  induction T using WellFounded.induction (measure (fun T : RootedTree ↦ Nat.card T)).wf
      generalizing hT with
  | h T ih =>
    let r := (Finite.equivFin T.subtrees).symm
    have h (i) := ih (SubRootedTree.coeTree (r i).val) (RootedTree.card_subtree_lt (r i))
    choose ch hch using h
    exact ⟨node _ ch, (nonempty_orderIso_toFiniteRootedTree_node_iff ..).mpr ⟨r, hch⟩⟩

end OrderedTree

namespace ButcherTree

private theorem class_out_mk (τ : OrderedTree) :
    Quotient.mk finiteRootedTreeSetoid (mk τ).out.toFiniteRootedTree =
      Quotient.mk _ τ.toFiniteRootedTree :=
  apply_out_mk_of_swap (fun t ↦ Quotient.mk finiteRootedTreeSetoid t.toFiniteRootedTree)
    (fun _ _ h ↦
      Quotient.sound (finiteRootedTreeSetoid_apply.mpr h.nonempty_orderIso_toFiniteRootedTree)) τ

/-- Unordered trees correspond to isomorphism classes of finite rooted ancestry orders. -/
def equivFiniteRootedTree : ButcherTree ≃ Quotient finiteRootedTreeSetoid :=
  Equiv.ofBijective (fun t ↦ Quotient.mk _ t.out.toFiniteRootedTree) (by
    constructor
    · intro t u h
      have h' := OrderedTree.mk_eq_of_nonempty_orderIso_toFiniteRootedTree
        (finiteRootedTreeSetoid_apply.mp (Quotient.exact h))
      simpa only [mk_out] using h'
    · intro q
      induction q using Quotient.inductionOn with
      | _ T =>
        have := T.property
        obtain ⟨τ, hτ⟩ := OrderedTree.exists_nonempty_orderIso_toFiniteRootedTree T.val
        exact ⟨mk τ, (class_out_mk τ).trans (Quotient.sound (finiteRootedTreeSetoid_apply.mpr hτ))⟩)

@[simp] theorem equivFiniteRootedTree_mk (τ : OrderedTree) :
    equivFiniteRootedTree (mk τ) = Quotient.mk _ τ.toFiniteRootedTree :=
  class_out_mk τ

/-- Recovering a tree from its ancestry order forgets the ordering of siblings. -/
@[simp] theorem equivFiniteRootedTree_symm_mk (τ : OrderedTree) :
    equivFiniteRootedTree.symm (Quotient.mk _ τ.toFiniteRootedTree) = mk τ :=
  equivFiniteRootedTree.symm_apply_eq.mpr (equivFiniteRootedTree_mk τ).symm

/-- The Butcher tree of a finite rooted tree has one vertex for each element of the order. -/
@[simp] theorem order_equivFiniteRootedTree_symm (T : {T : RootedTree.{0} // Finite T}) :
    (equivFiniteRootedTree.symm (Quotient.mk _ T)).order = Nat.card T.val := by
  obtain ⟨τ, hτ⟩ := mk_surjective (equivFiniteRootedTree.symm (Quotient.mk _ T))
  have h := equivFiniteRootedTree.eq_symm_apply.mp hτ
  rw [equivFiniteRootedTree_mk, Quotient.eq, finiteRootedTreeSetoid_apply] at h
  rw [← hτ, order_mk, ← OrderedTree.card_toFiniteRootedTree]
  exact Nat.card_congr h.some.toEquiv

/-- The order of an unordered tree is the number of vertices in any representing order. -/
theorem order_eq_card_of_equivFiniteRootedTree_eq {t : ButcherTree}
    {T : {T : RootedTree.{0} // Finite T}} (h : equivFiniteRootedTree t = Quotient.mk _ T) :
    t.order = Nat.card T.val := by
  rw [← Equiv.eq_symm_apply] at h
  rw [h, order_equivFiniteRootedTree_symm]

/-- A finite rooted tree represents a node exactly when its immediate subtrees match
the children of the node bijectively, with each child in the corresponding class. -/
theorem equivFiniteRootedTree_mk_node_eq_iff (m : ℕ) (ch : Fin m → OrderedTree)
    (T : {T : RootedTree.{0} // Finite T}) :
    equivFiniteRootedTree (mk (.node m ch)) = Quotient.mk _ T ↔
      ∃ r : Fin m ≃ T.val.subtrees, ∀ i, equivFiniteRootedTree (mk (ch i)) =
        Quotient.mk _ ⟨SubRootedTree.coeTree (r i).val,
          by have := T.property; exact Subtype.finite⟩ := by
  simp only [equivFiniteRootedTree_mk, Quotient.eq, finiteRootedTreeSetoid_apply]
  exact OrderedTree.nonempty_orderIso_toFiniteRootedTree_node_iff m ch T.val

/-- There is a bijection from Butcher trees to finite rooted trees up to order isomorphism
that sends order to vertex count and matches children bijectively with immediate subtrees. -/
theorem exists_equiv_finiteRootedTree :
    ∃ e : ButcherTree ≃ Quotient finiteRootedTreeSetoid,
      (∀ (t : ButcherTree) (T : {T : RootedTree.{0} // Finite T}),
        e t = Quotient.mk _ T → t.order = Nat.card T.val) ∧
      ∀ (m : ℕ) (ch : Fin m → OrderedTree) (T : {T : RootedTree.{0} // Finite T}),
        e (mk (.node m ch)) = Quotient.mk _ T →
          ∃ r : Fin m ≃ T.val.subtrees, ∀ i, e (mk (ch i)) =
            Quotient.mk _ ⟨SubRootedTree.coeTree (r i).val,
              by have := T.property; exact Subtype.finite⟩ :=
  ⟨equivFiniteRootedTree, fun _ _ h ↦ order_eq_card_of_equivFiniteRootedTree_eq h,
    fun m ch T ↦ (equivFiniteRootedTree_mk_node_eq_iff m ch T).mp⟩

/-- A finite rooted tree represents a node exactly when its immediate subtrees give
the multiset of children, counting isomorphic subtrees with their multiplicities. -/
theorem equivFiniteRootedTree_node_eq_iff (s : Multiset ButcherTree)
    (T : {T : RootedTree.{0} // Finite T}) [Fintype T.val.subtrees] :
    equivFiniteRootedTree (node s) = Quotient.mk _ T ↔
      s = Finset.univ.val.map fun x : T.val.subtrees ↦
        equivFiniteRootedTree.symm (Quotient.mk _ ⟨SubRootedTree.coeTree x.val,
          by have := T.property; exact Subtype.finite⟩) := by
  obtain ⟨⟨m, ch⟩, h⟩ := mk_surjective (equivFiniteRootedTree.symm (Quotient.mk _ T))
  obtain ⟨r, hr⟩ := (equivFiniteRootedTree_mk_node_eq_iff m ch T).mp
    (equivFiniteRootedTree.eq_symm_apply.mp h)
  rw [← Equiv.eq_symm_apply, ← h, mk_node, node_inj, ← Fin.univ_val_map,
    ← Multiset.map_univ_val_equiv r, Multiset.map_map]
  simp only [← Equiv.eq_symm_apply] at hr
  simp only [Function.comp_def, hr]

end ButcherTree

/-- The ancestry order forgets exactly the ordering of siblings. -/
@[simp] theorem OrderedTree.nonempty_orderIso_toFiniteRootedTree_iff (τ υ : OrderedTree) :
    Nonempty (τ.toFiniteRootedTree.val ≃o υ.toFiniteRootedTree.val) ↔
      ButcherTree.mk τ = ButcherTree.mk υ := by
  rw [← ButcherTree.equivFiniteRootedTree.apply_eq_iff_eq,
    ButcherTree.equivFiniteRootedTree_mk, ButcherTree.equivFiniteRootedTree_mk,
    Quotient.eq, finiteRootedTreeSetoid_apply]

end TauCeti
