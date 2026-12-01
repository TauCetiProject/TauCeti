/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.Coxeter.Bipartite

import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Data.List.OneDegenerateOrder
import TauCeti.GroupTheory.Coxeter.Basic
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Lengths and conjugacy of Coxeter elements

Let `cs` be a Coxeter system with Coxeter matrix `M`. Since every duplicate-free word in the simple
reflections is reduced (`CoxeterSystem.isReduced_of_nodup`), every *Coxeter element*—a product of
all the simple reflections, each taken once—has Coxeter length `Fintype.card B`
(`CoxeterSystem.length_wordProd_eq_card`, `CoxeterSystem.length_bipartiteCoxeterElement`), and each
colour-class product has length equal to the size of its colour class
(`CoxeterSystem.length_colorClassProd`).

Different orders of the simple reflections usually give different Coxeter elements, but two moves on
the word preserve the conjugacy class of the product:

* moving the first letter to the end conjugates the product by that simple reflection, and more
  generally rotating a word `l₁ ++ l₂` to `l₂ ++ l₁` conjugates the product
  (`CoxeterSystem.isConj_wordProd_append_comm`);
* exchanging two adjacent letters that are not joined in the Coxeter graph does not change the
  product, since the corresponding simple reflections commute.

When the Coxeter graph is a forest, as it is for every finite Weyl group, these two moves connect
any two orderings of the simple reflections (`List.eq_of_isOneDegenerateOrder`): peeling off letters
joined to at most one remaining letter lists the letters in a one-degenerate order, in which each
letter is joined to at most one earlier letter (`List.exists_perm_isOneDegenerateOrder`). Hence
**all Coxeter elements of a Coxeter system whose Coxeter graph is a forest are conjugate**
(`CoxeterSystem.isConj_wordProd_of_perm`), and each of them is conjugate to the bipartite Coxeter
element of any two-colouring of the Coxeter graph
(`CoxeterSystem.isConj_wordProd_bipartiteCoxeterElement`). So the order of a Coxeter element and its
eigenvalues in any linear representation depend only on the Coxeter system. The statement only uses
the graph induced on the letters of the word, so it also applies to the products of the simple
reflections of any subset of the indices on which the Coxeter graph is a forest.

The hypothesis on the graph cannot simply be dropped: for the affine Coxeter system of type
`Ã₂`, whose Coxeter graph is a triangle, the Coxeter elements `s₁ s₂ s₃` and `s₁ s₃ s₂` are not
conjugate.

## Main results

* `CoxeterSystem.isReduced_of_nodup`, `CoxeterSystem.length_wordProd_of_nodup`, and
  `CoxeterSystem.wordProd_ne_one_of_nodup`: a word without repeated letters is reduced, so its
  product has Coxeter length equal to the word length and is nontrivial when the word is nonempty.
* `CoxeterSystem.length_wordProd_eq_card`, `CoxeterSystem.length_colorClassProd`,
  `CoxeterSystem.length_bipartiteCoxeterElement`, `CoxeterSystem.bipartiteCoxeterElement_ne_one`,
  and `CoxeterSystem.one_lt_orderOf_bipartiteCoxeterElement`: lengths of Coxeter words,
  colour-class products, and bipartite Coxeter elements, and nontriviality on a nonempty index type.
* `CoxeterSystem.isConj_wordProd_of_perm`: if the Coxeter graph induced on the letters of a word
  without repeated letters is a forest, every rearrangement of the word spells a conjugate element.
* `CoxeterSystem.isConj_wordProd_bipartiteCoxeterElement`: on a forest, every Coxeter element is
  conjugate to the bipartite Coxeter element.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. V, §6, no. 1, Lemma 1.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  § 3.16.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Lengths of Coxeter elements and colour-class products -/

/-- **Every word without repeated letters in a Coxeter system is reduced.** -/
theorem isReduced_of_nodup {l : List B} (hl : l.Nodup) :
    cs.IsReduced l := by
  classical
  obtain ⟨σ, hsub, hred, hprod⟩ := cs.exists_isReduced_sublist l
  suffices σ = l by rwa [this] at hred
  refine hsub.eq_of_length_le ?_
  rw [← List.toFinset_card_of_nodup hl, ← List.toFinset_card_of_nodup (hsub.nodup hl)]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [List.mem_toFinset] at hi ⊢; by_contra hiσ; obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hi
  obtain ⟨-, hl₂', hdisj⟩ := List.nodup_append.mp hl; rw [List.nodup_cons] at hl₂'
  let J : Set B := {j | j ≠ i}
  have hsi : cs.simple i =
      (cs.wordProd l₁)⁻¹ * cs.wordProd (l₁ ++ i :: l₂) * (cs.wordProd l₂)⁻¹ := by
    simp [wordProd_append, wordProd_cons, mul_assoc]
  exact (cs.simple_mem_parabolic_iff (J := J)).mp (by
    rw [hsi]
    exact mul_mem (mul_mem (inv_mem <| cs.wordProd_mem_parabolic (J := J) fun j hj hji ↦
      hdisj j hj i List.mem_cons_self hji) (hprod ▸ cs.wordProd_mem_parabolic
        fun j hj hji ↦ hiσ (hji ▸ hj))) (inv_mem <| cs.wordProd_mem_parabolic (J := J)
          fun j hj hji ↦ hl₂'.1 (hji ▸ hj))) rfl

/-- The Coxeter length of the product of a duplicate-free word is the length of the word. -/
theorem length_wordProd_of_nodup {l : List B} (hl : l.Nodup) :
    cs.length (cs.wordProd l) = l.length :=
  (cs.isReduced_of_nodup hl).eq

/-- A nonempty word without repeated letters spells a nontrivial element of the Coxeter group. -/
theorem wordProd_ne_one_of_nodup {l : List B} (hl : l.Nodup) (hlne : l ≠ []) :
    cs.wordProd l ≠ 1 :=
  fun h1 ↦ hlne (List.eq_nil_of_length_eq_zero ((cs.length_wordProd_of_nodup hl).symm.trans
    (by simp [h1])))

/-- **Every Coxeter element has Coxeter length equal to the rank `Fintype.card B`.** -/
theorem length_wordProd_eq_card [Fintype B] {l : List B} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) :
    cs.length (cs.wordProd l) = Fintype.card B := by
  classical
  rw [cs.length_wordProd_of_nodup hl, ← List.toFinset_card_of_nodup hl]
  exact congrArg Finset.card (Finset.ext fun i ↦ by simp [hl' i])

/-- The Coxeter length of a colour-class product is the cardinality of that colour class. -/
@[simp] theorem length_colorClassProd [Fintype B] (c : M.graph.Coloring Bool) (x : Bool) :
    cs.length (cs.colorClassProd c x) = (Finset.univ.filter fun i ↦ c i = x).card := by
  classical
  let s := Finset.univ.filter fun i ↦ c i = x
  rw [← cs.wordProd_eq_colorClassProd c (Finset.nodup_toList s) (by simp [s]),
    cs.length_wordProd_of_nodup (Finset.nodup_toList s), Finset.length_toList]

/-- The Coxeter length of a bipartite Coxeter element is the rank `Fintype.card B`. -/
@[simp] theorem length_bipartiteCoxeterElement [Fintype B] (c : M.graph.Coloring Bool) :
    cs.length (cs.bipartiteCoxeterElement c) = Fintype.card B := by
  obtain ⟨_, _, -, -, hnd, hmem, heq⟩ := cs.exists_wordProd_eq_bipartiteCoxeterElement c; rw [← heq]
  exact cs.length_wordProd_eq_card hnd hmem

/-- On a nonempty index type, a bipartite Coxeter element is nontrivial. -/
@[simp]
theorem bipartiteCoxeterElement_ne_one [Fintype B] [Nonempty B] (c : M.graph.Coloring Bool) :
    cs.bipartiteCoxeterElement c ≠ 1 := fun h1 ↦
  Fintype.card_ne_zero ((cs.length_bipartiteCoxeterElement c).symm.trans (by simp [h1]))

/-- A finite-order bipartite Coxeter element on a nonempty index type has order strictly greater
than `1`. -/
theorem one_lt_orderOf_bipartiteCoxeterElement [Fintype B] [Nonempty B]
    (c : M.graph.Coloring Bool) (hc : IsOfFinOrder (cs.bipartiteCoxeterElement c)) :
    1 < orderOf (cs.bipartiteCoxeterElement c) :=
  Nat.lt_of_le_of_ne hc.orderOf_pos
    (Ne.symm (orderOf_eq_one_iff.not.mpr (cs.bipartiteCoxeterElement_ne_one c)))

/-! ### Conjugacy of Coxeter elements on a forest -/

/-- **Coxeter elements on a forest are conjugate.** If the Coxeter graph induces a forest on the
letters of a word with no repeated letter, then every rearrangement of the word spells an element
conjugate to the one it spells. In particular, when the Coxeter graph is a forest, all Coxeter
elements, the products of all the simple reflections each taken once, are conjugate. -/
theorem isConj_wordProd_of_perm {l l' : List B} (hl : l.Nodup)
    (hM : (M.graph.induce {i | i ∈ l}).IsAcyclic) (h : l.Perm l') :
    IsConj (cs.wordProd l) (cs.wordProd l') := by
  obtain ⟨S, hS, hel⟩ := List.exists_perm_isOneDegenerateOrder hl hM
  rw [← ConjClasses.mk_eq_mk_iff_isConj]
  refine List.eq_of_isOneDegenerateOrder (fun _ _ h ↦ h.symm) (hS.nodup_iff.mpr hl) hel
    (fun l ↦ ConjClasses.mk (cs.wordProd l)) (fun l l' _ hce ↦ ?_)
    (fun a t _ ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr (cs.isConj_wordProd_append_comm [a] t))
    hS.symm (h.symm.trans hS.symm)
  obtain ⟨hp, hce⟩ := List.commEquiv_iff.mp hce
  exact congrArg ConjClasses.mk (List.prod_map_eq_of_perm _ hp fun x y hxy hyx ↦
    cs.commute_simple_of_not_adj (hce x y hxy hyx))

/-- **On a forest, every Coxeter element is conjugate to the bipartite Coxeter element.** If the
Coxeter graph is a forest, the product of all the simple reflections, each exactly once and in any
order, is conjugate to the bipartite Coxeter element of any two-colouring of the Coxeter graph. -/
theorem isConj_wordProd_bipartiteCoxeterElement [Fintype B] (hM : M.graph.IsAcyclic)
    (c : M.graph.Coloring Bool) {l : List B} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) :
    IsConj (cs.wordProd l) (cs.bipartiteCoxeterElement c) := by
  obtain ⟨l₁, l₂, -, -, hnd, hmem, heq⟩ := cs.exists_wordProd_eq_bipartiteCoxeterElement c
  rw [← heq]
  exact cs.isConj_wordProd_of_perm hl (hM.induce _)
    ((List.perm_ext_iff_of_nodup hl hnd).mpr fun i ↦ iff_of_true (hl' i) (hmem i))

end CoxeterSystem
