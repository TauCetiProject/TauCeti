/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.Coxeter.Length
public import TauCeti.GroupTheory.Coxeter.Bipartite

import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Data.List.OneDegenerateOrder
import TauCeti.GroupTheory.Coxeter.Basic
import TauCeti.GroupTheory.Coxeter.Parabolic.Commute
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Coxeter elements and their conjugacy on a forest

Let `cs` be a Coxeter system with Coxeter matrix `M`. A *Coxeter element* is a product of all the
simple reflections, each exactly once, in some order. Different orders usually give different
elements, but two moves on the word preserve the conjugacy class of the product:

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

The file also contains two facts about words without repeated letters in any Coxeter system: they
are reduced, and a simple reflection commutes with the product exactly when it commutes with every
letter.

## Main results

* `CoxeterSystem.isReduced_of_nodup`: a word without repeated letters is reduced.
* `CoxeterSystem.commute_wordProd_simple_iff_of_nodup`: a simple reflection commutes with the
  product of such a word exactly when it commutes with every letter.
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

/-- A letter that does not occur in a word is not a left descent of its product. -/
theorem not_isLeftDescent_wordProd_of_notMem {l : List B} {i : B} (hi : i ∉ l) :
    ¬ cs.IsLeftDescent (cs.wordProd l) i := fun h ↦
  hi (cs.mem_of_isLeftDescent_of_mem_parabolic (J := {j | j ∈ l})
    (cs.wordProd_mem_parabolic fun _ hj ↦ hj) h)

/-- **A word without repeated letters is reduced.** -/
theorem isReduced_of_nodup {l : List B} (hl : l.Nodup) : cs.IsReduced l := by
  induction l with
  | nil => simp [IsReduced]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [IsReduced, wordProd_cons,
      cs.not_isLeftDescent_iff.mp (cs.not_isLeftDescent_wordProd_of_notMem hi), (ih hl).eq,
      List.length_cons]

/-- One direction of `commute_wordProd_simple_iff_of_nodup`, for a simple reflection that is not a
letter of the word. -/
private theorem commute_simple_of_commute_wordProd_of_notMem {l : List B} (hl : l.Nodup) {j : B}
    (hj : j ∉ l) (h : Commute (cs.wordProd l) (cs.simple j)) :
    ∀ i ∈ l, Commute (cs.simple i) (cs.simple j) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    -- The first letter is a left descent of the product, so it commutes with `s j`.
    have hij : Commute (cs.simple i) (cs.simple j) :=
      cs.commute_simple_of_isLeftDescent_of_commute (I := {k | k ∈ i :: l}) (J := {j})
        (by simpa using hj) (cs.wordProd_mem_parabolic fun _ hk ↦ hk)
        (cs.simple_mem_parabolic rfl) h (by
          rw [isLeftDescent_iff, wordProd_cons, cs.simple_mul_simple_cancel_left]
          exact (cs.not_isLeftDescent_iff.mp (cs.not_isLeftDescent_wordProd_of_notMem hi)).symm)
    have hl' : Commute (cs.wordProd l) (cs.simple j) := by
      simpa [wordProd_cons] using hij.mul_left h
    exact List.forall_mem_cons.mpr ⟨hij, ih hl (List.not_mem_of_not_mem_cons hj) hl'⟩

/-- Let `u ∈ W_I` and `v ∈ W_J` with `I` and `J` disjoint and `j ∉ J`. If `s j` commutes with
`u * s j * v`, then it commutes with `v`. -/
private theorem commute_simple_of_commute_mul_simple_mul {I J : Set B} (hIJ : Disjoint J I) {j : B}
    (hj : j ∉ J) {u v : W} (hu : u ∈ cs.parabolic I) (hv : v ∈ cs.parabolic J)
    (h : Commute (u * (cs.simple j * v)) (cs.simple j)) : Commute v (cs.simple j) := by
  have hr : v * cs.simple j * v⁻¹ = cs.simple j * u⁻¹ * cs.simple j * u * cs.simple j := calc
    _ = cs.simple j * cs.simple j * (v * cs.simple j * v⁻¹) := by simp
    _ = cs.simple j * u⁻¹ * (u * (cs.simple j * v) * cs.simple j) * v⁻¹ := by group
    _ = _ := by rw [h.eq]; group
  -- By this formula `r = v * s j * v⁻¹` lies in the parabolic subgroup of `insert j I`. The inverse
  -- of `v` is minimal in its coset modulo that subgroup, and `r * v = v * s j`, so `r` is simple.
  have hrI : v * cs.simple j * v⁻¹ ∈ cs.parabolic (insert j I) := by
    have hu' := cs.parabolic_mono (Set.subset_insert j I) hu
    have hs := cs.simple_mem_parabolic (Set.mem_insert j I)
    rw [hr]
    exact mul_mem (mul_mem (mul_mem (mul_mem hs (inv_mem hu')) hs) hu') hs
  have hlen := cs.length_mul_of_isMinimalCosetRep
    (cs.isMinimalCosetRep_of_mem_parabolic_of_disjoint (inv_mem hv)
      (Set.disjoint_insert_right.mpr ⟨hj, hIJ⟩)) (inv_mem hrI)
  rw [← mul_inv_rev, inv_mul_cancel_right, cs.length_inv, cs.length_inv, cs.length_inv] at hlen
  have hne : cs.length (v * cs.simple j * v⁻¹) ≠ 0 := by
    rw [Ne, cs.length_eq_zero_iff, conj_eq_one_iff]
    exact cs.simple_ne_one j
  have hle := cs.length_mul_le v (cs.simple j)
  rw [cs.length_simple] at hle
  obtain ⟨k, hk⟩ := cs.length_eq_one_iff.mp (show cs.length (v * cs.simple j * v⁻¹) = 1 by omega)
  -- The simple reflection `r = s k` also lies in the parabolic subgroup of `insert j J`.
  have hrJ : v * cs.simple j * v⁻¹ ∈ cs.parabolic (insert j J) := by
    have hv' := cs.parabolic_mono (Set.subset_insert j J) hv
    exact mul_mem (mul_mem hv' (cs.simple_mem_parabolic (Set.mem_insert j J))) (inv_mem hv')
  rw [hk, cs.simple_mem_parabolic_iff] at hrI hrJ
  obtain rfl : k = j := by
    by_contra hkj
    exact Set.disjoint_left.mp hIJ (hrJ.resolve_left hkj) (hrI.resolve_left hkj)
  exact mul_inv_eq_iff_eq_mul.mp hk

/-- **Commuting with a product of distinct simple reflections.** A simple reflection commutes with
the product of a word without repeated letters exactly when it commutes with every letter. -/
theorem commute_wordProd_simple_iff_of_nodup {l : List B} (hl : l.Nodup) {j : B} :
    Commute (cs.wordProd l) (cs.simple j) ↔ ∀ i ∈ l, Commute (cs.simple i) (cs.simple j) := by
  refine ⟨fun h ↦ ?_, fun h ↦ Commute.list_prod_left _ _ (by simpa using h)⟩
  by_cases hj : j ∉ l
  · exact cs.commute_simple_of_commute_wordProd_of_notMem hl hj h
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (not_not.mp hj)
  obtain ⟨h₁, h₂, hdisj⟩ := List.nodup_append'.mp hl
  obtain ⟨hj₂, h₂⟩ := List.nodup_cons.mp h₂
  -- The simple reflection `s j` commutes with the products of both parts of the word.
  rw [wordProd_append, wordProd_cons] at h
  have hv := cs.commute_simple_of_commute_mul_simple_mul (I := {i | i ∈ l₁}) (J := {i | i ∈ l₂})
    (Set.disjoint_left.mpr fun _ hi₂ hi₁ ↦ hdisj hi₁ (List.mem_cons_of_mem _ hi₂)) hj₂
    (cs.wordProd_mem_parabolic fun _ hi ↦ hi) (cs.wordProd_mem_parabolic fun _ hi ↦ hi) h
  have hu : Commute (cs.wordProd l₁) (cs.simple j) := by
    simpa only [mul_inv_cancel_right] using
      h.mul_left ((Commute.refl (cs.simple j)).mul_left hv).inv_left
  have hmem₁ := cs.commute_simple_of_commute_wordProd_of_notMem h₁
    (fun hj₁ ↦ hdisj hj₁ List.mem_cons_self) hu
  have hmem₂ := cs.commute_simple_of_commute_wordProd_of_notMem h₂ hj₂ hv
  exact List.forall_mem_append.mpr ⟨hmem₁, List.forall_mem_cons.mpr ⟨.refl _, hmem₂⟩⟩

/-- **Coxeter elements on a forest are conjugate.** If the Coxeter graph induces a forest on the
letters of a word with no repeated letter, then every rearrangement of the word spells an element
conjugate to the one it spells. In particular, when the Coxeter graph is a forest, all Coxeter
elements, the products of all the simple reflections each taken once, are conjugate. -/
theorem isConj_wordProd_of_perm {l l' : List B} (hl : l.Nodup)
    (hM : (M.graph.induce {i | i ∈ l}).IsAcyclic) (h : l.Perm l') :
    IsConj (cs.wordProd l) (cs.wordProd l') := by
  obtain ⟨S, hS, hel⟩ := List.exists_perm_isOneDegenerateOrder hM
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
