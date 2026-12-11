/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Hamiltonian.Basic
public import TauCeti.Combinatorics.Digraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.RowCol
import TauCeti.GroupTheory.Perm.List
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Counting spanning paths by rooted cyclic permutations

A spanning path on a nonempty vertex type determines a cyclic permutation by joining its last
vertex to its first. Marking the first vertex records which arc is omitted. This gives the
spanning-path count as a sum of products of entries of adjacency matrices with one column
replaced by ones. The formula applies to arbitrary digraphs, with or without loops.

The column convention follows J. W. Moon, *Topics on Tournaments* (1968), proof of Theorem 14,
pp. 28–31: the factor at `x` is the arc from `σ x` to `x`, so the list follows `σ⁻¹`.
-/

public section

open Equiv Finset Matrix

namespace Digraph

/-- A digraph on at most one vertex has exactly one spanning path, including the empty path
when the vertex type is empty. -/
@[simp]
theorem card_isSpanningPath_of_subsingleton {W : Type*} [Subsingleton W] (D : Digraph W) :
    Nat.card {l : List W // D.IsSpanningPath l} = 1 := by
  obtain ⟨l, hl⟩ := Digraph.exists_isSpanningPath (D := D)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨l, hl⟩, ?_⟩
  rintro ⟨m, hm⟩
  exact Subtype.ext (List.ext_getElem (hm.length_eq.trans hl.length_eq.symm)
    (fun _ _ _ => Subsingleton.elim _ _))

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] (D : Digraph V)

private def rootedCyclePath
    (q : {q : V × Perm V // q.2.IsCycleOn Set.univ ∧
      ∀ x, x ≠ q.1 → D.Adj (q.2 x) x}) : {l : List V // D.IsSpanningPath l} := by
  let σ := q.val.2
  let k := q.val.1
  have hc := q.property.1.inv
  have hk : k ∈ (σ⁻¹).support := Perm.mem_support.mpr
    (hc.apply_ne Set.nontrivial_univ (Set.mem_univ k))
  refine ⟨(σ⁻¹).toList k, Perm.nodup_toList _ _, fun x => ?_, ?_⟩
  · exact Perm.mem_toList_iff.mpr ⟨hc.2 (Set.mem_univ _) (Set.mem_univ _), hk⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hne : ((σ⁻¹).toList k)[i + 1] ≠ k := by
      intro heq
      have heq' := heq.trans (Perm.toList_getElem_zero _ _ hk).symm
      have := (Perm.nodup_toList (σ⁻¹) k).getElem_inj_iff.mp heq'
      omega
    have hstep : σ (((σ⁻¹).toList k)[i + 1]) = ((σ⁻¹).toList k)[i] := by
      simp only [Perm.getElem_toList, pow_succ', Perm.mul_apply, Perm.inv_def,
        Equiv.apply_symm_apply]
    exact hstep ▸ q.property.2 _ hne

private theorem rootedCyclePath_bijective : Function.Bijective (rootedCyclePath D) := by
  constructor
  · intro q r h
    have hq := q.property.1.inv
    have hr := r.property.1.inv
    have hqk := hq.apply_ne Set.nontrivial_univ (Set.mem_univ q.val.1)
    have hrk := hr.apply_ne Set.nontrivial_univ (Set.mem_univ r.val.1)
    have hl := congrArg Subtype.val h
    have hq0 := Perm.toList_getElem_zero _ _ (Perm.mem_support.mpr hqk)
    have hr0 := Perm.toList_getElem_zero _ _ (Perm.mem_support.mpr hrk)
    have hk : q.val.1 = r.val.1 := by
      exact hq0.symm.trans ((List.getElem_of_eq hl _).trans hr0)
    have hp := congrArg List.formPerm hl
    have hqc : q.val.2⁻¹.IsCycle := Perm.isCycle_iff_exists_isCycleOn.mpr
      ⟨Set.univ, Set.nontrivial_univ, hq, by simp⟩
    have hrc : r.val.2⁻¹.IsCycle := Perm.isCycle_iff_exists_isCycleOn.mpr
      ⟨Set.univ, Set.nontrivial_univ, hr, by simp⟩
    dsimp only [rootedCyclePath] at hp
    rw [Perm.formPerm_toList, Perm.formPerm_toList] at hp
    -- `toList` fixes the computable same-cycle decision procedure internally.
    have hqcy := @Perm.IsCycle.cycleOf_eq V _ _
      (fun a b => @Perm.instDecidableRelSameCycle V _ _ q.val.2⁻¹ a b) hqc hqk
    have hrcy := @Perm.IsCycle.cycleOf_eq V _ _
      (fun a b => @Perm.instDecidableRelSameCycle V _ _ r.val.2⁻¹ a b) hrc hrk
    rw [hqcy, hrcy, inv_inj] at hp
    exact Subtype.ext (Prod.ext hk hp)
  · rintro ⟨l, hl⟩
    have hn : 2 ≤ l.length := by
      rw [hl.length_eq, Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    cases l with
    | nil => simp at hn
    | cons a l =>
      have hc : (a :: l).formPerm.IsCycleOn Set.univ := by
        have hfull : {x | x ∈ a :: l} = (Set.univ : Set V) :=
          Set.eq_univ_of_forall hl.mem
        exact hfull ▸ hl.nodup.isCycleOn_formPerm
      refine ⟨⟨(a, (a :: l).formPerm⁻¹), hc.inv, ?_⟩, ?_⟩
      · exact fun x hx => (List.isChain_iff_forall_formPerm_inv hl.nodup).mp
          hl.isChain x (hl.mem x) hx
      · apply Subtype.ext
        simp only [rootedCyclePath, inv_inv]
        exact Perm.toList_formPerm_nontrivial _ hn hl.nodup

open Classical in
private theorem natCast_card_isSpanningPath_eq_sum_of_nontrivial [DecidableRel D.Adj]
    {R : Type*} [CommSemiring R] :
    (Nat.card {l : List V // D.IsSpanningPath l} : R) =
      ∑ k, ∑ σ : Perm V with σ.IsCycleOn Set.univ,
        ∏ x, ((D.adjMatrix R).updateCol k (fun _ => 1)) (σ x) x := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective (rootedCyclePath D) (rootedCyclePath_bijective D)),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]
  simp only [Fintype.sum_prod_type, sum_filter]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro σ _
  by_cases hc : σ.IsCycleOn Set.univ
  · simp only [hc, true_and, ite_true]
    have hw (x : V) : ((D.adjMatrix R).updateCol k (fun _ => 1)) (σ x) x =
        if x ≠ k → D.Adj (σ x) x then 1 else 0 := by
      simp only [updateCol_apply, adjMatrix_apply]
      split_ifs <;> simp_all
    simp only [hw, Fintype.prod_boole]
  · simp [hc]

omit [Nontrivial V] in
open Classical in
/-- The number of spanning paths of a nonempty finite digraph is the rooted single-cycle sum
of adjacency-matrix products, with the incoming arc at the root omitted. This holds over any
commutative semiring; on a singleton, the identity permutation contributes one. -/
theorem natCast_card_isSpanningPath_eq_sum [Nonempty V] [DecidableRel D.Adj]
    {R : Type*} [CommSemiring R] :
    (Nat.card {l : List V // D.IsSpanningPath l} : R) =
      ∑ k, ∑ σ : Perm V with σ.IsCycleOn Set.univ,
        ∏ x, ((D.adjMatrix R).updateCol k (fun _ => 1)) (σ x) x := by
  classical
  cases subsingleton_or_nontrivial V with
  | inr _ => exact natCast_card_isSpanningPath_eq_sum_of_nontrivial D
  | inl _ =>
    let : Inhabited V := Classical.inhabited_of_nonempty inferInstance
    let := Unique.mk' V
    simp [card_isSpanningPath_of_subsingleton, Perm.isCycleOn_of_subsingleton,
      updateCol_apply]

end Digraph
