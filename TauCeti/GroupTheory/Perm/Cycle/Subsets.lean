/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Basic
public import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.SymmDiff

/-!
# Cancellation over invariant subsets

In characteristic two, the sum of a constant over the invariant subsets of a permutation
containing a distinguished point is that constant if the permutation is transitive,
and zero otherwise. In the latter case, toggling an orbit disjoint from the distinguished
point pairs the subsets. Fixed points of the permutation count as singleton orbits.

This cancellation isolates single-cycle terms in complementary principal-minor expansions,
as in J. W. Moon, *Topics on Tournaments* (1968), proof of Theorem 14, pp. 28–31.
-/

public section

open Finset
open scoped symmDiff

namespace Equiv.Perm

variable {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R] [CharP R 2]

open Classical in
/-- In characteristic two, invariant subsets containing a distinguished point contribute
once for a transitive permutation and cancel in pairs for every other permutation.
The identity on a singleton is transitive in the sense of `IsCycleOn`. -/
theorem sum_filter_mem_invariant (σ : Perm V) (v : V) (a : R) :
    (∑ s : Finset V with v ∈ s ∧ ∀ x, σ x ∈ s ↔ x ∈ s, a) =
      if σ.IsCycleOn _root_.Set.univ then a else 0 := by
  classical
  by_cases hc : σ.IsCycleOn _root_.Set.univ
  · rw [ite_eq_left hc]
    have hs (s : Finset V) :
        (v ∈ s ∧ ∀ x, σ x ∈ s ↔ x ∈ s) ↔ s = univ := by
      refine ⟨fun ⟨hv, hi⟩ => eq_univ_of_forall fun x => ?_, ?_⟩
      · have heq := (hc.2 (_root_.Set.mem_univ v) (_root_.Set.mem_univ x)).apply_eq_of_apply_eq
          (f := fun y => y ∈ s) (fun y => propext (hi y))
        exact heq ▸ hv
      · rintro rfl
        simp
    simp only [sum_filter]
    simp_rw [hs]
    simp
  · rw [ite_eq_right hc, sum_filter]
    obtain ⟨w, hw⟩ : ∃ w, ¬σ.SameCycle v w := by
      by_contra! h
      exact hc ⟨_root_.Set.bijOn_univ.mpr σ.bijective, fun x _ y _ => (h x).symm.trans (h y)⟩
    let t : Finset V := univ.filter (σ.SameCycle w)
    have hvt : v ∉ t := by simpa [t, sameCycle_comm] using hw
    have hwt : w ∈ t := by simp [t, SameCycle.refl]
    have ht (x : V) : σ x ∈ t ↔ x ∈ t := by simp [t]
    have hi (s : Finset V) :
        (v ∈ s ∆ t ∧ ∀ x, σ x ∈ s ∆ t ↔ x ∈ s ∆ t) ↔
          (v ∈ s ∧ ∀ x, σ x ∈ s ↔ x ∈ s) := by
      simp only [mem_symmDiff, hvt, not_false_eq_true, and_true, false_and, or_false]
      constructor
      · rintro ⟨hv, h⟩
        exact ⟨hv, fun x => by have := h x; have := ht x; tauto⟩
      · rintro ⟨hv, h⟩
        exact ⟨hv, fun x => by have := h x; have := ht x; tauto⟩
    apply sum_ninvolution (fun s => s ∆ t)
    · intro s
      simp only [hi]
      split_ifs <;> simp [CharTwo.add_self_eq_zero]
    · intro s _ heq
      have := congrArg (w ∈ ·) heq
      simp only [mem_symmDiff, hwt, not_true_eq_false, and_false, true_and, false_or] at this
      tauto
    · simp
    · intro s
      simp

end Equiv.Perm
