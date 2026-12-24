/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sym
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Unordered pairs moved by a permutation

We bound the number of non-diagonal unordered pairs moved by a permutation from below
in terms of the size of its support.
-/

public section

open Finset

namespace Equiv.Perm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A permutation moving `m` points moves at least `m (n - 3) / 2` pairs of distinct vertices:
the pairs `s(x, y)` with `σ x ≠ x` and `y ∉ {x, σ x, σ⁻¹ x}`. -/
theorem card_supportFinset_mul_le_card_moved_sym2 (σ : Perm V) :
    #σ.supportFinset * (Fintype.card V - 3) ≤
      2 * #{e : Sym2 V | ¬e.IsDiag ∧ Sym2.map σ e ≠ e} := by
  set O := σ.supportFinset.sigma fun x ↦ ({y | y ≠ x ∧ y ≠ σ x ∧ σ y ≠ x} : Finset V)
  have hO : #σ.supportFinset * (Fintype.card V - 3) ≤ #O := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ ↦ ?_
    have h3 : #({x, σ x, σ.symm x} : Finset V) ≤ 3 := card_le_three
    have hsub : univ \ {x, σ x, σ.symm x} ⊆ ({y | y ≠ x ∧ y ≠ σ x ∧ σ y ≠ x} : Finset V) := by
      intro y hy
      simp only [Finset.mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hy
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hy.1, hy.2.1, fun h ↦ hy.2.2 (by rw [← h, symm_apply_apply])⟩
    have := card_le_card_sdiff_add_card (s := univ) (t := {x, σ x, σ.symm x})
    rw [card_univ] at this
    have := card_le_card hsub
    omega
  refine hO.trans ((card_le_mul_card_image (f := fun p : (_ : V) × V ↦ s(p.1, p.2)) O 2 ?_).trans
    (Nat.mul_le_mul_left 2 (card_le_card ?_)))
  · intro a _
    induction a using Sym2.ind with
    | _ u v =>
      refine (card_le_card (t := {⟨u, v⟩, ⟨v, u⟩}) ?_).trans card_le_two
      rintro ⟨x, y⟩ h
      simp only [mem_filter, Sym2.eq_iff] at h
      rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 he
    simp only [O, mem_sigma, Perm.mem_supportFinset_iff, mem_filter, mem_univ, true_and] at hxy
    simp only [mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff, Sym2.map_mk, ne_eq,
      Sym2.eq_iff, not_or, not_and]
    exact ⟨Ne.symm hxy.2.1, fun h ↦ absurd h hxy.1, fun h ↦ absurd h (Ne.symm hxy.2.2.1)⟩

end Equiv.Perm
