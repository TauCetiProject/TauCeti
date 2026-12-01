/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Data.Fintype.Fiber
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Counting functions with prescribed multiplicities

Functions on a finite index type with specified occurrence counts form a single orbit under
permutation of the indices. The size of the orbit is the corresponding multinomial coefficient.
-/

public section

open Finset Function
open scoped Nat

/-- The number of functions from `α` to `β` with exactly `k b` occurrences of each `b` is the
multinomial coefficient with parts `k`, provided the parts sum to the size of `α`. -/
theorem Function.natCard_occCount_eq_multinomial {α β : Type*} [Finite α] [Fintype β]
    (k : β → ℕ) (hk : ∑ b, k b = Nat.card α) :
    Nat.card {f : α → β // ∀ b, occCount f b = k b} = Nat.multinomial univ k := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at hk
  let s := univ.filter (fun f : α → β ↦ ∀ b, occCount f b = k b)
  have hmem : k ∈ piAntidiag univ (Fintype.card α) :=
    mem_piAntidiag.mpr ⟨hk, fun _ _ ↦ mem_univ _⟩
  have h := TauCeti.sum_natCard_fiberSubgroup_smul (α := α) (fun a ↦ if a = k then 1 else 0)
  have hlhs (f : α → β) :
      Nat.card (TauCeti.fiberSubgroup f) • (if (fun b ↦ #{a | f a = b}) = k then 1 else 0) =
        if f ∈ s then ∏ b, (k b)! else 0 := by
    have hc (b : β) : #{a | f a = b} = occCount f b := (occCount_eq_card_filter f b).symm
    simp only [s, mem_filter, mem_univ, true_and, funext_iff, hc]
    split_ifs with hf
    · simp only [nsmul_eq_mul, Nat.cast_id, mul_one, TauCeti.natCard_fiberSubgroup, hc, hf]
    · exact smul_zero _
  simp only [hlhs, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, sum_ite_eq', hmem,
    ite_true, mul_one] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < ∏ b, (k b)!)
  rw [h, mul_comm, Nat.multinomial_spec, hk]
