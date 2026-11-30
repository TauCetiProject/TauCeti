/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Data.Fintype.Fiber
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Counting functions with prescribed multiplicities

Functions on a finite index type with specified occurrence counts form a single orbit under
permutation of the indices. The size of the orbit is the corresponding multinomial coefficient.
-/

public section

open Finset Function MulAction
open scoped Nat

/-- The number of functions from `α` to `β` with exactly `k b` occurrences of each `b` is the
multinomial coefficient with parts `k`, provided the parts sum to the size of `α`. -/
theorem Function.card_filter_occCount_eq_multinomial {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (k : β → ℕ) (hk : ∑ b, k b = Fintype.card α) :
    (univ.filter fun f : α → β ↦ ∀ b, occCount f b = k b).card = Nat.multinomial univ k := by
  classical
  let s : Multiset β := ∑ b, Multiset.replicate (k b) b
  obtain ⟨u, hu⟩ := Multiset.exists_map_univ_eq (X := α) s (by simpa [s] using hk)
  have hu' (b : β) : occCount u b = k b := by
    rw [occCount_eq_count_map_univ, hu]
    simp [s, Multiset.count_sum', Multiset.count_replicate]
  have horbit : orbit (DomMulAct (Equiv.Perm α)) u = {f | ∀ b, occCount f b = k b} := by
    ext f
    rw [mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩ b
      rw [← hu' b, occCount_def, occCount_def]
      exact Nat.card_congr (Equiv.subtypeEquiv (DomMulAct.mk.symm g) fun _ ↦ Iff.rfl)
    · intro hf
      obtain ⟨σ, hσ⟩ := exists_perm_of_occCount_eq fun b ↦ (hf b).trans (hu' b).symm
      exact ⟨DomMulAct.mk σ, hσ⟩
  let : Fintype (DomMulAct (Equiv.Perm α)) := .ofEquiv _ DomMulAct.mk
  let : Fintype (stabilizer (DomMulAct (Equiv.Perm α)) u) := .ofFinite _
  let : Fintype (orbit (DomMulAct (Equiv.Perm α)) u) := .ofFinite _
  have hstab : Fintype.card (stabilizer (DomMulAct (Equiv.Perm α)) u) = ∏ b, (k b)! := by
    let E : (stabilizer (DomMulAct (Equiv.Perm α)) u) ≃ {σ : Equiv.Perm α // u ∘ σ = u} :=
      Equiv.subtypeEquiv DomMulAct.mk.symm fun _ ↦ DomMulAct.mem_stabilizer_iff
    rw [Fintype.card_congr E, DomMulAct.stabilizer_card]
    simp only [← Nat.card_eq_fintype_card, ← occCount_def, hu']
  have horbitcard : Fintype.card (orbit (DomMulAct (Equiv.Perm α)) u) =
      (univ.filter fun f : α → β ↦ ∀ b, occCount f b = k b).card := by
    rw [← Nat.card_eq_fintype_card, horbit, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  have h := card_orbit_mul_card_stabilizer_eq_card_group (DomMulAct (Equiv.Perm α)) u
  rw [hstab, horbitcard, Fintype.card_congr DomMulAct.mk.symm, Fintype.card_perm] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity)
    (h.trans (by simpa [hk, Nat.mul_comm] using (Nat.multinomial_spec univ k).symm))
