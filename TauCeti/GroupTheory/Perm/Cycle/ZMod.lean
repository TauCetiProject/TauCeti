/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Numbering the points along a full cycle

A permutation `σ` of a finite set of `n` points that is a cycle moving every point is, after
numbering the points along the cycle by `ℤ/n`, the translation `k ↦ k + 1`.

The proof is adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
`POLY/Composition/BurnsideSchur.lean`.

## Main results

* `Equiv.Perm.IsCycle.exists_equiv_zmod`: for a cycle `σ` moving every point of `α`, some
  bijection `e : ZMod (Fintype.card α) ≃ α` satisfies `σ (e k) = e (k + 1)`.
-/

public section

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}

/-- The points of a finite set can be numbered by `ℤ/n`, `n` the number of points, along a cycle `σ`
that moves every point: for some bijection `e : ZMod n ≃ α`, `σ (e k) = e (k + 1)`. -/
theorem IsCycle.exists_equiv_zmod (hcyc : σ.IsCycle)
    (hsupp : σ.supportFinset.card = Fintype.card α) :
    ∃ e : ZMod (Fintype.card α) ≃ α, ∀ k, σ (e k) = e (k + 1) := by
  have hmove (y : α) : σ y ≠ y := mem_supportFinset_iff.1 <| by
    rw [Finset.eq_univ_of_card _ hsupp]
    exact Finset.mem_univ y
  obtain ⟨x₀, -, -⟩ := id hcyc
  have : Nonempty α := ⟨x₀⟩
  have : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  -- The point with number `k` is `σ ^ k x₀`.
  let E : ZMod (Fintype.card α) → α := fun k ↦ (σ ^ k.val) x₀
  have hE (k : ℕ) : E k = (σ ^ k) x₀ := by
    simp only [E, ZMod.val_natCast]
    rw [← hsupp, ← hcyc.orderOf, pow_mod_orderOf]
  have hbij : Function.Bijective E := (Fintype.bijective_iff_surjective_and_card E).2
    ⟨fun y ↦ (hcyc.exists_pow_eq (hmove x₀) (hmove y)).elim fun k hk ↦ ⟨k, (hE k).trans hk⟩,
      ZMod.card _⟩
  refine ⟨Equiv.ofBijective E hbij, fun k ↦ ?_⟩
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, ← Nat.cast_succ, hE, hE, pow_succ',
    mul_apply]

end Equiv.Perm
