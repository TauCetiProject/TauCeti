/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.GroupAction.Period

/-!
# Proper colourings along a permutation

A permutation `σ` of a type `α` without fixed points admits a colouring `c : α → Fin 3` with
`c (σ x) ≠ c x` for every `x`: a proper `3`-colouring of the graph joining each `x` to `σ x`.
Two colours do not always suffice, since a cycle of odd length needs three. No finiteness is
needed: each cycle of `σ`, finite or infinite, is coloured separately.

This is the colouring behind the rigidity of Ramsey classes: a structure with a nontrivial
automorphism `α` colours the embeddings `f` of that structure so that `f` and `f ∘ α` always get
different colours.

## Main results

* `Equiv.Perm.exists_fin_three_apply_ne`: a fixed-point-free permutation has a colouring with
  three colours that separates every point from its image.
-/

public section

open MulAction

namespace Equiv.Perm

variable {α : Type*}

/-- The colour of the point at position `k` on a cycle of length `p`, where `p = 0` stands for an
infinite cycle: the parity of `k`, except that position `p - 1` gets the third colour. -/
private def cycleColour (p k : ℤ) : Fin 3 :=
  if k + 1 = p then 2 else if k % 2 = 0 then 0 else 1

/-- Consecutive positions on a cycle of length `p ≠ 1` get different colours. -/
private theorem cycleColour_ne {p : ℤ} (hp : p ≠ 1) (hp0 : 0 ≤ p) (n : ℤ) :
    cycleColour p ((n + 1) % p) ≠ cycleColour p (n % p) := by
  rcases eq_or_ne p 0 with rfl | hp'
  · simp only [Int.emod_zero, cycleColour]
    split_ifs <;> omega
  · have h0 : 0 ≤ n % p := Int.emod_nonneg n hp'
    have h1 : n % p < p := Int.emod_lt_of_pos n (by omega)
    rw [← Int.emod_add_emod]
    generalize n % p = k at h0 h1
    rcases lt_or_eq_of_le (show k + 1 ≤ p by omega) with h | h
    · rw [Int.emod_eq_of_lt (by omega) h]
      simp only [cycleColour]
      split_ifs <;> omega
    · rw [h, Int.emod_self]
      simp only [cycleColour]
      split_ifs <;> omega

/-- **Fixed-point-free permutations are `3`-colourable.** A permutation without fixed points has
a colouring with three colours that gives every point a colour different from that of its image. -/
theorem exists_fin_three_apply_ne (σ : Perm α) (hσ : ∀ x, σ x ≠ x) :
    ∃ c : α → Fin 3, ∀ x, c (σ x) ≠ c x := by
  -- Choose a base point `r x` on the cycle of `x` and a position `pos x` with
  -- `(σ ^ pos x) (r x) = x`; colour `x` by its position modulo the length of the cycle.
  let r : α → α := fun x => (Quotient.mk (SameCycle.setoid σ) x).out
  have hr : ∀ x, SameCycle σ (r x) x := fun x => Quotient.mk_out (s := SameCycle.setoid σ) x
  have hrσ : ∀ x, r (σ x) = r x := fun x =>
    congrArg Quotient.out (Quotient.sound (sameCycle_apply_left.2 (SameCycle.refl σ x)))
  choose pos hpos using hr
  let p : α → ℤ := fun x => (period σ (r x) : ℤ)
  refine ⟨fun x => cycleColour (p x) (pos x % p x), fun x => ?_⟩
  have hp1 : p x ≠ 1 := by
    have : period σ (r x) ≠ 1 := fun h => hσ (r x) (period_eq_one_iff.1 h)
    simpa [p] using this
  -- The position of `σ x` is that of `x` plus one, modulo the length of the cycle.
  have h1 : (σ ^ pos (σ x)) (r x) = (σ ^ (pos x + 1)) (r x) := by
    have h := hpos (σ x)
    rw [hrσ] at h
    rw [h, add_comm, zpow_one_add, mul_apply, hpos]
  have hdvd : p x ∣ pos (σ x) - (pos x + 1) := by
    rw [← zpow_smul_eq_iff_period_dvd, Equiv.Perm.smul_def]
    apply (σ ^ (pos x + 1)).injective
    rw [← mul_apply, ← zpow_add, add_sub_cancel, h1]
  dsimp only [p]
  rw [hrσ, (Int.modEq_iff_dvd.2 hdvd).eq.symm]
  exact cycleColour_ne hp1 (Int.natCast_nonneg _) (pos x)

end Equiv.Perm
