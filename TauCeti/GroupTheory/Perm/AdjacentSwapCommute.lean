/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Set.Basic

/-!
# Commutation of adjacent transpositions

Two transpositions `(a b)` and `(b c)` of three distinct points do not commute: their two products
are the two three-cycles on `a`, `b`, `c`. In particular the adjacent transpositions `(i i+1)` and
`(i+1 i+2)` of `Fin (n + 1)` do not commute.

It follows that the commutation graph of the adjacent transpositions is connected: a set `J` of
indices such that every `(i i+1)` with `i ∈ J` commutes with every `(j j+1)` with `j ∉ J` is empty
or everything. This is the statement that the Coxeter graph of type `A` is a path, and it is the
combinatorial input to the irreducibility of the Weyl groups of type `A`.

## Main results

* `TauCeti.swap_mul_swap_ne_swap_mul_swap`: the transpositions `(a b)` and `(b c)` of three
  distinct points do not commute.
* `TauCeti.eq_empty_or_eq_univ_of_swap_castSucc_succ_mul_comm`: a set of indices whose adjacent
  transpositions commute with those of its complement is empty or everything.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Chapter IV, §1.9.
-/

public section

namespace TauCeti

open Equiv

/-- The transpositions `(a b)` and `(b c)` of three distinct points do not commute: one product
carries `a` to `b` and the other carries `a` to `c`. -/
theorem swap_mul_swap_ne_swap_mul_swap {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : swap a b * swap b c ≠ swap b c * swap a b := by
  intro h
  have h' : (swap a b * swap b c) a = (swap b c * swap a b) a := by rw [h]
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hab hac, swap_apply_left,
    swap_apply_left] at h'
  exact hbc h'

/-- **The commutation graph of the adjacent transpositions is connected.** A set `J` of indices
such that every adjacent transposition `(i i+1)` with `i ∈ J` commutes with every adjacent
transposition `(j j+1)` with `j ∉ J` is empty or everything. -/
theorem eq_empty_or_eq_univ_of_swap_castSucc_succ_mul_comm {n : ℕ} (J : Set (Fin n))
    (hJ : ∀ i ∈ J, ∀ j ∉ J, swap i.castSucc i.succ * swap j.castSucc j.succ =
      swap j.castSucc j.succ * swap i.castSucc i.succ) :
    J = ∅ ∨ J = Set.univ := by
  -- The adjacent transpositions of neighbouring indices `i` and `i + 1` do not commute.
  have hne : ∀ i j : Fin n, i.val + 1 = j.val →
      swap i.castSucc i.succ * swap j.castSucc j.succ ≠
        swap j.castSucc j.succ * swap i.castSucc i.succ := by
    intro i j hij
    have hj : i.succ = j.castSucc := Fin.ext (by simpa using hij)
    rw [hj]
    exact swap_mul_swap_ne_swap_mul_swap
      (Fin.ne_of_val_ne (by simp only [Fin.val_castSucc]; omega))
      (Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
      (Fin.castSucc_lt_succ (i := j)).ne
  -- Hence membership in `J` passes between neighbours.
  have hstep : ∀ i j : Fin n, i.val + 1 = j.val → (i ∈ J ↔ j ∈ J) := fun i j hij ↦
    ⟨fun hi ↦ by_contra fun hj ↦ hne i j hij (hJ i hi j hj),
      fun hj ↦ by_contra fun hi ↦ hne i j hij (hJ j hj i hi).symm⟩
  refine J.eq_empty_or_nonempty.imp_right fun ⟨i₀, hi₀⟩ ↦ Set.eq_univ_of_forall fun j ↦ ?_
  -- So membership in `J` is the same for every index as for the first one.
  have hconst : ∀ (a : ℕ) (ha : a < n),
      (⟨a, ha⟩ : Fin n) ∈ J ↔ (⟨0, Nat.zero_lt_of_lt ha⟩ : Fin n) ∈ J := by
    intro a
    induction a with
    | zero => exact fun _ ↦ Iff.rfl
    | succ a ih =>
      exact fun ha ↦ (hstep ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a + 1, ha⟩ rfl).symm.trans
        (ih (Nat.lt_of_succ_lt ha))
  exact (hconst j.val j.isLt).mpr ((hconst i₀.val i₀.isLt).mp hi₀)

end TauCeti
