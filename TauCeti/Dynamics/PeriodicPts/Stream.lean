/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Stream.Init
public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.Data.Fin.Basic

/-!
# Periodic streams and finite sequences

The periodic points of `Stream'.tail` are exactly the periodic maps on `ℕ`.
For `m > 0`, `Stream'.finPeriodicEquiv` identifies them with maps on `Fin m`;
rotation of a finite sequence corresponds to taking the tail of its periodic stream.
This supplies the sequence infrastructure for ExpanderGraphs 6.2.
-/

public section

open Function

namespace Stream'

variable {α : Type*}

/-- Iterating the tail operation drops the corresponding number of entries. -/
@[simp]
theorem iterate_tail (n : ℕ) : (tail : Stream' α → Stream' α)^[n] = drop n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [Function.iterate_succ_apply', ih, tail_drop']

/-- A periodic point of the tail operation is a periodic map on `ℕ`. -/
theorem isPeriodicPt_tail_iff {n : ℕ} {s : Stream' α} :
    IsPeriodicPt tail n s ↔ Periodic s n := by
  rw [IsPeriodicPt, IsFixedPt, iterate_tail]
  change (fun i ↦ s (i + n)) = s ↔ ∀ i, s (i + n) = s i
  exact funext_iff

/-- Extend a finite sequence periodically, identifying it with a periodic stream. -/
def finPeriodicEquiv (m : ℕ) [NeZero m] :
    (Fin m → α) ≃ {s : Stream' α // IsPeriodicPt tail m s} where
  toFun a := ⟨fun i ↦ a ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩,
    isPeriodicPt_tail_iff.2 fun i ↦ by simp only [Nat.add_mod_right]⟩
  invFun s i := s.val i
  left_inv a := funext fun i ↦ by simp only [Nat.mod_eq_of_lt i.isLt]
  right_inv s := Subtype.ext (funext (isPeriodicPt_tail_iff.1 s.property).map_mod_nat)

/-- Periodic extension evaluates a sequence at the index modulo its length. -/
@[simp]
theorem finPeriodicEquiv_apply (m : ℕ) [NeZero m] (a : Fin m → α) (i : ℕ) :
    (finPeriodicEquiv m a).val i = a ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩ :=
  (rfl)

/-- The inverse of periodic extension restricts a stream to its first entries. -/
@[simp]
theorem finPeriodicEquiv_symm_apply (m : ℕ) [NeZero m]
    (s : {s : Stream' α // IsPeriodicPt tail m s}) (i : Fin m) :
    (finPeriodicEquiv m).symm s i = s.val i :=
  (rfl)

/-- Rotation fixes a finite sequence exactly when its extension has that period. -/
theorem comp_iterate_finRotate_eq_iff {m : ℕ} [NeZero m] {a : Fin m → α} {e : ℕ} :
    a ∘ (finRotate m)^[e] = a ↔ IsPeriodicPt tail e (finPeriodicEquiv m a).val := by
  have hrot (i : Fin m) : (finRotate m)^[e] i = ⟨(i + e) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
    rw [← Equiv.Perm.coe_pow]
    exact Fin.ext (Fin.coe_finRotate_pow e i)
  simp only [isPeriodicPt_tail_iff, Periodic, finPeriodicEquiv_apply, funext_iff, comp_apply, hrot]
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · simpa only [Nat.mod_add_mod] using h ⟨j % m, Nat.mod_lt _ (NeZero.pos m)⟩
  · simpa only [Nat.mod_eq_of_lt i.isLt] using h i

/-- A sequence of length `m` is primitive exactly when its periodic map has minimal period `m`. -/
theorem forall_comp_iterate_finRotate_ne_iff {m : ℕ} [NeZero m] {a : Fin m → α} :
    (∀ d, 0 < d → d < m → a ∘ (finRotate m)^[d] ≠ a) ↔
      minimalPeriod tail (finPeriodicEquiv m a).val = m := by
  have hm := (finPeriodicEquiv m a).property
  simp only [ne_eq, comp_iterate_finRotate_eq_iff]
  refine ⟨fun h ↦ ?_, fun h d hd hdm hper ↦ ?_⟩
  swap
  · have := hper.minimalPeriod_le hd
    omega
  refine (hm.minimalPeriod_le (NeZero.pos m)).antisymm (not_lt.1 fun hlt ↦ ?_)
  exact h _ (hm.minimalPeriod_pos (NeZero.pos m)) hlt (isPeriodicPt_minimalPeriod _ _)

end Stream'
