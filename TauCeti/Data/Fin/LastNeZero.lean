/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Shortening tuples to a nonzero last entry

A nonzero tuple `c : Fin (N + 1) → M` can be shortened, by repeatedly dropping a vanishing last
entry, to a tuple whose last entry is nonzero. When a property of tuples survives dropping a
vanishing last entry, the shortened tuple keeps it. This turns a nontrivial linear relation or
recurrence into one with nonzero leading coefficient.

## Main results

* `TauCeti.exists_last_ne_zero_of_ne_zero`: a nonzero tuple with a property stable under dropping
  a vanishing last entry can be replaced by one with nonzero last entry and the same property.
-/

public section

namespace TauCeti

/-- If a property of families `Fin (N + 1) → M` survives dropping a vanishing last entry, then a
nonzero family with the property can be shortened to one with nonzero last entry. -/
theorem exists_last_ne_zero_of_ne_zero {M : Type*} [Zero M]
    {P : ∀ N : ℕ, (Fin (N + 1) → M) → Prop}
    (hP : ∀ N c, c (Fin.last (N + 1)) = 0 → P (N + 1) c → P N fun i ↦ c i.castSucc)
    {N : ℕ} {c : Fin (N + 1) → M} (hc : c ≠ 0) (h : P N c) :
    ∃ (N : ℕ) (c : Fin (N + 1) → M), c (Fin.last N) ≠ 0 ∧ P N c := by
  induction N with
  | zero =>
    refine ⟨0, c, fun h0 ↦ hc (funext fun i ↦ ?_), h⟩
    rwa [Fin.fin_one_eq_zero i]
  | succ N ih =>
    by_cases hlast : c (Fin.last (N + 1)) = 0
    · refine ih (c := fun i ↦ c i.castSucc) (fun h0 ↦ hc (funext fun i ↦ ?_)) (hP N c hlast h)
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast j => exact congrFun h0 j
    · exact ⟨N + 1, c, hlast, h⟩

end TauCeti
