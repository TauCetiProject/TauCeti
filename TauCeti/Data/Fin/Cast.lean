/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Basic

/-!
# Reading families of tuples through casts of the index

A family `x : ∀ i, Fin (f i) → α` of tuples of varying lengths is read at an index `a` through a
cast `Fin.cast ha : Fin n → Fin (f a)`. Equal indices `a = b` give equal readings, even though
`Fin (f a)` and `Fin (f b)` are not syntactically the same type, so the equation cannot be
rewritten directly.

## Main results

* `Fin.apply_cast_eq_apply_cast`: reading `x` at equal indices through casts gives the same value.
* `Fin.heq_apply`: a length-dependent family respects equal lengths and numerical indices.
* `Fin.castLE_eq_castAdd`: `Fin.castLE` on an element below `q` agrees with `Fin.castAdd`.
* `Fin.eq_castLE_or_eq_addNat`: an index of `Fin (n + k)` is one of the first `k`, cast with
  `Fin.castLE`, or the shift by `k` of an index of `Fin n`; by `Fin.castLE_ne_addNat` not both.
-/

public section

namespace Fin

/-- Reading a family of tuples at equal indices, through casts of the coordinate to the lengths of
the tuples, gives the same value. -/
theorem apply_cast_eq_apply_cast {ι α : Sort*} {f : ι → ℕ} (x : ∀ i, Fin (f i) → α) {a b : ι}
    (hab : a = b) {n : ℕ} (ha : n = f a) (hb : n = f b) (j : Fin n) :
    x a (Fin.cast ha j) = x b (Fin.cast hb j) := by
  subst hab
  -- The two casts now have the same source and target, so they agree by proof irrelevance.
  rfl

/-- Casting an index `⟨b.val, hb⟩ : Fin m` into `Fin (q + n)` via `Fin.castLE` agrees with
`Fin.castAdd n b`. -/
theorem castLE_eq_castAdd {m q n : ℕ} (h : m ≤ q + n) (b : Fin q) (hb : b.val < m) :
    Fin.castLE h ⟨b.val, hb⟩ = Fin.castAdd n b :=
  Fin.ext (by simp)

/-- Every index of `Fin (n + k)` is either one of the first `k`, cast with `Fin.castLE`, or the
shift `i.addNat k` of an index `i : Fin n`. -/
theorem eq_castLE_or_eq_addNat {n k : ℕ} (j : Fin (n + k)) :
    (∃ i : Fin k, j = Fin.castLE (Nat.le_add_left k n) i) ∨ ∃ i : Fin n, j = i.addNat k := by
  by_cases h : (j : ℕ) < k
  · exact .inl ⟨⟨j, h⟩, Fin.ext rfl⟩
  · exact .inr ⟨⟨j - k, by omega⟩, Fin.ext (by simp; omega)⟩

/-- None of the first `k` indices of `Fin (n + k)`, cast with `Fin.castLE`, is a shift
`j.addNat k` of an index `j : Fin n`. -/
theorem castLE_ne_addNat {n k : ℕ} (i : Fin k) (j : Fin n) :
    Fin.castLE (Nat.le_add_left k n) i ≠ j.addNat k :=
  Fin.ne_of_val_ne (by simp; omega)

/-- A family indexed by finite ordinals respects equal lengths and equal numerical indices,
including when its result type depends on the length. -/
theorem heq_apply {k : ℕ} {β : ℕ → Sort*} (F : ∀ {n : ℕ}, Fin (n + k) → β n)
    {m n : ℕ} (h : m = n) (i : Fin (m + k)) (j : Fin (n + k)) (hij : i.val = j.val) :
    F i ≍ F j := by
  subst h; cases Fin.ext hij; rfl

end Fin
