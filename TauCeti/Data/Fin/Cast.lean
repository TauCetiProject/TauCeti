/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic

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
* `Fin.append_comp_cast_apply`: the entries of an appended tuple read through a cast of the index.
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

/-- A family indexed by finite ordinals respects equal lengths and equal numerical indices,
including when its result type depends on the length. -/
theorem heq_apply {k : ℕ} {β : ℕ → Sort*} (F : ∀ {n : ℕ}, Fin (n + k) → β n)
    {m n : ℕ} (h : m = n) (i : Fin (m + k)) (j : Fin (n + k)) (hij : i.val = j.val) :
    F i ≍ F j := by
  subst h; cases Fin.ext hij; rfl

/-- The entries of `Fin.append a b`, read through a cast `Fin N → Fin (m + k)` of the index: the
first `m` are those of `a` and the remaining ones those of `b`. -/
theorem append_comp_cast_apply {α : Sort*} {m k N : ℕ} (a : Fin m → α) (b : Fin k → α)
    (h : N = m + k) (i : Fin N) :
    (Fin.append a b ∘ Fin.cast h) i =
      if hi : (i : ℕ) < m then a ⟨i, hi⟩ else b ⟨i - m, by omega⟩ := by
  subst h
  simp only [Function.comp_apply, Fin.cast_eq_self]
  split_ifs with hi
  · exact Fin.append_left a b ⟨i, hi⟩
  · rw [← Fin.append_right a b ⟨i - m, by omega⟩]
    congr 1
    ext
    simp only [Fin.natAdd_mk]
    omega

end Fin
