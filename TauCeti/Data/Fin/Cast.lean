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

A family of indices whose successive values differ by one is a run of consecutive indices, which
`Fin.castLE` and `Fin.natAdd` write as `fun r ↦ Fin.castLE hi (Fin.natAdd i₀ r)`.

## Main results

* `Fin.apply_eq_of_val_eq`: reading `x` at equal indices and finite ordinals with equal underlying
  values gives the same value.
* `Fin.apply_cast_eq_apply_cast`: reading `x` at equal indices through casts gives the same value.
* `Fin.heq_apply`: a length-dependent family respects equal lengths and numerical indices.
* `Fin.castLE_eq_castAdd`: `Fin.castLE` on an element below `q` agrees with `Fin.castAdd`.
* `Fin.castLE_natAdd_zero_eq_castLE`, `Fin.castLE_natAdd_succ_eq_succ_comp`: the enumeration
  `r ↦ i₀ + r` of consecutive indices for `i₀ = 0` and for a successor.
* `Fin.apply_eq_apply_zero_add_of_succ_eq`: a family of natural numbers whose successive values
  differ by one lists the consecutive numbers `x 0, x 0 + 1, …`.
* `Fin.exists_eq_castLE_natAdd_of_succ_eq`: a family whose successive values differ by one lists
  consecutive indices `i₀, i₀ + 1, …`.
-/

public section

namespace Fin

/-- Evaluating a dependent family `x : ∀ i, Fin (f i) → α` at equal outer indices `a = b` and
finite ordinals with equal underlying values produces the same value. -/
theorem apply_eq_of_val_eq {ι α : Sort*} {f : ι → ℕ} (x : ∀ i, Fin (f i) → α) {a b : ι}
    (hab : a = b) {j₁ : Fin (f a)} {j₂ : Fin (f b)} (hj : j₁.val = j₂.val) :
    x a j₁ = x b j₂ := by
  subst hab
  exact congrArg (x a) (Fin.ext hj)

/-- Reading a family of tuples at equal indices, through casts of the coordinate to the lengths of
the tuples, gives the same value. -/
theorem apply_cast_eq_apply_cast {ι α : Sort*} {f : ι → ℕ} (x : ∀ i, Fin (f i) → α) {a b : ι}
    (hab : a = b) {n : ℕ} (ha : n = f a) (hb : n = f b) (j : Fin n) :
    x a (Fin.cast ha j) = x b (Fin.cast hb j) :=
  apply_eq_of_val_eq x hab (by simp)

/-- Casting an index `⟨b.val, hb⟩ : Fin m` into `Fin (q + n)` via `Fin.castLE` agrees with
`Fin.castAdd n b`. -/
theorem castLE_eq_castAdd {m q n : ℕ} (h : m ≤ q + n) (b : Fin q) (hb : b.val < m) :
    Fin.castLE h ⟨b.val, hb⟩ = Fin.castAdd n b :=
  Fin.ext (by simp)

/-- The consecutive indices `0, 1, …, m - 1` are the first `m` indices. -/
theorem castLE_natAdd_zero_eq_castLE {m k : ℕ} (h : 0 + m ≤ k) :
    (fun r ↦ castLE h (natAdd 0 r)) = castLE (Nat.zero_add m ▸ h) := by
  ext r
  simp

/-- The consecutive indices `i + 1, …, i + m` are the successors of `i, …, i + m - 1`. -/
theorem castLE_natAdd_succ_eq_succ_comp {i m k : ℕ} (h : i + 1 + m ≤ k + 1) :
    (fun r ↦ castLE h (natAdd (i + 1) r)) =
      succ ∘ fun r ↦ castLE (by omega : i + m ≤ k) (natAdd i r) := by
  ext r
  simp only [val_castLE, val_natAdd, Function.comp_apply, val_succ]
  omega

/-- A family of natural numbers whose successive values differ by one lists the consecutive
numbers `x 0, x 0 + 1, …, x 0 + m`. -/
theorem apply_eq_apply_zero_add_of_succ_eq {m : ℕ} {x : Fin (m + 1) → ℕ}
    (h : ∀ i : Fin m, x i.succ = x i.castSucc + 1) (r : Fin (m + 1)) : x r = x 0 + r := by
  induction r using Fin.induction with
  | zero => simp
  | succ i ih => rw [h i, ih, val_succ, val_castSucc, Nat.add_assoc]

/-- A family of indices whose successive values differ by one lists the consecutive indices
`i₀, i₀ + 1, …, i₀ + m`. -/
theorem exists_eq_castLE_natAdd_of_succ_eq {n m : ℕ} {f : Fin (m + 1) → Fin n}
    (h : ∀ i : Fin m, (f i.succ : ℕ) = f i.castSucc + 1) :
    ∃ (i₀ : ℕ) (hi : i₀ + (m + 1) ≤ n), f = fun r ↦ castLE hi (natAdd i₀ r) := by
  have key (r : Fin (m + 1)) : (f r : ℕ) = f 0 + r :=
    apply_eq_apply_zero_add_of_succ_eq (x := fun r ↦ (f r : ℕ)) h r
  refine ⟨f 0, ?_, funext fun r ↦ Fin.ext ?_⟩
  · have := (f (last m)).isLt
    rw [key, val_last] at this
    omega
  · rw [key r]
    simp

/-- A family indexed by finite ordinals respects equal lengths and equal numerical indices,
including when its result type depends on the length. -/
theorem heq_apply {k : ℕ} {β : ℕ → Sort*} (F : ∀ {n : ℕ}, Fin (n + k) → β n)
    {m n : ℕ} (h : m = n) (i : Fin (m + k)) (j : Fin (n + k)) (hij : i.val = j.val) :
    F i ≍ F j := by
  subst h; cases Fin.ext hij; rfl

end Fin
