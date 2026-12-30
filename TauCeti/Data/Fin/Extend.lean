/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Extending functions on `Fin`

Extending along `Fin.succ` prepends the fallback's value at zero to the original tuple.

A function `f : Fin n → α` extends along `Fin.val : Fin n → ℕ` with a fallback `g : ℕ → α`. Inside
the range the extension is `f` (Mathlib's `Function.Injective.extend_apply` with
`Fin.val_injective`); outside the range it is `g`.

A function on `Fin t` is often the restriction `fun s : Fin t ↦ f s` of a function `f` on `ℕ`,
for instance the history of a sequence before time `t`. Extending it back to `ℕ` along `Fin.val`
with a fallback `g` recovers `f` below `t`.

Dependent functions on the first `k + 1` and on the last `l + 1` elements of `Fin (k + l + 1)` which
agree at the common element `k` have a common extension.

## Main results

* `Fin.extend_succ`: extension along the successor embedding is `Fin.cons`.
* `Fin.extend_val_apply_of_lt`: the extension of `fun s : Fin t ↦ f s` along `Fin.val` agrees
  with `f` at every `s < t`, whatever the fallback.
* `Fin.extend_val_apply_of_le`: for `n ≤ y`, `Function.extend Fin.val f g y = g y`.
* `Fin.exists_forall_castLE_and_forall_natAdd`: gluing functions on an initial and a final segment
  with one common element.
-/

public section

namespace Fin

/-- Extending a tuple along the successor embedding prepends the fallback's value at zero. -/
@[simp]
theorem extend_succ {α : Sort*} {n : ℕ} (f : Fin n → α) (g : Fin (n + 1) → α) :
    Function.extend Fin.succ f g = cons (g 0) f := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [Function.extend_apply']
  · simpa only [Fin.cons_succ] using
      (Fin.succ_injective n).extend_apply f g j

/-- Extending the restriction `fun s : Fin t ↦ f s` of `f : ℕ → α` along `Fin.val`, with any
fallback `g`, recovers `f s` at every `s < t`. -/
theorem extend_val_apply_of_lt {α : Sort*} (f g : ℕ → α) {s t : ℕ} (hs : s < t) :
    Function.extend Fin.val (fun s : Fin t ↦ f s) g s = f s :=
  Fin.val_injective.extend_apply (fun s : Fin t ↦ f s) g ⟨s, hs⟩

/-- At a natural number `y` with `n ≤ y`, outside the range of `Fin.val`, the extension of
`f : Fin n → α` along `Fin.val` takes the value `g y` of the fallback function. -/
@[simp]
theorem extend_val_apply_of_le {α : Sort*} {n : ℕ} (f : Fin n → α) (g : ℕ → α) {y : ℕ}
    (h : n ≤ y) : Function.extend Fin.val f g y = g y :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ by
    rw [← ha] at h
    exact absurd a.isLt (Nat.not_lt.2 h)

/-- **Gluing along a common entry.** Dependent functions `a` on the first `k + 1` elements and `b`
on the last `l + 1` elements of `Fin (k + l + 1)` which agree at the common element `k` are the
restrictions of a function on `Fin (k + l + 1)`. -/
theorem exists_forall_castLE_and_forall_natAdd {k l : ℕ} {α : Fin (k + l + 1) → Sort*}
    (a : ∀ j : Fin (k + 1), α (j.castLE (by omega))) (b : ∀ j : Fin (l + 1), α (natAdd k j))
    (h : a (last k) = b 0) :
    ∃ f : ∀ i, α i, (∀ j, f (j.castLE (by omega)) = a j) ∧
      ∀ j : Fin (l + 1), f (natAdd k j) = b j := by
  have hb (j : Fin (l + 1)) :
      addCases (m := k) (n := l + 1) (motive := α) (fun j ↦ a j.castSucc) b (natAdd k j) = b j :=
    addCases_right j
  refine ⟨addCases (m := k) (n := l + 1) (motive := α) (fun j ↦ a j.castSucc) b, fun j ↦ ?_, hb⟩
  induction j using lastCases with
  | last => exact (hb 0).trans h.symm
  | cast j => exact addCases_left j

end Fin
