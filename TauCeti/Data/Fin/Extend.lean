/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Stream.Init

/-!
# Extending functions on `Fin`

Extending along `Fin.succ` prepends the fallback's value at zero to the original tuple.

A function `f : Fin n → α` extends along `Fin.val : Fin n → ℕ` with a fallback `g : ℕ → α`. Inside
the range the extension is `f` (Mathlib's `Function.Injective.extend_apply` with
`Fin.val_injective`); outside the range it is `g`.

A function on `Fin t` is often the restriction `fun s : Fin t ↦ f s` of a function `f` on `ℕ`,
for instance the history of a sequence before time `t`. Extending it back to `ℕ` along `Fin.val`
with a fallback `g` recovers `f` below `t`.

## Main results

* `Fin.extend_succ`: extension along the successor embedding is `Fin.cons`.
* `Fin.extend_val_apply_of_lt`: the extension of `fun s : Fin t ↦ f s` along `Fin.val` agrees
  with `f` at every `s < t`, whatever the fallback.
* `Fin.extend_val_apply_of_le`: for `n ≤ y`, `Function.extend Fin.val f g y = g y`.
* `Fin.extend_val_get_ofFn_append_stream`: extending a word `t` of length `n` along `Fin.val`, with
  the entries of a word `s` of length `n` followed by a sequence `p` as the fallback, gives the
  entries of `t` followed by `p`.
* `Fin.extend_castLE_apply`: the entries of the extension along `Fin.castLE`.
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

/-- Replacing the first `n` entries of a sequence that starts with a word of length `n`: the
extension of the word `t` along `Fin.val`, with the entries of `s` followed by `p` as the fallback,
gives the entries of `t` followed by `p`. -/
theorem extend_val_get_ofFn_append_stream {α : Type*} {n : ℕ} (s t : Fin n → α) (p : Stream' α) :
    Function.extend Fin.val t (List.ofFn s ++ₛ p).get = (List.ofFn t ++ₛ p).get := by
  funext k
  rcases lt_or_ge k n with hk | hk
  · lift k to Fin n using hk
    rw [Stream'.get_append_left _ _ _ (by simp), List.getElem_ofFn, Fin.val_injective.extend_apply,
      Fin.eta]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hr (r : Fin n → α) : (List.ofFn r ++ₛ p).get (n + j) = p.get j := by
      simpa using Stream'.get_append_right j (List.ofFn r) p
    rw [extend_val_apply_of_le _ _ hk, hr, hr]

/-- The entries of the extension of `f : Fin m → α` along the inclusion `Fin m → Fin n` are those of
`f` at the first `m` positions, and those of the fallback at the others. -/
theorem extend_castLE_apply {α : Sort*} {m n : ℕ} (h : m ≤ n) (f : Fin m → α) (g : Fin n → α)
    (i : Fin n) :
    Function.extend (castLE h) f g i = if hi : (i : ℕ) < m then f ⟨i, hi⟩ else g i := by
  split_ifs with hi
  · exact (castLE_injective h).extend_apply f g ⟨i, hi⟩
  · exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hi (hj ▸ j.is_lt)

end Fin
