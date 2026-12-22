/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Find
public import TauCeti.Data.Option.Iterate

/-!
# The length of the trajectories of a partial self-map

Let `g : α → Option α` be a partial self-map such that every trajectory `x, g x, g (g x), …`
stops. The *length* of the trajectory of `x` is the largest `n` for which the `n`-th iterate of `g`
is defined at `x`. It is `0` exactly where `g` is undefined, and `g` lowers it by one.

The trajectories stop in particular if `g` lowers some function with values in the natural numbers.

## Main definitions

* `Option.iterateLength`: the length of a trajectory.

## Main results

* `Option.isSome_iterate_iff_le_iterateLength`: the `n`-th iterate is defined at `x` exactly when
  `n` is at most the length.
* `Option.exists_iterate_eq_none_of_lt`: a criterion for all trajectories to stop.
-/

public section

namespace Option

variable {α : Type*} {g : α → Option α}

/-- If an iterate is defined, then so are all the earlier ones. -/
theorem isSome_iterate_of_le {m n : ℕ} (hmn : m ≤ n) {x : α} (h : (iterate g n x).isSome) :
    (iterate g m x).isSome := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [iterate_add] at h
  exact Option.isSome_of_isSome_bind h

/-- If `g` lowers a function with values in the natural numbers, then all its trajectories stop. -/
theorem exists_iterate_eq_none_of_lt {r : α → ℕ} (hr : ∀ {x y}, g x = some y → r y < r x) (x : α) :
    ∃ n, iterate g n x = none := by
  induction hk : r x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    cases hx : g x with
    | none => exact ⟨1, by rw [iterate_one, hx]⟩
    | some y =>
      obtain ⟨n, hn⟩ := ih (r y) (hk ▸ hr hx) y rfl
      exact ⟨n + 1, by rw [iterate_succ, hx, Option.bind_some, hn]⟩

variable (g) in
open Classical in
/-- The **length** of the trajectory of `x` under a partial self-map `g` all of whose trajectories
stop: the largest `n` such that the `n`-th iterate of `g` is defined at `x`. -/
noncomputable def iterateLength (h : ∀ x, ∃ n, iterate g n x = none) (x : α) : ℕ :=
  Nat.find (h x) - 1

variable (h : ∀ x, ∃ n, iterate g n x = none)

/-- The `n`-th iterate is defined at `x` exactly when `n` is at most the length of the
trajectory. -/
theorem isSome_iterate_iff_le_iterateLength (n : ℕ) (x : α) :
    (iterate g n x).isSome ↔ n ≤ iterateLength g h x := by
  classical
  have h0 : 0 < Nat.find (h x) := (Nat.find_pos _).2 (by simp)
  constructor
  · intro hn
    have h1 : n < Nat.find (h x) := by
      by_contra hlt
      have h2 := isSome_iterate_of_le (not_lt.1 hlt) hn
      rw [Nat.find_spec (h x)] at h2
      simp at h2
    unfold iterateLength
    omega
  · intro hn
    unfold iterateLength at hn
    exact Option.isSome_iff_ne_none.2 (Nat.find_min (h x) (by omega))

/-- The length vanishes exactly where the map is undefined. -/
@[simp]
theorem iterateLength_eq_zero_iff {x : α} : iterateLength g h x = 0 ↔ g x = none := by
  have h1 := isSome_iterate_iff_le_iterateLength h 1 x
  rw [iterate_one] at h1
  rw [← Option.not_isSome_iff_eq_none, h1]
  omega

/-- One step lowers the length by one. -/
theorem iterateLength_add_one {x y : α} (hxy : g x = some y) :
    iterateLength g h y + 1 = iterateLength g h x := by
  have key (n : ℕ) : n ≤ iterateLength g h y ↔ n + 1 ≤ iterateLength g h x := by
    rw [← isSome_iterate_iff_le_iterateLength, ← isSome_iterate_iff_le_iterateLength, iterate_succ,
      hxy, Option.bind_some]
  have h1 := (key _).1 le_rfl
  have h2 := (key (iterateLength g h x - 1)).2 (by omega)
  omega

/-- The length is the only function that vanishes where `g` is undefined and that `g` lowers by
one. -/
theorem eq_iterateLength {s : α → ℕ} (h0 : ∀ x, g x = none → s x = 0)
    (h1 : ∀ x y, g x = some y → s y + 1 = s x) (x : α) : s x = iterateLength g h x := by
  induction hk : s x generalizing x with
  | zero =>
    cases hx : g x with
    | none => exact ((iterateLength_eq_zero_iff h).2 hx).symm
    | some y => have := h1 x y hx; omega
  | succ k ih =>
    cases hx : g x with
    | none => have := h0 x hx; omega
    | some y =>
      have := h1 x y hx
      rw [← iterateLength_add_one h hx, ← ih y (by omega)]

end Option
