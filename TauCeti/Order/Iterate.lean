/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Iterate

/-!
# Monotone and antitone orbits of self-maps of a set

A self-map of a set `s` in a preorder which moves no point of `s` down has nondecreasing orbits
from every point of `s`. Unlike `Monotone.monotone_iterate_of_le_map`, the map need not be
monotone. More generally, a quantity that increases by at least `c` at each step of a self-map of
`s` increases by at least `k • c` along `k` steps of an orbit; if `c` is positive and the quantity
takes values in an Archimedean group, it exceeds every bound along the orbit.

A self-map of `s` which is monotone on `s` has a nondecreasing orbit from every point `x` of `s`
with `x ≤ f x`, and a nonincreasing orbit from every point with `f x ≤ x`. These are
`Monotone.monotone_iterate_of_le_map` and `Monotone.antitone_iterate_of_map_le` for maps that are
only monotone on `s`, such as a map monotone on an order interval `[a, b]` with `a ≤ f a` and
`f b ≤ b`, whose orbits from `a` and from `b` are the two monotone iterations.

## Main statements

* `Set.monotone_image_iterate_of_subset_image`: the forward images of a set increase when
  the set lies in its first image.
* `Set.MapsTo.monotone_iterate_of_le_map`: if `f` maps `s` to itself and `y ≤ f y` on `s`, the
  orbit of a point of `s` is monotone.
* `Set.MapsTo.add_nsmul_le_apply_iterate`: if `f` maps `s` to itself and `u y + c ≤ u (f y)` on `s`,
  then `u x + k • c ≤ u (f^[k] x)` for `x ∈ s`.
* `Set.MapsTo.exists_lt_apply_iterate`: if moreover `0 < c` and `u` takes values in an Archimedean
  group, then for `x ∈ s` every `b` satisfies `b < u (f^[k] x)` for some `k`.
* `MonotoneOn.monotone_iterate_of_le_map`, `MonotoneOn.antitone_iterate_of_map_le`: if `f` maps
  `s` to itself and is monotone on `s`, the orbit of a point `x ∈ s` is monotone if `x ≤ f x` and
  antitone if `f x ≤ x`.
-/

public section

/-- If `B` lies in its image under `f`, then the sets `f^[n] '' B` increase with `n`. -/
theorem Set.monotone_image_iterate_of_subset_image {α : Type*} {f : α → α} {B : Set α}
    (hs : B ⊆ f '' B) : Monotone (fun n ↦ f^[n] '' B) := by
  simpa only [Set.image_iterate_eq] using
    (Set.monotone_image (f := f)).monotone_iterate_of_le_map (x := B) hs

namespace Set.MapsTo

variable {α : Type*} [Preorder α] {f : α → α} {s : Set α} {x : α}

/-- If `f` maps `s` to itself and moves no point of `s` down, then the orbit of every point of
`s` is monotone. -/
theorem monotone_iterate_of_le_map (hf : MapsTo f s s) (hle : ∀ y ∈ s, y ≤ f y) (hx : x ∈ s) :
    Monotone fun n ↦ f^[n] x :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact hle _ (hf.iterate n hx)

/-- A quantity `u` that increases by at least `c` at each step of `f` on a set mapped into itself
by `f` increases by at least `k • c` along `k` steps of an orbit. -/
theorem add_nsmul_le_apply_iterate {X B : Type*} [AddMonoid B] [Preorder B] [AddRightMono B]
    {f : X → X} {s : Set X} {u : X → B} {c : B} (hf : MapsTo f s s)
    (hu : ∀ y ∈ s, u y + c ≤ u (f y)) {x : X} (hx : x ∈ s) (k : ℕ) :
    u x + k • c ≤ u (f^[k] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', succ_nsmul, ← add_assoc]
    exact (add_le_add_left ih c).trans (hu _ (hf.iterate k hx))

/-- A quantity `u` with values in an Archimedean group that increases by at least `c > 0` at each
step of `f` on a set mapped into itself by `f` exceeds every bound `b` along an orbit. -/
theorem exists_lt_apply_iterate {X B : Type*} [AddCommGroup B] [PartialOrder B]
    [IsOrderedAddMonoid B] [Archimedean B] {f : X → X} {s : Set X} {u : X → B} {c : B}
    (hf : MapsTo f s s) (hc : 0 < c) (hu : ∀ y ∈ s, u y + c ≤ u (f y)) {x : X} (hx : x ∈ s)
    (b : B) : ∃ k : ℕ, b < u (f^[k] x) := by
  obtain ⟨k, hk⟩ := exists_lt_nsmul hc (b - u x)
  exact ⟨k, (sub_lt_iff_lt_add'.1 hk).trans_le (hf.add_nsmul_le_apply_iterate hu hx k)⟩

end Set.MapsTo

namespace MonotoneOn

variable {α : Type*} [Preorder α] {f : α → α} {s : Set α} {x : α}

/-- If `f` is monotone on a set `s` that it maps to itself, and `x ≤ f x` at a point `x` of `s`,
then the iterates `f^[n] x` form a monotone sequence. This is `Monotone.monotone_iterate_of_le_map`
for a map that is only monotone on `s`. -/
theorem monotone_iterate_of_le_map (hf : MonotoneOn f s) (hs : Set.MapsTo f s s) (hx : x ∈ s)
    (hle : x ≤ f x) : Monotone fun n ↦ f^[n] x :=
  -- `f` maps the points `y ∈ s` with `y ≤ f y` to points of the same kind.
  Set.MapsTo.monotone_iterate_of_le_map (s := {y | y ∈ s ∧ y ≤ f y})
    (fun _ hy ↦ ⟨hs hy.1, hf hy.1 (hs hy.1) hy.2⟩) (fun _ hy ↦ hy.2) ⟨hx, hle⟩

/-- If `f` is monotone on a set `s` that it maps to itself, and `f x ≤ x` at a point `x` of `s`,
then the iterates `f^[n] x` form an antitone sequence. This is `Monotone.antitone_iterate_of_map_le`
for a map that is only monotone on `s`. -/
theorem antitone_iterate_of_map_le (hf : MonotoneOn f s) (hs : Set.MapsTo f s s) (hx : x ∈ s)
    (hle : f x ≤ x) : Antitone fun n ↦ f^[n] x :=
  hf.dual.monotone_iterate_of_le_map hs hx hle

end MonotoneOn
