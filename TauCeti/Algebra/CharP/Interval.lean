/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pi
-/
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Interval.Set.SuccPred
public import Mathlib.Order.SuccPred.Int

/-!
# Integer intervals in positive characteristic

Integer casting is injective on a half-open interval exactly when its length is at most
the positive characteristic. The closed-interval version retains the strict length bound;
in particular, adding both endpoints of a full period destroys injectivity.
For natural numbers, `CharP.natCast_window_injective` gives injectivity on the window
`N - p < d ≤ N`, also in characteristic `p = 0`, where the window is `d ≤ N`.

For natural numbers below the characteristic `p`, built on Mathlib's
`CharP.natCast_injOn_Iio`:

* `CharP.natCast_mem_insert_natCast`: membership of such a cast in `insert` of another one
  reduces to equality of the numbers.
* `CharP.injOn_natCast_of_lt`, `CharP.card_filter_natCast_eq_zero`: for a family `w` of natural
  numbers below `p`, the casts `(w j : R)` are injective where nonzero if `w` is, and they vanish
  on as many indices as `w` does.
-/

public section

namespace CharP

section NatCastLT

open Finset

variable {R : Type*} [AddMonoidWithOne R] {p : ℕ} [CharP R p]

/-- Casts of natural numbers below the characteristic `p` are equal exactly when the numbers are,
so membership of such a cast in `insert` of another one reduces to equality of the numbers. -/
theorem natCast_mem_insert_natCast [IsRightCancelAdd R] [DecidableEq R] {x y : ℕ} (hx : x < p)
    (hy : y < p) {s : Finset R} : (x : R) ∈ insert (y : R) s ↔ x = y ∨ (x : R) ∈ s := by
  rw [Finset.mem_insert, (natCast_injOn_Iio R p).eq_iff hx hy]

/-- If a family `w` of natural numbers below the characteristic `p` is injective where nonzero, so
is the family of its casts. -/
theorem injOn_natCast_of_lt [IsRightCancelAdd R] {ι : Type*} {w : ι → ℕ} (hw : ∀ j, w j < p)
    (hinj : Set.InjOn w {j | w j ≠ 0}) :
    Set.InjOn (fun j ↦ (w j : R)) {j | (w j : R) ≠ 0} := by
  intro i hi j hj hij
  refine hinj (fun h ↦ hi (by simp [h])) (fun h ↦ hj (by simp [h])) ?_
  exact natCast_injOn_Iio R p (hw i) (hw j) hij

/-- The casts of a family `w` of natural numbers below the characteristic `p` vanish on exactly the
indices where `w` does. -/
theorem card_filter_natCast_eq_zero [DecidableEq R] {ι : Type*} [Fintype ι] {w : ι → ℕ}
    (hw : ∀ j, w j < p) : #{j | (w j : R) = 0} = #{j | w j = 0} := by
  congr 1
  refine Finset.filter_congr fun j _ ↦ ?_
  rw [cast_eq_zero_iff R p]
  exact ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h (hw j), fun h ↦ h ▸ dvd_zero p⟩

end NatCastLT

variable (R : Type*) [AddGroupWithOne R] (p : ℕ) [CharP R p]

section NeZero

variable [NeZero p]

/-- A half-open integer interval casts injectively exactly when its length is at most
the positive characteristic. This also includes empty intervals. -/
theorem intCast_injOn_Ico_iff (s t : ℤ) :
    Set.InjOn (Int.cast : ℤ → R) (Set.Ico s t) ↔ t - s ≤ p := by
  have hp0 : p ≠ 0 := NeZero.ne p
  have hp : (0 : ℤ) < p := by omega
  constructor
  · intro h
    by_contra! hlen
    have he := h (x₁ := s) (by constructor <;> omega)
      (x₂ := s + p) (by constructor <;> omega) (by simp)
    omega
  · intro hlen x hx y hy hxy
    have hx' : x - s ∈ Set.Ico (0 : ℤ) p := by
      rcases hx with ⟨_, _⟩
      constructor <;> omega
    have hy' : y - s ∈ Set.Ico (0 : ℤ) p := by
      rcases hy with ⟨_, _⟩
      constructor <;> omega
    have he := intCast_injOn_Ico R p hx' hy' (by simpa using congrArg (· - (s : R)) hxy)
    omega

/-- A closed integer interval casts injectively exactly when the distance between its
endpoints is strictly less than the positive characteristic. -/
theorem intCast_injOn_Icc_iff (s t : ℤ) :
    Set.InjOn (Int.cast : ℤ → R) (Set.Icc s t) ↔ t - s < p := by
  rw [← Set.Ico_add_one_right_eq_Icc s t, intCast_injOn_Ico_iff R p]
  omega

/-- A half-open integer interval `(s, t]` casts injectively exactly when its length is at most
the positive characteristic. This also includes empty intervals. -/
theorem intCast_injOn_Ioc_iff (s t : ℤ) :
    Set.InjOn (Int.cast : ℤ → R) (Set.Ioc s t) ↔ t - s ≤ p := by
  rw [← Set.Ico_add_one_add_one_eq_Ioc s t, intCast_injOn_Ico_iff R p]
  omega

end NeZero

/-- In characteristic `p`, the casts of the natural numbers `d` in a window `N - p < d ≤ N` of
length `p` are pairwise distinct. For `p = 0` the window is `d ≤ N`. -/
theorem natCast_window_injective (N : ℕ) :
    Function.Injective fun d : {d : Fin (N + 1) // p = 0 ∨ N < d + p} ↦ ((d : ℕ) : R) := by
  refine fun d e h ↦ Subtype.ext (Fin.ext ?_)
  rcases eq_or_ne p 0 with rfl | hp
  · have := charP_to_charZero R
    exact Nat.cast_injective h
  · have : NeZero p := ⟨hp⟩
    have hd := d.property.resolve_left hp
    have he := e.property.resolve_left hp
    exact Nat.cast_injective <| (intCast_injOn_Ioc_iff R p (N - p) N).mpr (by omega)
      (x₁ := (d : ℕ)) ⟨by omega, by omega⟩ (x₂ := (e : ℕ)) ⟨by omega, by omega⟩ (by simpa using h)

end CharP
