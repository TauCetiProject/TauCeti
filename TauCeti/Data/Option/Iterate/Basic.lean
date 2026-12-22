/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Option.Basic

/-!
# Iteration of a partial self-map

Iterating a map `α → Option α` returns `none` as soon as one application is undefined.
The bind composition law and the two successor equations support both recursive proofs
and concatenation of partial trajectories. This supplies the common iteration used by
crystal strings and path root operators. A function lowered by one along each step measures the
lengths of the trajectories exactly when it is nonnegative and vanishes exactly where the map is
undefined (`Option.isSome_iterate_iff_forall`).

A trajectory stops if some function measures its length
(`Option.exists_iterate_eq_none_of_isSome_iff`), and all trajectories stop if the map lowers a
function with values in the natural numbers (`Option.exists_iterate_eq_none_of_lt`).
-/

public section

namespace Option

variable {α : Type*}

/-- Apply a partial self-map `n` times, stopping at the first undefined value. -/
def iterate (f : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | n + 1, x => (f x).bind (iterate f n)

/-- Zero iterations leave the starting value defined and unchanged. -/
@[simp]
theorem iterate_zero (f : α → Option α) (x : α) : iterate f 0 x = some x := (rfl)

/-- First apply the partial map once, then perform the remaining iterations. -/
theorem iterate_succ (f : α → Option α) (n : ℕ) (x : α) :
    iterate f (n + 1) x = (f x).bind (iterate f n) := (rfl)

/-- A single iteration is the original partial map. -/
@[simp]
theorem iterate_one (f : α → Option α) (x : α) : iterate f 1 x = f x := by
  simp [iterate_succ]

/-- Two successive runs of a partial map concatenate by option bind. -/
theorem iterate_add (f : α → Option α) (m n : ℕ) (x : α) :
    iterate f (m + n) x = (iterate f m x).bind (iterate f n) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, iterate_succ, ih, Option.bind_assoc]

/-- A successor run can instead apply the partial map after the preceding iterations. -/
theorem iterate_succ' (f : α → Option α) (n : ℕ) (x : α) :
    iterate f (n + 1) x = (iterate f n x).bind f := by
  have hfun : iterate f 1 = f := funext (iterate_one f)
  simpa only [hfun] using iterate_add f n 1 x

/-- For a partial self-map `g` lowering a function `s` by one along each step, `s` measures the
length of the `g`-trajectories (`iterate g n x` is defined exactly when `n ≤ s x`) exactly when it
is nonnegative and vanishes exactly where `g` is undefined. -/
theorem isSome_iterate_iff_forall {g : α → Option α} {s : α → WithBot ℤ}
    (hs : ∀ {x y}, g x = some y → s y + 1 = s x) :
    (∀ n x, (iterate g n x).isSome ↔ (n : WithBot ℤ) ≤ s x) ↔
      ∀ x, 0 ≤ s x ∧ (g x = none ↔ s x = 0) := by
  constructor
  · intro h x
    have h0 : 0 ≤ s x := by simpa using h 0 x
    have h1 := h 1 x
    rw [iterate_one, Nat.cast_one] at h1
    refine ⟨h0, ?_⟩
    rw [← Option.not_isSome_iff_eq_none, h1]
    generalize s x = a at h0 ⊢
    induction a using WithBot.recBotCoe <;> simp_all
    omega
  · intro h n
    induction n with
    | zero => simpa using fun x => (h x).1
    | succ n ih =>
      intro x
      rw [iterate_succ]
      cases hg : g x with
      | none =>
        have h0 := (h x).2.1 hg
        simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_le, h0]
        exact WithBot.coe_lt_coe.2 (by omega)
      | some y =>
        rw [Option.bind_some, ih, ← hs hg]
        obtain ⟨a, ha⟩ :=
          WithBot.ne_bot_iff_exists.1 (ne_bot_of_le_ne_bot WithBot.zero_ne_bot (h y).1)
        rw [← ha]
        norm_cast
        omega

/-- If an iterate is defined, then so are all the earlier ones. -/
theorem isSome_iterate_of_le {m n : ℕ} (hmn : m ≤ n) {g : α → Option α} {x : α}
    (h : (iterate g n x).isSome) : (iterate g m x).isSome := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [iterate_add] at h
  exact Option.isSome_of_isSome_bind h

/-- If `g` lowers a function with values in the natural numbers, then all its trajectories stop. -/
theorem exists_iterate_eq_none_of_lt {g : α → Option α} {r : α → ℕ}
    (hr : ∀ {x y}, g x = some y → r y < r x) (x : α) : ∃ n, iterate g n x = none := by
  induction hk : r x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    cases hx : g x with
    | none => exact ⟨1, by rw [iterate_one, hx]⟩
    | some y =>
      obtain ⟨n, hn⟩ := ih (r y) (hk ▸ hr hx) y rfl
      exact ⟨n + 1, by rw [iterate_succ, hx, Option.bind_some, hn]⟩

/-- If the `n`-th iterate of `g` is defined at `x` exactly when `n ≤ s`, then the trajectory of `x`
stops. -/
theorem exists_iterate_eq_none_of_isSome_iff {g : α → Option α} {s : WithBot ℤ} {x : α}
    (h : ∀ n : ℕ, (iterate g n x).isSome ↔ (n : WithBot ℤ) ≤ s) : ∃ n, iterate g n x = none := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬(n : WithBot ℤ) ≤ s := by
    induction s using WithBot.recBotCoe with
    | bot => exact ⟨0, by simp⟩
    | coe a => exact ⟨a.toNat + 1, by rw [WithBot.natCast_le_some_iff]; omega⟩
  exact ⟨n, Option.not_isSome_iff_eq_none.1 ((h n).not.2 hn)⟩

end Option
