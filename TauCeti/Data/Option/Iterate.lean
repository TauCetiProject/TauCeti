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
undefined (`Option.isSome_iterate_iff_forall`). Partial maps that are inverse to each other have
iterates that are inverse to each other (`Option.iterate_eq_some_iff_iterate_eq_some`). If one only
goes back along the steps of the other, then so do its iterates
(`Option.iterate_eq_some_of_iterate_eq_some`). The iterates of a map that is defined everywhere are
defined everywhere (`Option.isSome_iterate`). A map that commutes with two partial maps commutes
with their iterates (`Option.iterate_apply_eq_map`).

A property that holds at the start and passes along each step holds at the end of a trajectory
(`Option.iterate_induction`). So a function that grows by `d` along each step grows by `n • d` along
`n` steps (`Option.eq_add_nsmul_of_iterate_eq_some`), a function that drops by `d` along each step
drops by `n • d` along `n` steps (`Option.add_nsmul_eq_of_iterate_eq_some`), a function with values
in the natural numbers that each step lowers drops by at least `n` along `n` steps
(`Option.add_le_of_iterate_eq_some`), and a function that no step lowers is not lowered along a
trajectory (`Option.le_of_iterate_eq_some`).

A trajectory stops if its length is bounded above
(`Option.exists_iterate_eq_none_of_isSome_imp_le`), and all trajectories stop if the map lowers a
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

/-- If a map `ψ` commutes with the partial maps `g` and `g'`, then it commutes with their
iterates. -/
theorem iterate_apply_eq_map {β : Type*} {g : α → Option α} {g' : β → Option β} {ψ : α → β}
    (h : ∀ x, g' (ψ x) = (g x).map ψ) (n : ℕ) (x : α) :
    iterate g' n (ψ x) = (iterate g n x).map ψ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ, iterate_succ, h]
    cases g x <;> simp [ih]

/-- **Induction along a trajectory.** If `p 0` holds at `x`, and `p n y` implies `p (n + 1) z`
whenever `f` sends `y` to `z`, then `p n` holds at the value of the `n`-th iterate at `x`. -/
theorem iterate_induction {f : α → Option α} {x : α} {p : ℕ → α → Prop} (h0 : p 0 x)
    (hs : ∀ n y z, f y = some z → p n y → p (n + 1) z) {n : ℕ} {y : α}
    (h : iterate f n x = some y) : p n y := by
  induction n generalizing y with
  | zero =>
    rw [iterate_zero, Option.some_inj] at h
    exact h ▸ h0
  | succ n ih =>
    rw [iterate_succ', Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, hzy⟩ := h
    exact hs n z y hzy (ih hz)

/-- If `g'` goes back along the steps of `g`, then the iterates of `g'` go back along those of
`g`. -/
theorem iterate_eq_some_of_iterate_eq_some {g g' : α → Option α}
    (h : ∀ x y, g x = some y → g' y = some x) {n : ℕ} {x y : α} (hxy : iterate g n x = some y) :
    iterate g' n y = some x :=
  iterate_induction (p := fun n y => iterate g' n y = some x) (iterate_zero g' x)
    (fun n y z hyz hy => by rw [iterate_succ, h y z hyz, Option.bind_some, hy]) hxy

/-- If the partial maps `g` and `g'` are inverse to each other, then so are their iterates. -/
theorem iterate_eq_some_iff_iterate_eq_some {g g' : α → Option α}
    (h : ∀ x y, g x = some y ↔ g' y = some x) {n : ℕ} {x y : α} :
    iterate g n x = some y ↔ iterate g' n y = some x :=
  ⟨iterate_eq_some_of_iterate_eq_some fun x y => (h x y).1,
    iterate_eq_some_of_iterate_eq_some fun x y => (h y x).2⟩

/-- If a function `s` grows by `d` along each step of a partial map `g`, then it grows by `n • d`
along `n` steps. -/
theorem eq_add_nsmul_of_iterate_eq_some {A : Type*} [AddMonoid A] {g : α → Option α} {s : α → A}
    {d : A} (hs : ∀ x y, g x = some y → s y = s x + d) {n : ℕ} {x y : α}
    (h : iterate g n x = some y) : s y = s x + n • d :=
  iterate_induction (p := fun n y => s y = s x + n • d) (by rw [zero_nsmul, add_zero])
    (fun n y z hyz hy => by rw [hs y z hyz, hy, succ_nsmul, add_assoc]) h

/-- If a function `s` drops by `d` along each step of a partial map `g`, then it drops by `n • d`
along `n` steps. -/
theorem add_nsmul_eq_of_iterate_eq_some {A : Type*} [AddMonoid A] {g : α → Option α} {s : α → A}
    {d : A} (hs : ∀ x y, g x = some y → s y + d = s x) {n : ℕ} {x y : α}
    (h : iterate g n x = some y) : s y + n • d = s x :=
  iterate_induction (p := fun n y => s y + n • d = s x) (by rw [zero_nsmul, add_zero])
    (fun n y z hyz hy => by rw [succ_nsmul', ← add_assoc, hs y z hyz, hy]) h

/-- If each step of a partial map `g` lowers a function `s` with values in the natural numbers, then
`s` drops by at least `n` along `n` steps. -/
theorem add_le_of_iterate_eq_some {g : α → Option α} {s : α → ℕ}
    (hs : ∀ x y, g x = some y → s y < s x) {n : ℕ} {x y : α} (h : iterate g n x = some y) :
    s y + n ≤ s x :=
  iterate_induction (p := fun n y => s y + n ≤ s x) le_rfl
    (fun n y z hyz hy => by have := hs y z hyz; omega) h

/-- If no step of a partial map `g` lowers a function `s`, then its iterates do not lower `s`. -/
theorem le_of_iterate_eq_some {β : Type*} [Preorder β] {g : α → Option α} {s : α → β}
    (hs : ∀ x y, g x = some y → s x ≤ s y) {n : ℕ} {x y : α} (h : iterate g n x = some y) :
    s x ≤ s y :=
  iterate_induction (p := fun _ y => s x ≤ s y) le_rfl (fun _ y z hyz hy => hy.trans (hs y z hyz)) h

/-- The iterates of a map that is defined everywhere are defined everywhere. -/
theorem isSome_iterate {g : α → Option α} (h : ∀ x, (g x).isSome) (n : ℕ) (x : α) :
    (iterate g n x).isSome := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x)
    rw [iterate_succ, hy, Option.bind_some]
    exact ih y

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

/-- If the `n`-th iterate of `g` is defined at `x` only when `n ≤ s`, then the trajectory of `x`
stops. -/
theorem exists_iterate_eq_none_of_isSome_imp_le {g : α → Option α} {s : WithBot ℤ} {x : α}
    (h : ∀ n : ℕ, (iterate g n x).isSome → (n : WithBot ℤ) ≤ s) : ∃ n, iterate g n x = none := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬(n : WithBot ℤ) ≤ s := by
    induction s using WithBot.recBotCoe with
    | bot => exact ⟨0, by simp⟩
    | coe a => exact ⟨a.toNat + 1, by rw [WithBot.natCast_le_some_iff]; omega⟩
  exact ⟨n, Option.not_isSome_iff_eq_none.1 (mt (h n) hn)⟩

end Option
