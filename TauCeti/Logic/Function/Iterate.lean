/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Iterate

/-!
# Iterates of self-maps

This file records `Function.iterate_two`, which writes the second iterate `f^[2]` as `f ∘ f`, and a
criterion for simulating the iterates of one function by another, and
`Function.LeftInverse.iterate_iterate_of_le` and `Function.LeftInverse.iterate_iterate_of_ge`,
which cancel `j` steps of a left inverse against `n ≥ j` steps of the map it inverts, and `j`
steps of a map against `n ≥ j` steps of its left inverse, and
`Function.iterate_comp_right_apply`, which computes the iterates of precomposition with a map,
and `Function.iterate_apply_apply_iterate_apply`, which cancels `m` steps of `S` after `f` against
`m` steps of `T` before it when a single step cancels,
and `Function.setOf_mem_and_apply_eq_of_iterate`, which reads a unique fixed point of `f` off a
unique fixed point of `f^[n]`, and `Function.setOf_mem_and_iterate_mul_eq`, which identifies the
fixed points of `f^[k * n]` in a set with those of `f^[n]` when the former are fixed by `f^[n]`.
For a self-equivalence `e`, `Equiv.iterate_apply_iterate_symm_apply` and
`Equiv.iterate_symm_apply_iterate_apply` cancel `n` steps of `e` against `n` steps of `e.symm`.

Read `f : α → α` and `g : β → β` as the one-step transitions of two discrete-time systems and
`Φ : α → β` as a translation of the states of the first into states of the second. Say that `g`
*simulates* `f` along `Φ` when every single step of `f` is matched by finitely many steps of `g`
on the translated states. `TauCeti.exists_iterate_of_forall_exists_iterate` says that a
simulation of the single steps is automatically a simulation of all the iterates, so a run of `f`
of any length may be replayed as a run of `g`.

This is the form in which a coarse system is compared with a finer one that refines each of its
steps into a finite stretch of its own, of a length that may vary from state to state: only the
single steps have to be inspected, and the lengths of the stretches never have to be tracked.

## Main results

* `TauCeti.exists_iterate_of_forall_exists_iterate`: a simulation of single steps is a simulation
  of iterates.
* `Function.iterate_two`: the second iterate of a self-map is its composite with itself.
* `Function.LeftInverse.iterate_iterate_of_le`: `f^[j] (g^[n] x) = g^[n - j] x` for `j ≤ n` when
  `f` is a left inverse of `g`.
* `Function.LeftInverse.iterate_iterate_of_ge`: `f^[n] (g^[j] x) = f^[n - j] x` for `j ≤ n` when
  `f` is a left inverse of `g`.
* `Function.Injective.of_iterate`, `Function.Surjective.of_iterate`,
  `Function.Bijective.of_iterate`: a self-map with an injective, surjective or bijective positive
  iterate is injective, surjective or bijective.
* `Function.iterate_comp_right_apply`: the iterates of precomposition with `f` are precomposition
  with the iterates of `f`.
* `Function.iterate_apply_apply_iterate_apply`: if `S (f (T a)) = f a` for all `a`, then
  `S^[m] (f (T^[m] a)) = f a`.
* `Function.setOf_mem_and_apply_eq_of_iterate`: a fixed point of `f` that is the only point of `s`
  fixed by `f^[n]` is the only point of `s` fixed by `f`.
* `Function.setOf_mem_and_iterate_mul_eq`: if the points of `s` fixed by `f^[k * n]` are fixed by
  `f^[n]`, the two iterates have the same fixed points in `s`.
* `Equiv.iterate_apply_iterate_symm_apply`, `Equiv.iterate_symm_apply_iterate_apply`: the
  iterates of a self-equivalence and of its inverse cancel.
-/

public section

namespace TauCeti

/-- If every step of `f` is simulated by finitely many steps of `g` along `Φ`, then so is every
iterate of `f`. -/
theorem exists_iterate_of_forall_exists_iterate {α β : Type*} {f : α → α} {g : β → β}
    {Φ : α → β} (h : ∀ a, ∃ m, g^[m] (Φ a) = Φ (f a)) (n : ℕ) (a : α) :
    ∃ m, g^[m] (Φ a) = Φ (f^[n] a) := by
  induction n generalizing a with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨m₁, h₁⟩ := h a
    obtain ⟨m₂, h₂⟩ := ih (f a)
    exact ⟨m₂ + m₁, by rw [Function.iterate_add_apply, h₁, h₂, Function.iterate_succ_apply]⟩

end TauCeti

namespace Function

/-- The second iterate of a self-map is its composite with itself. -/
theorem iterate_two {α : Type*} (f : α → α) : f^[2] = f ∘ f := by
  rw [iterate_succ, iterate_one]

/-- A self-map with an injective positive iterate is injective. -/
theorem Injective.of_iterate {α : Type*} {f : α → α} {n : ℕ} (hn : n ≠ 0) (h : Injective f^[n]) :
    Injective f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact .of_comp (iterate_succ f n ▸ h)

/-- A self-map with a surjective positive iterate is surjective. -/
theorem Surjective.of_iterate {α : Type*} {f : α → α} {n : ℕ} (hn : n ≠ 0)
    (h : Surjective f^[n]) : Surjective f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact .of_comp (iterate_succ' f n ▸ h)

/-- A self-map with a bijective positive iterate is bijective. -/
theorem Bijective.of_iterate {α : Type*} {f : α → α} {n : ℕ} (hn : n ≠ 0) (h : Bijective f^[n]) :
    Bijective f :=
  ⟨h.injective.of_iterate hn, h.surjective.of_iterate hn⟩

/-- If `f` is a left inverse of `g`, then `j` steps of `f` undo `j` of the `n ≥ j` steps of `g`. -/
theorem LeftInverse.iterate_iterate_of_le {α : Type*} {f g : α → α} (h : LeftInverse f g)
    {j n : ℕ} (hj : j ≤ n) (x : α) : f^[j] (g^[n] x) = g^[n - j] x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left, iterate_add_apply, h.iterate j]

/-- If `f` is a left inverse of `g`, then `j` of the `n ≥ j` steps of `f` undo `j` steps of `g`. -/
theorem LeftInverse.iterate_iterate_of_ge {α : Type*} {f g : α → α} (h : LeftInverse f g)
    {j n : ℕ} (hj : j ≤ n) (x : α) : f^[n] (g^[j] x) = f^[n - j] x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left, Nat.add_comm, iterate_add_apply, h.iterate j]

/-- The iterates of precomposition with `f` are precomposition with the iterates of `f`. -/
theorem iterate_comp_right_apply {α β : Type*} (f : α → α) (n : ℕ) (x : α → β) :
    (fun y : α → β ↦ y ∘ f)^[n] x = x ∘ f^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, iterate_succ, comp_assoc]

/-- If one step of `S` after `f` undoes one step of `T` before `f`, then `m` steps of `S` undo `m`
steps of `T`. -/
theorem iterate_apply_apply_iterate_apply {α β : Type*} {S : β → β} {T : α → α} {f : α → β}
    (h : ∀ a, S (f (T a)) = f a) (m : ℕ) (a : α) : S^[m] (f (T^[m] a)) = f a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply, iterate_succ_apply', h, ih]

/-- If `p` is the only point of `s` fixed by `f^[n]`, and `f` fixes `p`, then `p` is the only point
of `s` fixed by `f`, since every fixed point of `f` is fixed by `f^[n]`. -/
theorem setOf_mem_and_apply_eq_of_iterate {α : Type*} {f : α → α} {s : Set α} {p : α} {n : ℕ}
    (h : {z | z ∈ s ∧ f^[n] z = z} = {p}) (hp : f p = p) : {z | z ∈ s ∧ f z = z} = {p} := by
  ext z
  refine ⟨fun ⟨hzs, hz⟩ ↦ ?_, fun (hz : z = p) ↦ hz ▸ ⟨((Set.ext_iff.1 h p).2 rfl).1, hp⟩⟩
  have hz' : z ∈ {z | z ∈ s ∧ f^[n] z = z} := ⟨hzs, iterate_fixed hz n⟩
  rwa [h] at hz'

/-- If every point of `s` fixed by `f^[k * n]` is fixed by `f^[n]`, then the points of `s` fixed by
`f^[k * n]` are those fixed by `f^[n]`, since every fixed point of `f^[n]` is fixed by its
iterates. -/
theorem setOf_mem_and_iterate_mul_eq {α : Type*} {f : α → α} {s : Set α} {k n : ℕ}
    (h : ∀ z ∈ s, f^[k * n] z = z → f^[n] z = z) :
    {z | z ∈ s ∧ f^[k * n] z = z} = {z | z ∈ s ∧ f^[n] z = z} :=
  Set.ext fun z ↦ and_congr_right fun hz ↦ ⟨h z hz, fun hz' ↦ by
    rw [Nat.mul_comm, iterate_mul]
    exact iterate_fixed hz' k⟩

end Function

namespace Equiv

/-- `n` steps of a self-equivalence `e` cancel `n` steps of `e.symm`. -/
@[simp]
theorem iterate_apply_iterate_symm_apply {α : Type*} (e : α ≃ α) (n : ℕ) (a : α) :
    e^[n] (e.symm^[n] a) = a :=
  e.rightInverse_symm.iterate n a

/-- `n` steps of `e.symm` cancel `n` steps of a self-equivalence `e`. -/
@[simp]
theorem iterate_symm_apply_iterate_apply {α : Type*} (e : α ≃ α) (n : ℕ) (a : α) :
    e.symm^[n] (e^[n] a) = a :=
  e.leftInverse_symm.iterate n a

end Equiv
