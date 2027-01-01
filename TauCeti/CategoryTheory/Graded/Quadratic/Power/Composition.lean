/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Power.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Composition of positive composable tensor powers

In the free tensor category of a split linear quiver, composition in positive
degrees is concatenation. We use `Power.lift` to extend `Power.step` from a
single last arrow to a whole path. For `comp u v` we travel first along `v`
and then along `u`. The index `n + 1 + m` counts the internal vertices of
`v`, the joining vertex and the internal vertices of `u`, in that order.

This is the free composition used before passing to the quadratic quotient in
Mazorchuk–Ovsienko–Stroppel, *Quadratic duals, Koszul dual functors, and
applications*, §4.1.
-/

public section

namespace TauCeti.Quadratic.Power

noncomputable section

variable {R : Type*} [CommSemiring R] {ι : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]
  {i j k t : ι} {l m n : ℕ}

/-- Compose two tensors by adjoining the arrows of the later one on the left. -/
def comp : ∀ {m : ℕ} {k : ι},
    Power R V m j k →ₗ[R] Power R V n i j →ₗ[R] Power R V (n + 1 + m) i k
  | 0, _ => (step R j).comp (arrow R).symm.toLinearMap
  | m + 1, _ => lift fun x =>
    ((LinearMap.llcomp R _ _ _).comp (step R x)).compl₂ (comp (m := m))

@[simp]
theorem arrow_comp (a : V j k) (v : Power R V n i j) :
    comp (arrow R a) v = step R j a v := by
  simp [comp]

@[simp]
theorem step_comp (a : V k t) (u : Power R V m j k) (v : Power R V n i j) :
    comp (step R k a u) v = step R k a (comp u v) := by
  simp [comp]

/-- Reindexing a path with a distinguished last arrow reindexes its prefix. -/
theorem cast_step (h : m = n) (a : V j k) (v : Power R V m i j) :
    LinearEquiv.cast (R := R) (M := fun d => ↥(Power R V d i k)) (congrArg Nat.succ h)
      (step R j a v) =
    step R j a (LinearEquiv.cast (R := R) (M := fun d => ↥(Power R V d i j)) h v) := by
  rw [LinearEquiv.cast_congrArg]
  exact (LinearEquiv.map_cast (fun d => step (n := d) R j a) h v).symm

/-- Composition with a single initial arrow is `prepend`. -/
theorem comp_arrow (u : Power R V m j k) (a : V i j) :
    LinearEquiv.cast (R := R) (M := fun d => ↥(Power R V d i k)) (Nat.one_add m)
      (comp u (arrow R a)) = prepend m k a u := by
  induction m generalizing k with
  | zero =>
    obtain ⟨b, rfl⟩ := (arrow (V := V) (i := j) (j := k) R).surjective u
    simp
  | succ m ih =>
    induction u using step_induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | cons x b v =>
      rw [step_comp, cast_step (Nat.one_add m), ih, prepend_step]

/-- Concatenation is associative after identifying the two counts of internal vertices. -/
theorem comp_assoc (u : Power R V l k t) (v : Power R V m j k) (w : Power R V n i j) :
    LinearEquiv.cast (R := R) (M := fun d => ↥(Power R V d i t))
      (Nat.add_assoc (n + 1) (m + 1) l) (comp u (comp v w)) = comp (comp u v) w := by
  induction l generalizing t with
  | zero =>
    obtain ⟨a, rfl⟩ := (arrow (V := V) (i := k) (j := t) R).surjective u
    simp
  | succ l ih =>
    induction u using step_induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | cons x a z =>
      simp only [step_comp, cast_step (Nat.add_assoc (n + 1) (m + 1) l), ih]

end

end TauCeti.Quadratic.Power
