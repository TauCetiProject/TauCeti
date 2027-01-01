/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Multiplicative cocycles over a map

The generator `A` assigns one factor to each step of an orbit of `T`. The cocycle multiplies
later factors on the left, so when the factors are linear operators the first step acts first.
The cocycle identity splits the product at any intermediate time. A cocycle of invertible factors is
invertible, and injective if the factors are linear operators.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Example 3.2, p. 21.
-/

public section

namespace TauCeti

variable {Ω M : Type*} [Monoid M]

/-- The ordered product of the first `n` values of `A` on the orbit of `x` under `T`,
with the latest value on the left. -/
def cocycle (A : Ω → M) (T : Ω → Ω) : ℕ → Ω → M
  | 0, _ => 1
  | n + 1, x => A (T^[n] x) * cocycle A T n x

@[simp]
theorem cocycle_zero (A : Ω → M) (T : Ω → Ω) (x : Ω) : cocycle A T 0 x = 1 := (rfl)

/-- Appending a step multiplies by the generator at its starting point. -/
theorem cocycle_succ (A : Ω → M) (T : Ω → Ω) (n : ℕ) (x : Ω) :
    cocycle A T (n + 1) x = A (T^[n] x) * cocycle A T n x := (rfl)

@[simp]
theorem cocycle_one (A : Ω → M) (T : Ω → Ω) (x : Ω) : cocycle A T 1 x = A x := by
  simp [cocycle_succ]

/-- Splitting an orbit at time `m` places the remaining `n` factors on the left. -/
theorem cocycle_add (A : Ω → M) (T : Ω → Ω) (m n : ℕ) (x : Ω) :
    cocycle A T (m + n) x = cocycle A T n (T^[m] x) * cocycle A T m x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, cocycle_succ, ih, cocycle_succ, mul_assoc,
      Nat.add_comm m n, Function.iterate_add_apply]

/-- A monoid homomorphism sends a cocycle to the cocycle of the mapped generator. -/
theorem map_cocycle {N F : Type*} [Monoid N] [FunLike F M N] [MonoidHomClass F M N]
    (f : F) (A : Ω → M) (T : Ω → Ω) (n : ℕ) (x : Ω) :
    f (cocycle A T n x) = cocycle (fun y ↦ f (A y)) T n x := by
  induction n with
  | zero => simp
  | succ n ih => rw [cocycle_succ, cocycle_succ, map_mul, ih]

/-- Iterating the generator of the `m`-step cocycle groups the original factors into blocks. -/
theorem cocycle_cocycle_iterate (A : Ω → M) (T : Ω → Ω) (m n : ℕ) (x : Ω) :
    cocycle (cocycle A T m) T^[m] n x = cocycle A T (n * m) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cocycle_succ, ih, Nat.add_mul, one_mul, cocycle_add, ← Function.iterate_mul, mul_comm m]

/-- Prepending a step multiplies on the right by the generator at the base point: the cocycle
over `n + 1` steps from `x` is the cocycle over `n` steps from `T x` after the first factor. -/
theorem cocycle_succ' (A : Ω → M) (T : Ω → Ω) (n : ℕ) (x : Ω) :
    cocycle A T (n + 1) x = cocycle A T n (T x) * A x := by
  rw [Nat.add_comm, cocycle_add, Function.iterate_one, cocycle_one]

/-- A constant generator gives the powers of its value. -/
@[simp]
theorem cocycle_const (a : M) (T : Ω → Ω) (n : ℕ) (x : Ω) :
    cocycle (fun _ ↦ a) T n x = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [cocycle_succ, ih, pow_succ']

/-- A cocycle product is a unit if all its factors are units. -/
theorem isUnit_cocycle {A : Ω → M} {T : Ω → Ω} {n : ℕ} {x : Ω}
    (hx : ∀ j < n, IsUnit (A (T^[j] x))) : IsUnit (cocycle A T n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cocycle_succ]
    exact (hx n n.lt_succ_self).mul (ih fun j hj ↦ hx j (Nat.lt_succ_of_lt hj))

/-- A cocycle of continuous linear operators is injective along an orbit of invertible factors. -/
theorem injective_cocycle {R E : Type*} [Semiring R] [TopologicalSpace E] [AddCommMonoid E]
    [Module R E] {A : Ω → E →L[R] E} {T : Ω → Ω} {n : ℕ} {x : Ω}
    (hx : ∀ j < n, IsUnit (A (T^[j] x))) : Function.Injective ⇑(cocycle A T n x) :=
  (ContinuousLinearMap.isHomeomorph_of_isUnit (isUnit_cocycle hx)).injective

end TauCeti
