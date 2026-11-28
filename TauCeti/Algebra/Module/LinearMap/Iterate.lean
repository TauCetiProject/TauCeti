/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Rat
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Iterates of additive and linear maps

Mathlib records that the iterates `f^[n]` of an additive map preserve zero, addition, negation
and integer multiples (`iterate_map_zero`, `iterate_map_add`, ...). This file adds finite sums
and rational scalar multiplication, and the fact that once an iterate kills a vector, every
later iterate kills it too. A semilinear iterate with trivial scalar twist is bundled as an
endomorphism by `LinearMap.linearIterateOfAlgEquiv`.

## Main results

* `TauCeti.iterate_map_eq_zero_of_le`: an iterate killing a vector is followed by iterates
  killing it.
* `TauCeti.iterate_map_sum`: the iterates of an additive map preserve finite sums.
* `TauCeti.iterate_map_rat_smul`: the iterates of an additive map between `ℚ`-modules preserve
  rational scalar multiplication.
-/

public section

namespace TauCeti

variable {F M : Type*} [FunLike F M M]

/-- Once an iterate of a zero-preserving map kills a vector, every later iterate kills it too. -/
theorem iterate_map_eq_zero_of_le [Zero M] [ZeroHomClass F M M] (f : F) {x : M} {n m : ℕ}
    (hn : f^[n] x = 0) (hnm : n ≤ m) : f^[m] x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [add_comm, Function.iterate_add_apply, hn, iterate_map_zero]

/-- The iterates of an additive map preserve finite sums. -/
theorem iterate_map_sum [AddCommMonoid M] [AddMonoidHomClass F M M] (f : F) {ι : Type*}
    (n : ℕ) (s : Finset ι) (g : ι → M) : f^[n] (∑ i ∈ s, g i) = ∑ i ∈ s, f^[n] (g i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

/-- The iterates of an additive map between `ℚ`-modules preserve rational scalar
multiplication. -/
theorem iterate_map_rat_smul [AddCommGroup M] [Module ℚ M] [AddMonoidHomClass F M M] (f : F)
    (n : ℕ) (q : ℚ) (x : M) : f^[n] (q • x) = q • f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_rat_smul, Function.iterate_succ_apply']

end TauCeti

namespace LinearMap

/-- When the scalar automorphism raised to the `n`th power is the identity, the `n`th
iterate of a semilinear endomorphism is linear over the original semiring. -/
def linearIterateOfAlgEquiv {F E V : Type*} [CommSemiring F] [Semiring E] [Algebra F E]
    [AddCommMonoid V] [Module E V] (σ : E ≃ₐ[F] E) (φ : V →ₛₗ[(σ.toRingEquiv : E →+* E)] V)
    {n : ℕ} (hn : σ ^ n = 1) : Module.End E V where
  toFun := φ^[n]
  map_add' := iterate_map_add φ n
  map_smul' a v := by
    rw [TauCeti.iterate_map_smulₛₗ φ]
    change σ^[n] a • _ = a • _
    rw [← AlgEquiv.coe_pow, hn, AlgEquiv.one_apply]

@[simp] theorem linearIterateOfAlgEquiv_apply {F E V : Type*} [CommSemiring F] [Semiring E]
    [Algebra F E] [AddCommMonoid V] [Module E V] (σ : E ≃ₐ[F] E)
    (φ : V →ₛₗ[(σ.toRingEquiv : E →+* E)] V) {n : ℕ} (hn : σ ^ n = 1) (v : V) :
    linearIterateOfAlgEquiv σ φ hn v = φ^[n] v := (rfl)

end LinearMap
