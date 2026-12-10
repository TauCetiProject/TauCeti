/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.RingTheory.RootsOfUnity.Adjacency

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Prime.Int
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-!
# Adjacent roots of unity

Every root is adjacent to itself. Over `ℤ`, which is separated at `2`, the roots `1` and `-1` are
adjacent, and so are the conjugate primitive fourth roots `i` and `-i` in the Gaussian integers.
Over `ℂ`, which is separated at no prime, `i` and `-i` are not adjacent, so the primitive fourth
roots of unity in `ℂ` are not connected: the `2`-adic hypothesis for `4 ∣ n` cannot be dropped.
For `n = 2` no hypothesis is needed: the primitive square roots of unity in a domain of
characteristic zero form the singleton `{-1}`, connected over `ℚ`, although `ℚ` is separated at
no prime.
-/

public section

namespace TauCeti.Examples

/-- A complex root is adjacent to itself. -/
example : RootAdjacent ℂ Complex.I Complex.I :=
  .refl _

/-- The integral roots `1` and `-1` are adjacent: `1 ^ 2 = (-1) ^ 2` and `ℤ` is separated at `2`. -/
example : RootAdjacent ℤ 1 (-1) :=
  .of_pow_prime_pow_eq Nat.prime_two (e := 1) (by norm_num)
    (isHausdorff_span_singleton_iff_not_isUnit.2
      (Nat.prime_iff_prime_int.1 Nat.prime_two).not_isUnit)

/-- The distinct complex roots `i` and `-i` are not adjacent: `ℂ` is separated at no prime. -/
example : ¬RootAdjacent ℂ Complex.I (-Complex.I) := by
  rw [rootAdjacent_iff_eq]
  intro h
  have h' := congrArg Complex.im h
  norm_num at h'

/-- The primitive fourth roots `i`, `-i` of unity in `ℂ` are not connected. -/
example : ¬Relation.IsChainConnectedOn (RootAdjacent ℂ) {Complex.I, -Complex.I} := by
  rw [Relation.isChainConnectedOn_pair_iff, rootAdjacent_iff_eq]
  intro h
  have h' := congrArg Complex.im h
  norm_num at h'

/-- The conjugate primitive fourth roots `i` and `-i` are adjacent in the Gaussian integers, which
are separated at `2`. -/
example : RootAdjacent GaussianInt ⟨0, 1⟩ ⟨0, -1⟩ := by
  refine .of_pow_prime_pow_eq Nat.prime_two (e := 1) (by ext <;> simp [sq])
    (isHausdorff_span_singleton_iff_not_isUnit.2 fun h ↦ ?_)
  have := (Zsqrtd.isUnit_iff_norm_isUnit _).mp h
  simp [Zsqrtd.norm, Int.isUnit_iff] at this

/-- The primitive square roots of unity in `ℤ` form the singleton `{-1}`. -/
example : {ξ : ℤ | IsPrimitiveRoot ξ 2} = {-1} :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.eq_neg_one_of_two_right,
    fun h ↦ (Set.mem_singleton_iff.mp h) ▸ IsPrimitiveRoot.neg_one 0 (by norm_num)⟩

/-- The primitive square roots of unity in `ℚ` are connected, with no separation hypothesis. -/
example : Relation.IsChainConnectedOn (RootAdjacent ℚ) {ξ : ℚ | IsPrimitiveRoot ξ 2} :=
  isChainConnectedOn_setOf_isPrimitiveRoot (IsPrimitiveRoot.neg_one 0 (by norm_num))
    fun p hp hp2 h ↦ absurd h <| by
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      decide

end TauCeti.Examples
