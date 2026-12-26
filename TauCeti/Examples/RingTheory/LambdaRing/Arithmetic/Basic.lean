/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
import TauCeti.RingTheory.LambdaRing.Arithmetic.FrobeniusLift
import TauCeti.RingTheory.LambdaRing.Arithmetic.MvPolynomial

/-!
# Checks for arithmetic `Λ`-rings

On `ℤ` the Adams operations are the identity, not power maps, and the second Witt coordinate of the
coaction at `2` is `-1`. On the toric ring `ℤ[T]` they are `T ↦ T ^ n`. The field `𝔽₂` has no
`Λ`-structure, although its identity map lifts the squaring map modulo `2`: the Adams operations
alone do not see torsion. The ring automorphism `T ↦ T + 1` of `ℤ[T]` is not a `Λ`-map.
-/

open TauCeti ArithmeticLambdaStructure MvPolynomial

-- `ψ_2(2) = 2` on `ℤ`, not `2 ^ 2`.
example : int.adams 2 2 = 2 := by simp

-- The second coordinate of the coaction of `ℤ` at `2` is `-1`, since `2 = 2 ^ 2 + 2 * (-1)`.
example : (int.coaction 2).coeff 2 = -1 := by
  have h := int.adams_eq_pow_add (p := 2) Nat.prime_two 2
  simp only [int_adams, RingHom.id_apply, PNat.val_ofNat, Nat.cast_ofNat] at h
  lia

-- `ψ_2(T) = T ^ 2` and `ψ_3(T) = T ^ 3` on the toric ring `ℤ[T]`.
example : (int.mvPolynomial Unit).adams 2 (X ()) = X () ^ 2 := by simp

example : (int.mvPolynomial Unit).adams 3 (X ()) = X () ^ 3 := by simp

-- The identity of `𝔽₂` lifts the squaring map, but `𝔽₂` has no `Λ`-structure.
example (a : ZMod 2) : RingHom.id (ZMod 2) a = a ^ 2 := by
  revert a; decide

example : IsEmpty (ArithmeticLambdaStructure (ZMod 2)) :=
  ⟨fun Λ ↦ have := Λ.charZero; two_ne_zero (α := ZMod 2) (by decide)⟩

-- No `Λ`-map of the toric ring `ℤ[T]` sends `T` to `T + 1`: comparing the values at `T = 1` of
-- `f(ψ_2(T)) = (T + 1) ^ 2` and `ψ_2(f(T)) = T ^ 2 + 1` gives `4 = 2`.
example (f : ArithmeticLambdaHom (int.mvPolynomial Unit) (int.mvPolynomial Unit)) :
    f (X ()) ≠ X () + 1 := fun hf ↦ by
  have h := congrArg (eval fun _ ↦ 1) (f.map_adams 2 (X ()))
  simp [hf] at h
