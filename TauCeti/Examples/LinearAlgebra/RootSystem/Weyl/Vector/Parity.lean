/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Parity
import Mathlib.Algebra.CharP.Two

/-!
# Checks for the parity of coweights and the fusion sign

The parity `ε(μ) = ⟨2ρ, μ⟩ mod 2` of a tuple of coweights is additive over the legs, so the unit
tuple is even for every set of legs, and the parity of a disjoint union of legs is the sum of the
parities of its parts. For `GL_2` the minuscule coweight `(1, 0)`, whose Schubert variety is the
projective line `ℙ¹` (the same as for the minuscule coweight of `PGL_2`), has dimension `1` and is
odd. Two such legs have total dimension `2` and are even, as is their collision `(2, 0)`; reading
off the parity of a single leg would give `1`.

The commutativity constraint of the fusion product is corrected by Mathlib's sign
`(-1 : ℤˣ) ^ (e * f)` for parities `e f : ZMod 2`. It is `-1` exactly at the odd/odd pair, it is
multiplicative in each slot (`uzpow_add`), and its image in a field of characteristic two is `1`.
-/

open RootPairing TauCeti TauCeti.GeneralLinear

section Legs

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Finite ι]
  (P : RootPairing ι ℤ M N) (b : P.Base)

-- The unit tuple, every leg labelled by the zero coweight, has parity `0` for every set of legs.
example (I : Type*) [Fintype I] : ∑ _i : I, P.coweightParity b 0 = 0 := by
  simp

-- The parity of a tuple is unchanged when legs collide and their coweights are added.
example (I : Type*) [Fintype I] (μ : I → N) :
    ∑ i, P.coweightParity b (μ i) = P.coweightParity b (∑ i, μ i) :=
  (map_sum _ _ _).symm

-- On a disjoint union of legs the parity is the sum of the parities of the two parts.
example (I J : Type*) [Fintype I] [Fintype J] (μ : I ⊕ J → N) :
    ∑ i, P.coweightParity b (μ i) =
      ∑ i, P.coweightParity b (μ (.inl i)) + ∑ j, P.coweightParity b (μ (.inr j)) :=
  Fintype.sum_sum_type _

end Legs

section GeneralLinear

-- Coweights of `GL_2` are written `fun a ↦ ![μ₀, μ₁] a.down` on the universe-lifted indices.

-- The minuscule coweight `(1, 0)` of `GL_2` has dimension `1`.
example : (diagonalRootDatum.{0} 2).toLinearMap
    (twoWeylVector (diagonalRootDatum.{0} 2) (diagonalRootBase 1))
      (fun a ↦ ![1, 0] a.down) = 1 := by
  rw [toLinearMap_twoWeylVector_diagonalRootBase_apply]
  simp [← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two]

-- It has parity `1`.
example : (diagonalRootDatum.{0} 2).coweightParity (diagonalRootBase 1)
    (fun a ↦ ![1, 0] a.down) = 1 := by
  rw [coweightParity_diagonalRootBase]
  simp [← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two]

-- The unit has dimension `0` and parity `0`.
example : (diagonalRootDatum.{0} 2).toLinearMap
    (twoWeylVector (diagonalRootDatum.{0} 2) (diagonalRootBase 1)) 0 = 0 := by
  simp

example : (diagonalRootDatum.{0} 2).coweightParity (diagonalRootBase 1) 0 = 0 := by
  simp

-- Two minuscule legs have parity `0`, not the parity `1` of either leg.
example : ∑ _i : Fin 2, (diagonalRootDatum.{0} 2).coweightParity (diagonalRootBase 1)
    (fun a ↦ ![1, 0] a.down) = 0 := by
  rw [coweightParity_diagonalRootBase]
  simp [← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two, CharTwo.two_eq_zero]

-- Their collision `(2, 0)` has dimension `2` and parity `0`.
example : (diagonalRootDatum.{0} 2).toLinearMap
    (twoWeylVector (diagonalRootDatum.{0} 2) (diagonalRootBase 1))
      (fun a ↦ ![2, 0] a.down) = 2 := by
  rw [toLinearMap_twoWeylVector_diagonalRootBase_apply]
  simp [← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two]

example : (diagonalRootDatum.{0} 2).coweightParity (diagonalRootBase 1)
    (fun a ↦ ![2, 0] a.down) = 0 := by
  rw [coweightParity_diagonalRootBase]
  simp [← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two, CharTwo.two_eq_zero]

end GeneralLinear

section Sign

-- At the parity pairs `(0, 0)`, `(0, 1)`, `(1, 0)` and `(1, 1)` the corrections are `1`, `1`, `1`
-- and `-1`.
example : (-1 : ℤˣ) ^ ((0 : ZMod 2) * 0) = 1 := by decide
example : (-1 : ℤˣ) ^ ((0 : ZMod 2) * 1) = 1 := by decide
example : (-1 : ℤˣ) ^ ((1 : ZMod 2) * 0) = 1 := by decide
example : (-1 : ℤˣ) ^ ((1 : ZMod 2) * 1) = -1 := by decide

-- The correction is multiplicative in the first slot.
example (e f g : ZMod 2) : (-1 : ℤˣ) ^ ((e + f) * g) = (-1) ^ (e * g) * (-1) ^ (f * g) := by
  rw [add_mul, uzpow_add]

-- The correction is multiplicative in the second slot.
example (e f g : ZMod 2) : (-1 : ℤˣ) ^ (e * (f + g)) = (-1) ^ (e * f) * (-1) ^ (e * g) := by
  rw [mul_add, uzpow_add]

-- With `e = f = g = 1` the first-slot law reads `1 = (-1) (-1)`.
example : (-1 : ℤˣ) ^ (((1 : ZMod 2) + 1) * 1) = 1 ∧
    (-1 : ℤˣ) ^ ((1 : ZMod 2) * 1) * (-1) ^ ((1 : ZMod 2) * 1) = 1 := by
  decide

-- With `e = f = 1` and `g = 0` the second-slot law reads `-1 = (-1) 1`.
example : (-1 : ℤˣ) ^ ((1 : ZMod 2) * (1 + 0)) = -1 ∧
    (-1 : ℤˣ) ^ ((1 : ZMod 2) * 1) * (-1) ^ ((1 : ZMod 2) * 0) = -1 := by
  decide

-- In a field of characteristic two every correction, including the odd/odd one, maps to `1`.
example {K : Type*} [Field K] [CharP K 2] (e f : ZMod 2) :
    (((-1 : ℤˣ) ^ (e * f) : ℤˣ) : K) = 1 := by
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (e * f)) with h | h <;> simp [h, CharTwo.neg_eq]

end Sign
