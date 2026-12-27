/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.LinearAlgebra.TensorPower.Symmetric.Comparison
import Mathlib.Data.ZMod.Basic

/-!
# Symmetric tensors and the symmetric power of a plane in positive characteristic

Checks of `TauCeti.LinearAlgebra.TensorPower.Symmetric.Comparison` in rank two.

* In characteristic `p` and degree `p` the natural map from the symmetric tensors to the symmetric
  power is not bijective, since `p.choose 1 = p` vanishes.
* Over `𝔽₂` and in degree `3` it is bijective, although `3! = 6` vanishes.
-/

public section

open TensorPower

namespace TauCeti.Examples

/-- In characteristic `p` the natural map is not bijective on a free module of rank two in degree
`p`. -/
theorem not_bijective_symmetricTensorsToSymmetricPower_of_charP {R M : Type*} [CommSemiring R]
    [Nontrivial R] [AddCommMonoid M] [Module R M] (p : ℕ) [CharP R p] (hp : p ≠ 0)
    (b : Module.Basis (Fin 2) R M) :
    ¬ Function.Bijective (symmetricTensorsToSymmetricPower R M p) := fun h ↦ by
  have := (symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose b).1 h 1
    (Nat.one_le_iff_ne_zero.2 hp)
  simp at this

/-- Over `𝔽₂` the natural map is bijective on a plane in degree `3`. -/
example : Function.Bijective (symmetricTensorsToSymmetricPower (ZMod 2) (Fin 2 → ZMod 2) 3) :=
  (symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose (Pi.basisFun _ _)).2 (by decide)

/-- Over `𝔽₂` the factorial of `3` is not a unit. -/
example : ¬ IsUnit ((3).factorial : ZMod 2) := by decide

end TauCeti.Examples
