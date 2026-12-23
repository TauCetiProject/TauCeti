/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Determinant
import TauCeti.NumberTheory.NumberField.Global.Ideles.Scalar

/-! # The quadratic determinant character

For a quadratic extension of number fields the determinant pulls the idele class sign back
to a continuous character of `GL n (𝔸_K)` trivial on `GL n K`.
-/

public noncomputable section
open Matrix NumberField
namespace TauCeti.ClassFieldTheory
variable (K : Type) (L : Type*) [Field K] [NumberField K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]

/-- The quadratic character on invertible adelic matrices obtained by taking determinants. -/
def quadraticDetCharacter (n : Type*) [Fintype n] [DecidableEq n] :
    GL n (AdeleRing (𝓞 K) K) →ₜ* ℤˣ :=
  ((quadraticIdeleClassCharacterContinuous K L).comp
    (QuotientTopGroup.mk (IdeleGroup.principalSubgroup (𝓞 K) K))).compDet n

@[simp] theorem quadraticDetCharacter_apply {n : Type*} [Fintype n] [DecidableEq n]
    (g : GL n (AdeleRing (𝓞 K) K)) :
    quadraticDetCharacter K L n g =
      quadraticIdeleClassCharacter K L (GeneralLinearGroup.det g) := by
  simp [quadraticDetCharacter]

/-- The adelic determinant character is trivial on invertible matrices over `K`. -/
@[simp↓] theorem quadraticDetCharacter_map_algebraMap_eq_one
    {n : Type*} [Fintype n] [DecidableEq n] (g : GL n K) :
    quadraticDetCharacter K L n (GeneralLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K)) g) =
      1 := by
  rw [quadraticDetCharacter_apply, GeneralLinearGroup.det_map_algebraMap_adeleRing,
    IdeleClassGroup.mk_unitEmbedding, map_one]
end TauCeti.ClassFieldTheory
