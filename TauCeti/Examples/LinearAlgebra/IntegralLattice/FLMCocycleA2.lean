/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.FLMCocycle
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic

/-!
# The FLM cocycle on the `A₂` root lattice

This file exercises the FLM cocycle and its native twisted group algebra on the ordinary rank-two
root lattice. The ordered simple roots have Gram matrix `!![2, -1; -1, 2]`, so their odd pairing
makes the corresponding twisted basis charges anticommute.
-/

public section

namespace TauCeti.IntegralLattice.FLMCocycleA2

open Module

/-- The standard simple-root basis of `A₂`. -/
noncomputable abbrev simpleRootBasis : Basis (Fin 2) ℤ (typeARootLattice 2) :=
  typeASimpleRootBasis 2

/-- The first simple root of `A₂`, as a lattice vector. -/
noncomputable abbrev alphaZero : typeARootLattice 2 := simpleRootBasis 0

/-- The second simple root of `A₂`, as a lattice vector. -/
noncomputable abbrev alphaOne : typeARootLattice 2 := simpleRootBasis 1

/-- In the standard order, the FLM exponent from the first simple root to the second is zero. -/
theorem cocycleExponent_alphaZero_alphaOne :
    cocycleExponent (typeARootLattice 2) simpleRootBasis alphaZero alphaOne = 0 := by
  simp

/-- In the reverse order, the FLM exponent sees the off-diagonal Cartan entry `-1`. -/
theorem cocycleExponent_alphaOne_alphaZero :
    cocycleExponent (typeARootLattice 2) simpleRootBasis alphaOne alphaZero = -1 := by
  rw [cocycleExponent_basis]
  norm_num
  have h := congrFun₂ (gramMatrix_typeASimpleRootBasis 2) 1 0
  rw [CartanMatrix.A_two] at h
  norm_num at h
  simpa only [alphaZero, alphaOne, simpleRootBasis, gramMatrix_apply] using h

/-- The two simple roots have odd integral pairing. -/
theorem integralForm_alphaZero_alphaOne :
    (typeARootLattice 2).integralForm alphaZero alphaOne = -1 := by
  have h := congrFun₂ (gramMatrix_typeASimpleRootBasis 2) 0 1
  rw [CartanMatrix.A_two] at h
  norm_num at h
  simpa only [alphaZero, alphaOne, simpleRootBasis, gramMatrix_apply] using h

/-- The two simple-root charges anticommute in the native FLM twisted group algebra over `ℤ`. -/
theorem of_alphaZero_mul_of_alphaOne :
    (TwistedMonoidAlgebra.of (.ofAdd alphaZero) :
        FLMTwistedGroupAlgebra ℤ (typeARootLattice 2) simpleRootBasis) *
        TwistedMonoidAlgebra.of (.ofAdd alphaOne) =
      -TwistedMonoidAlgebra.of (.ofAdd alphaOne) *
        TwistedMonoidAlgebra.of (.ofAdd alphaZero) := by
  rw [flm_of_commute ℤ (typeARootLattice 2) simpleRootBasis
    (isEven_typeARootLattice 2) alphaZero alphaOne, integralForm_alphaZero_alphaOne]
  norm_num

/-- Reversing the simple-root order gives the explicit charge-cochain algebra equivalence. -/
noncomputable def reverseBasisEquiv :
    FLMTwistedGroupAlgebra ℤ (typeARootLattice 2) simpleRootBasis ≃ₐ[ℤ]
      FLMTwistedGroupAlgebra ℤ (typeARootLattice 2)
        (simpleRootBasis.reindex (Equiv.swap (0 : Fin 2) 1)) :=
  flmBasisChangeEquiv ℤ (typeARootLattice 2) simpleRootBasis
    (simpleRootBasis.reindex (Equiv.swap (0 : Fin 2) 1)) (isEven_typeARootLattice 2)

/-- The identity lattice isometry induces the native FLM algebra equivalence. -/
noncomputable def identityIsometryEquiv :
    FLMTwistedGroupAlgebra ℤ (typeARootLattice 2) simpleRootBasis ≃ₐ[ℤ]
      FLMTwistedGroupAlgebra ℤ (typeARootLattice 2)
        ((Isometry.refl (typeARootLattice 2)).carrierBasisEquiv (Fin 2) simpleRootBasis) :=
  flmIsometryEquiv ℤ (typeARootLattice 2) simpleRootBasis (typeARootLattice 2)
    (Isometry.refl (typeARootLattice 2))

/-- The identity isometry followed by reversal of the simple-root order uses the same explicit
charge cochain as the basis-change comparison. -/
noncomputable def identityReverseBasisEquiv :
    FLMTwistedGroupAlgebra ℤ (typeARootLattice 2) simpleRootBasis ≃ₐ[ℤ]
      FLMTwistedGroupAlgebra ℤ (typeARootLattice 2)
        (simpleRootBasis.reindex (Equiv.swap (0 : Fin 2) 1)) :=
  flmIsometryBasisEquiv ℤ (typeARootLattice 2) simpleRootBasis (typeARootLattice 2)
    (simpleRootBasis.reindex (Equiv.swap (0 : Fin 2) 1))
    (Isometry.refl (typeARootLattice 2)) (isEven_typeARootLattice 2)

end TauCeti.IntegralLattice.FLMCocycleA2
