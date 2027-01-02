/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Reductive.Basic

/-!
# Changing the positive system for a reductive Lie algebra

Fix the weight on the centre and the shifted weight on the Cartan of the
derived algebra. The central character is independent of the choice of
positive roots. The proof reduces to the product of the centre and the derived algebra.
-/

public section

namespace TauCeti

open LieAlgebra _root_.LieModule _root_.Module

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L]
  {H : LieSubalgebra K (derivedSeries K L 1)} [H.IsCartanSubalgebra]
  [IsTriangularizable K H (derivedSeries K L 1)] (b b' : (IsKilling.rootSystem H).Base)

/-- For a reductive Lie algebra, the central character with central weight `ζ` and infinitesimal
weight `mu` on the Cartan subalgebra of the derived algebra is independent of the positive system.
The Verma weights `mu - ρ` and `mu - ρ'`, with the same `ζ`, give the same character. -/
theorem reductiveCentralCharacter_sub_weylVector_eq (ζ : Dual K (center K L)) (mu : Dual K H) :
    reductiveCentralCharacter b ζ (mu - weylVector (IsKilling.rootSystem H) b) =
      reductiveCentralCharacter b' ζ (mu - weylVector (IsKilling.rootSystem H) b') :=
  reductiveCentralCharacter_eq_iff_productCentralCharacter_eq.mpr
    (productCentralCharacter_sub_weylVector_eq b b' ζ mu)

end TauCeti
