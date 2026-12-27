/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.ChangeBase
public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Reductive.Basic

/-!
# Changing the positive system for a reductive Lie algebra

The central character of a product of an abelian and a Killing Lie algebra depends on
the weight of the abelian factor and the shifted weight of the Killing factor. Changing the
positive roots while fixing these weights leaves the central character unchanged. Apply this
to the centre and the derived algebra to obtain the comparison for a reductive Lie algebra.
-/

public section

namespace TauCeti

open LieAlgebra _root_.LieModule Module

section Product

variable {K Z S : Type*} [Field K] [CharZero K]
  [LieRing Z] [LieAlgebra K Z] [IsLieAbelian Z]
  [LieRing S] [LieAlgebra K S] [IsKilling K S] [FiniteDimensional K S]
  {H : LieSubalgebra K S} [H.IsCartanSubalgebra] [IsTriangularizable K H S]
  (b b' : (IsKilling.rootSystem H).Base)

/-- For a product of an abelian Lie algebra and a Killing Lie algebra, the central character
with weights `ζ` on the abelian factor and `mu` on the Cartan of the Killing factor is independent
of the positive system when the Verma weight is shifted by the negative Weyl vector. -/
theorem productCentralCharacter_sub_weylVector_eq (ζ : Dual K Z) (mu : Dual K H) :
    productCentralCharacter b ζ (mu - weylVector (IsKilling.rootSystem H) b) =
      productCentralCharacter b' ζ (mu - weylVector (IsKilling.rootSystem H) b') :=
  productCentralCharacter_eq_iff_eq_and_vermaCentralCharacter_eq.mpr
    ⟨rfl, vermaCentralCharacter_sub_weylVector_eq b b' mu⟩

end Product

section Reductive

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

end Reductive

end TauCeti
