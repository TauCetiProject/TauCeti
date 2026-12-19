/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Chains

/-!
# Change of coefficients and the cross product of cubical chains

A ring homomorphism `φ : R →+* R'` applies coefficientwise to cubical chains
(`TauCeti.CubicalChain.mapRingHom`, `TauCeti.NormalizedCubicalChain.mapRingHom`). It is
multiplicative for the cross product, `φ (a × b) = φ a × φ b`, since the coefficient of the cross
product of two cubes is the product of their coefficients.

## Main results

* `TauCeti.CubicalChain.mapRingHom_crossProduct`: change of coefficients commutes with the cross
  product of cubical chains.
* `TauCeti.NormalizedCubicalChain.mapRingHom_crossProduct`: change of coefficients commutes with
  the cross product of normalized cubical chains.
-/

public section

noncomputable section

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {R R' : Type*}

/-- **Change of coefficients commutes with the cross product of cubical chains**: the coefficient
of the cross product of two cubes is the product of their coefficients, and `φ` is
multiplicative. -/
theorem CubicalChain.mapRingHom_crossProduct [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    {p q : ℕ} (a : CubicalChain X R p)
    (b : CubicalChain Y R q) :
    CubicalChain.mapRingHom (X × Y) φ (p + q) (CubicalChain.crossProduct X Y R p q a b) =
      CubicalChain.crossProduct X Y R' p q (CubicalChain.mapRingHom X φ p a)
        (CubicalChain.mapRingHom Y φ q b) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single c r =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' hb hb' => simp [hb, hb']
    | single d s => simp

namespace NormalizedCubicalChain

/-- **Change of coefficients commutes with the cross product of normalized cubical chains.** -/
theorem mapRingHom_crossProduct [CommRing R] [CommRing R'] (φ : R →+* R') {p q : ℕ}
    (a : NormalizedCubicalChain X R p)
    (b : NormalizedCubicalChain Y R q) :
    mapRingHom (X × Y) φ (p + q) (crossProduct X Y R p q a b) =
      crossProduct X Y R' p q (mapRingHom X φ p a) (mapRingHom Y φ q b) := by
  induction a using Submodule.Quotient.induction_on with
  | H a =>
    induction b using Submodule.Quotient.induction_on with
    | H b =>
      rw [crossProduct_mk, mapRingHom_mk, mapRingHom_mk, mapRingHom_mk, crossProduct_mk,
        CubicalChain.mapRingHom_crossProduct]

end NormalizedCubicalChain

end TauCeti
