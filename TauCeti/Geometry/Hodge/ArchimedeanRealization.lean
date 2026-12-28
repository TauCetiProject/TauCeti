/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.Dimension

/-!
# Archimedean realizations of a Hodge structure

At a real place, the Betti realization of a motive carries a pure Hodge structure and a real
Betti involution `F∞` that exchanges the Hodge pieces `p` and `w - p`. This file records this
datum and the dimensions of the eigenspaces of `F∞` on a diagonal Hodge piece.

## Main definitions

* `TauCeti.Hodge.ArchimedeanRealization`: a pure Hodge structure on a finite-dimensional space
  with a complex-linear involution `F∞` that commutes with the conjugation and exchanges the
  Hodge pieces `p` and `w - p`.
* `TauCeti.Hodge.ArchimedeanRealization.diagonalMultiplicity`: the dimension of an eigenspace of
  `F∞` on a Hodge piece.

## Main results

* `TauCeti.Hodge.ArchimedeanRealization.ext`: two realizations are equal when their Hodge
  structures and their involutions are equal.
* `TauCeti.Hodge.ArchimedeanRealization.FInfty_FInfty`: `F∞` applied twice is the identity.

## References

* P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*, Proc. Sympos. Pure Math. 33,
  part 2 (1979), §5.3.
-/

public section

namespace TauCeti.Hodge

/-- A pure Hodge structure of weight `w` on a finite-dimensional space with a complex-linear
involution `F∞` that commutes with the conjugation and maps the Hodge piece `a` onto the Hodge
piece `w - a`. -/
@[ext]
structure ArchimedeanRealization (W : Type*) [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ω : Conjugation W) (w : ℤ) where
  /-- The Hodge structure. -/
  hodge : HodgeStructureOn W ω w
  /-- The Betti involution `F∞`. -/
  FInfty : W ≃ₗ[ℂ] W
  /-- `F∞` is an involution. -/
  involutive : Function.Involutive FInfty
  /-- `F∞` commutes with the conjugation. -/
  commute : ∀ x, FInfty (ω.toEquiv x) = ω.toEquiv (FInfty x)
  /-- `F∞` maps the Hodge piece `a` onto the Hodge piece `w - a`. -/
  exchange : ∀ a, (hodge.piece a).map FInfty.toLinearMap = hodge.piece (w - a)

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {w : ℤ}

namespace ArchimedeanRealization

variable [FiniteDimensional ℂ W]

/-- `F∞` applied twice is the identity. -/
@[simp]
theorem FInfty_FInfty (A : ArchimedeanRealization W ω w) (x : W) : A.FInfty (A.FInfty x) = x :=
  A.involutive x

/-- The dimension of the eigenspace of `F∞` for the eigenvalue `(-1) ^ (a + ε)` on the Hodge
piece `a`. -/
noncomputable def diagonalMultiplicity (A : ArchimedeanRealization W ω w) (a : ℤ) (ε : Fin 2) :
    ℕ :=
  Module.finrank ℂ ↥(A.hodge.piece a ⊓
    Module.End.eigenspace A.FInfty.toLinearMap ((-1 : ℂ) ^ (a + ε.val)))

/-- The diagonal multiplicity is the dimension of the eigenspace of `F∞` for `(-1) ^ (a + ε)`
on the Hodge piece `a`. -/
theorem diagonalMultiplicity_def (A : ArchimedeanRealization W ω w) (a : ℤ) (ε : Fin 2) :
    A.diagonalMultiplicity a ε = Module.finrank ℂ ↥(A.hodge.piece a ⊓
      Module.End.eigenspace A.FInfty.toLinearMap ((-1 : ℂ) ^ (a + ε.val))) :=
  (rfl)

end ArchimedeanRealization

end TauCeti.Hodge
