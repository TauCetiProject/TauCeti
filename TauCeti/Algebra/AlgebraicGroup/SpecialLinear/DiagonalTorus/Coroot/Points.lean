/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot.Basic

/-!
# Coroots of the split maximal torus of the special linear group

`TauCeti.SpecialLinear.pointsMulEquiv_corootPoints` evaluates each coroot of `SL_{r+1}` as a
two-coordinate diagonal matrix over any commutative value algebra.
-/

public section

namespace TauCeti.SpecialLinear

universe u v

variable (R : Type u) [CommRing R]

/-- The coroot `α_{ij}^∨` of the diagonal torus of `SL_{r+1}` sends a unit `c` to the diagonal
matrix with entries `c` at `i`, `c⁻¹` at `j` and `1` elsewhere. -/
@[simp]
theorem pointsMulEquiv_corootPoints (r : ℕ)
    (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) {A : Type v} [CommRing A] [Algebra R A]
    (c : Aˣ) :
    pointsMulEquiv (R := R) (A := A) (r + 1)
        ((splitMaximalTorus R r).corootPoints (diagonalRootDatum.{u} r) p c) =
      Matrix.SpecialLinearGroup.diag2nUnit p.property c := by
  rw [SplitMaximalTorus.corootPoints_def, SplitMaximalTorus.cocharacter_def,
    splitMaximalTorus_coordinateMap]
  apply pointsMulEquiv_pointsHom_cocharacter_eq_diag2nUnit
  intro k
  rw [LinearMap.pairing_coweightCocharacter, SplitTorus.weightCharacter_def,
    toAdd_ofAdd, diagonalRootDatum_toLinearMap]
  exact dotPairing_diagonalTorusWeight_coroot k p

end TauCeti.SpecialLinear
