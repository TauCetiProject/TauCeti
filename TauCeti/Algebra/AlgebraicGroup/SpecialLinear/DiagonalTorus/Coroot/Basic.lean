/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Basic

/-!
# Recognizing coroots of the diagonal torus of the special linear group

The pairings with the standard weights determine the diagonal entries of a cocharacter on
points over any commutative value algebra.
-/

public section

namespace TauCeti.SpecialLinear

universe u v

/-- If a cocharacter pairs with the standard weights as `1` at `i`, `-1` at `j` and `0`
elsewhere, its value at `c` has diagonal entries `c` at `i`, `c⁻¹` at `j` and `1` elsewhere. -/
theorem pointsMulEquiv_pointsHom_cocharacter_eq_diag2nUnit {r : ℕ} {R : Type u} [CommRing R]
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    {i j : Fin (r + 1)} (hij : i ≠ j)
    (hψ : ∀ k, DiagonalizableGroup.pairing
      (SplitTorus.weightCharacter (diagonalTorusWeight r k)) ψ =
        (if k = i then 1 else 0) - (if k = j then 1 else 0))
    {A : Type v} [CommRing A] [Algebra R A] (c : Aˣ) :
    pointsMulEquiv (R := R) (A := A) (r + 1)
        (Cocharacter.pointsHom A ((diagonalTorusCoordinateMap r R).hom.cocharacter ψ) c) =
      Matrix.SpecialLinearGroup.diag2nUnit hij c := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [BialgHom.pointsHom_cocharacter, mapDomain_diagonalTorusCoordinateMap,
    toGL_pointsMulEquiv_diagonalTorusPoints, Matrix.SpecialLinearGroup.toGL_diag2nUnit]
  congr 1
  funext k
  rw [← SplitTorus.charOfPoint_weightCharacter, ← DiagonalizableGroup.pointsMulEquiv_apply,
    DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom, hψ]
  split_ifs <;> simp_all

end TauCeti.SpecialLinear
