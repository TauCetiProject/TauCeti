/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.Points

/-!
# The diagonal torus in a weight Levi

For a weight `w : Fin N → ℤ`, the weight Levi consists of the invertible matrices whose
`(i,j)` entry vanishes when `w i ≠ w j`, so it contains the diagonal matrices. This file constructs
the restriction of functions from a weight Levi to the diagonal torus, and computes it on the
generic matrix and on points.

## Main declarations

* `TauCeti.GeneralLinear.weightLeviDiagonalCoordinateMap`: restriction of functions from a weight
  Levi to the diagonal torus. By
  `TauCeti.GeneralLinear.weightLeviCoordinateMap_comp_weightLeviDiagonalCoordinateMap` it is
  compatible with restriction from `GL_N`.
* `TauCeti.GeneralLinear.weightLeviDiagonalCoordinateMap_surjective`: the diagonal torus is a closed
  subgroup of every weight Levi.
* `TauCeti.GeneralLinear.map_weightLeviGenericMatrix_weightLeviDiagonalCoordinateMap`: the generic
  matrix of the Levi restricts to the diagonal matrix of the coordinate characters.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12--13.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] {N : ℕ}

private theorem weightLeviDefiningHopfIdeal_le_ker_diagonalTorusCoordinateMap
    (w : Fin N → ℤ) :
    (weightLeviDefiningHopfIdeal R w).toIdeal ≤
      RingHom.ker
        (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toAlgHom.toRingHom := by
  apply weightLeviDefiningHopfIdeal_toIdeal_le_ker R w
  intro i j hij
  have hne : i ≠ j := fun h ↦ hij (congrArg w h)
  simpa only [hne, ↓reduceIte, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    BialgHom.coe_toAlgHom] using
    diagonalTorusCoordinateMap_X (R := R) (N := N) i j

/-- Restriction from a weight Levi to the diagonal torus. The construction exists for every
weight because diagonal matrices preserve every weight space. -/
noncomputable def weightLeviDiagonalCoordinateMap (w : Fin N → ℤ) :
    weightLeviCoordinateHopfAlgebra R w ⟶
      CommHopfAlgCat.of R
        (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) :=
  CommHopfAlgCat.liftQuotient (weightLeviDefiningHopfIdeal R w)
    (diagonalTorusCoordinateMap (R := R) (N := N))
    (weightLeviDefiningHopfIdeal_le_ker_diagonalTorusCoordinateMap R w)

/-- Restricting functions from `GL_N` to the weight Levi of `w` and then to the diagonal torus is
restricting them from `GL_N` to the diagonal torus. -/
@[simp]
theorem weightLeviCoordinateMap_comp_weightLeviDiagonalCoordinateMap
    (w : Fin N → ℤ) :
    CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
        (weightLeviDefiningHopfIdeal R w) ≫
      weightLeviDiagonalCoordinateMap R w =
        diagonalTorusCoordinateMap (R := R) (N := N) := by
  exact CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

variable {R} (w : Fin N → ℤ)

/-- Restriction from `GL_N` to the diagonal torus factors through the weight Levi. -/
theorem weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient :
    (weightLeviDiagonalCoordinateMap R w).hom.comp
        (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
          (weightLeviDefiningHopfIdeal R w)).hom =
      (diagonalTorusCoordinateMap (R := R) (N := N)).hom := by
  rw [← CommHopfAlgCat.hom_comp, weightLeviCoordinateMap_comp_weightLeviDiagonalCoordinateMap]

/-- Restricting a function from `GL_N` to the weight Levi and then to the diagonal torus is
restricting it to the diagonal torus. -/
@[simp]
theorem weightLeviDiagonalCoordinateMap_hom_quotientMk (x : coordinateHopfAlgebra R N) :
    (weightLeviDiagonalCoordinateMap R w).hom
        (Ideal.Quotient.mk (weightLeviDefiningHopfIdeal R w).toIdeal x) =
      (diagonalTorusCoordinateMap (R := R) (N := N)).hom x := by
  rw [← weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient w, BialgHom.comp_apply,
    CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- **The diagonal torus is a closed subgroup of every weight Levi.** -/
theorem weightLeviDiagonalCoordinateMap_surjective :
    Function.Surjective (weightLeviDiagonalCoordinateMap R w).hom := by
  refine Function.Surjective.of_comp (g := (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
    (weightLeviDefiningHopfIdeal R w)).hom) ?_
  rw [← BialgHom.coe_comp, weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient]
  exact diagonalTorusCoordinateMap_surjective R N

/-- The generic matrix of the weight Levi restricts to the diagonal matrix of the coordinate
characters of the torus. -/
@[simp↓]
theorem map_weightLeviGenericMatrix_weightLeviDiagonalCoordinateMap :
    (weightLeviGenericMatrix R w).map (weightLeviDiagonalCoordinateMap R w).hom =
      Matrix.diagonal fun i ↦ MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1 := by
  rw [← map_genericMatrix_diagonalTorusCoordinateMap,
    ← weightLeviDiagonalCoordinateMap_hom_comp_mkQuotient w, weightLeviGenericMatrix_def,
    Matrix.map_map, BialgHom.coe_comp]

/-- The matrix of a point of the diagonal torus, viewed in the weight Levi, is the diagonal matrix
of its coordinates. -/
theorem coe_weightLeviPointsMulEquiv_mapDomain_weightLeviDiagonalCoordinateMap
    {A : Type*} [CommRing A] [Algebra R A]
    (s : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →ₐ[R] A)) :
    ((weightLeviPointsMulEquiv w ((weightLeviDiagonalCoordinateMap R w).hom.mapDomain s) :
        GL (Fin N) A) : Matrix (Fin N) (Fin N) A) =
      Matrix.diagonal fun i ↦ (SplitTorus.pointsMulEquiv s (ULift.up i) : A) := by
  rw [← map_weightLeviGenericMatrix, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.coe_comp,
    ← Matrix.map_map, BialgHom.coe_toAlgHom,
    map_weightLeviGenericMatrix_weightLeviDiagonalCoordinateMap, Matrix.diagonal_map (map_zero _)]
  simp only [SplitTorus.pointsMulEquiv_apply_coe]

end TauCeti.GeneralLinear
