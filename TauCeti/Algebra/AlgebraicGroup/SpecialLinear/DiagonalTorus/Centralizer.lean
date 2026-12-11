/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Maximal

/-!
# The centralizer of the diagonal torus in the special linear group

Over every commutative ring `R`, the scheme-theoretic centralizer of the diagonal torus `T` of
`SL_{r+1}` is `T` itself. In Hopf coordinates, the centralizer ideal
`BialgHom.centralizerHopfIdeal` of the diagonal-torus coordinate morphism is the diagonal-torus
defining ideal.

The standard weights `ε₀, …, ε_r` of the torus on the coordinate lines are pairwise distinct, so
a point centralizing the torus scheme-theoretically preserves every coordinate line: its matrix
is diagonal. The statement is about the closed subgroup scheme, not only about its points over a
field. It holds over every base ring, including `𝔽₂` and `𝔽₃`, where the group of rational
diagonal matrices of `SL₂` is central and its centralizer in the group of rational points is
everything.

The generic quotient of the normalizer of a diagonalizable subgroup by its centralizer, in
`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup`, is therefore the
quotient of the normalizer of the diagonal torus of `SL_{r+1}` by the torus itself.

## Main declarations

* `TauCeti.SpecialLinear.mem_centralizerPointsSubgroup_diagonalTorusCoordinateMap_iff`: a point
  centralizes the diagonal torus exactly when its matrix is diagonal.
* `TauCeti.SpecialLinear.centralizerHopfIdeal_diagonalTorusCoordinateMap`: **the centralizer of
  the diagonal torus of `SL_{r+1}` is the diagonal torus.**
* `TauCeti.SpecialLinear.centralizerPointsSubgroup_diagonalTorusCoordinateMap`: the same
  statement for the subgroups of points over every value algebra.
* `TauCeti.SpecialLinear.normal_quotientPointsSubgroup_diagonalTorusDefiningIdeal_subgroupOf`:
  the rational points of the torus are normal in the rational points of its normalizer.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §16.1.
* SGA 3, Exposé XI, on centralizers of diagonalizable subgroups.
* The file follows the general-linear case in
  `TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Centralizer`.
-/

public section

open WithConv

namespace TauCeti.SpecialLinear

universe u w

variable (r : ℕ) (R : Type u) [CommRing R]

/-- **A point of `SL_{r+1}` centralizes the diagonal torus scheme-theoretically exactly when its
matrix is diagonal**, over every base ring and every value algebra. -/
theorem mem_centralizerPointsSubgroup_diagonalTorusCoordinateMap_iff (A : Type w) [CommRing A]
    [Algebra R A]
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (r + 1)) (CommAlgCat.of R A)) :
    g ∈ BialgHom.centralizerPointsSubgroup (diagonalTorusCoordinateMap r R).hom
        (CommAlgCat.of R A) ↔
      (Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := A) (r + 1) g) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) A).IsDiag := by
  rw [BialgHom.mem_centralizerPointsSubgroup_iff_isDiag_of_comp (coordinateMap R (r + 1)).hom
    (CommHopfAlgCat.mkQuotient_surjective _ _) (diagonalTorusCoordinateMap r R).hom
    (diagonalTorusWeight r) (diagonalTorusWeight_injective r)
    (hom_diagonalTorusCoordinateMap_comp_hom_coordinateMap r R), BialgHom.mapDomain_apply,
    ← toGL_pointsMulEquiv]

/-- **The centralizer of the diagonal torus of `SL_{r+1}` is the diagonal torus**, as closed
subgroup schemes over an arbitrary commutative ring. In coordinates, the centralizer ideal of the
diagonal-torus coordinate morphism equals the diagonal-torus defining ideal. -/
theorem centralizerHopfIdeal_diagonalTorusCoordinateMap :
    BialgHom.centralizerHopfIdeal (diagonalTorusCoordinateMap r R).hom =
      diagonalTorusDefiningIdeal r R := by
  -- The centralizer contains the torus; conversely, the quotient by the centralizer ideal is a
  -- centralizing point, hence diagonal, so it kills the diagonal-torus ideal.
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [diagonalTorusDefiningIdeal_eq_ker]
    exact BialgHom.centralizerHopfIdeal_le_kerOfSurjective _
      (diagonalTorusCoordinateMap_surjective r R)
  let C := BialgHom.centralizerHopfIdeal (diagonalTorusCoordinateMap r R).hom
  let A := coordinateHopfAlgebra R (r + 1) ⧸ C.toIdeal
  let g : WithConv (coordinateHopfAlgebra R (r + 1) →ₐ[R] A) :=
    toConv (Ideal.Quotient.mkₐ R C.toIdeal)
  have hg : g ∈ BialgHom.centralizerPointsSubgroup (diagonalTorusCoordinateMap r R).hom
      (CommAlgCat.of R A) := by
    rw [BialgHom.centralizerPointsSubgroup, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro y hy
    rw [ofConv_toConv, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hy
  have hmem : g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R (r + 1))
      (diagonalTorusDefiningIdeal r R) (CommAlgCat.of R A) :=
    (mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_iff r R A g).mpr
      ((mem_centralizerPointsSubgroup_diagonalTorusCoordinateMap_iff r R A g).mp hg)
  have hx0 :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ (CommAlgCat.of R A) g).mp hmem x hx
  rw [ofConv_toConv, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx0
  exact HopfIdeal.mem_toIdeal.mp hx0

/-- **The points of the centralizer of the diagonal torus of `SL_{r+1}` are the points of the
torus**, over every value algebra. -/
theorem centralizerPointsSubgroup_diagonalTorusCoordinateMap (A : CommAlgCat.{w} R) :
    BialgHom.centralizerPointsSubgroup (diagonalTorusCoordinateMap r R).hom A =
      CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R (r + 1))
        (diagonalTorusDefiningIdeal r R) A :=
  congrArg (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R (r + 1)) · A)
    (centralizerHopfIdeal_diagonalTorusCoordinateMap r R)

/-- The rational points of the diagonal torus of `SL_{r+1}` form a normal subgroup of the group
of rational points normalizing the torus scheme-theoretically, over every commutative ring. -/
instance normal_quotientPointsSubgroup_diagonalTorusDefiningIdeal_subgroupOf :
    ((CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R (r + 1))
        (diagonalTorusDefiningIdeal r R) (CommAlgCat.of R R)).subgroupOf
      (BialgHom.normalizerPoints (diagonalTorusCoordinateMap r R).hom
        (diagonalTorusCoordinateMap_surjective r R))).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer fun g hg ↦
    HopfIdeal.mem_normalizer_quotientPointsSubgroup_of_conjugate_eq_self _ g <| by
      rw [diagonalTorusDefiningIdeal_eq_ker]
      exact (BialgHom.mem_normalizerPoints _ _ g).mp hg

end TauCeti.SpecialLinear
