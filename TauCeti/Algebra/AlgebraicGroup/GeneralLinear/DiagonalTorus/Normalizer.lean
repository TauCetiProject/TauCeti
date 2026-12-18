/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.GeometricPoints
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Maximal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Monomial
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# The rational normalizer of the diagonal torus of `GLₙ` is the monomial subgroup

Let `T ⊆ GLₙ` be the diagonal torus over a field `k`. The rational points of `GLₙ` that normalize
the subgroup scheme `T` are the monomial matrices, over every field: a matrix normalizes `T`
exactly when it normalizes the diagonal matrices over an algebraic closure of `k`, and there the
normalizer of the diagonal matrices is the monomial subgroup.

Consequently the subgroup `N` of the Tits system `TauCeti.glTitsSystem`, the monomial subgroup, is
the group of rational points of the scheme normalizer of `T`, over every field. When `k` has a
unit other than `1`, the monomial subgroup is also the normalizer of the group `T(k)` of rational
diagonal matrices. Over the field with two elements the two differ: `T(k)` is trivial, so its
normalizer is all of `GLₙ(k)`, while the rational points of the scheme normalizer are the
permutation matrices.

## Main declarations

* `TauCeti.GeneralLinear.conjugate_diagonalTorusDefiningIdeal_eq_self_iff`: a rational point of
  `GLₙ` normalizes the diagonal torus exactly when its matrix is monomial.
* `TauCeti.GeneralLinear.map_normalizerPoints_diagonalTorusCoordinateMap` and
  `TauCeti.GeneralLinear.map_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal`: the
  rational normalizer of the diagonal torus, and the group of rational points of its scheme
  normalizer, are the monomial subgroup.
* `TauCeti.GeneralLinear.glTitsSystem_subgroupN_eq_map_normalizerPoints`: the subgroup `N` of the
  standard Tits system is the rational normalizer of the diagonal torus, over every field.
* `TauCeti.GeneralLinear.map_normalizerPoints_diagonalTorusCoordinateMap_eq_normalizer`: when `k`
  has a unit other than `1`, the rational normalizer is the normalizer of the rational diagonal
  matrices.
* `TauCeti.GeneralLinear.map_normalizerPoints_diagonalTorusCoordinateMap_ne_normalizer`: when `1`
  is the only unit of `k` and `n ≥ 2`, the rational normalizer is not the normalizer of the
  rational diagonal matrices.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.j, Example 17.42 and §21.1.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §8.10 and Example 14.20.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k] (n : ℕ)

/-- **A rational point of `GLₙ` normalizes the diagonal torus exactly when it is monomial.** Over
every field `k`, conjugation by a rational point `g` fixes the Hopf ideal of the diagonal torus
exactly when the matrix of `g` has a single nonzero entry in every row and column. -/
theorem conjugate_diagonalTorusDefiningIdeal_eq_self_iff
    (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) :
    (diagonalTorusDefiningIdeal k n).conjugate g = diagonalTorusDefiningIdeal k n ↔
      pointsMulEquiv n g ∈ monomialGL k n := by
  have : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
      (diagonalTorusDefiningIdeal k n)) := by
    rw [diagonalTorusDefiningIdeal_eq_ker]
    exact HopfIdeal.isReduced_quotient_kerOfSurjective _ _
  -- Test the normalization on the diagonal matrices over an algebraic closure, where the
  -- normalizer of the diagonal matrices is the monomial subgroup.
  rw [HopfIdeal.conjugate_eq_self_iff_mapValue_mem_normalizer _ (AlgebraicClosure k) g,
    ← map_mem_monomialGL_iff
      (Algebra.ofId k (AlgebraicClosure k) : k →+* AlgebraicClosure k).injective,
    ← pointsMulEquiv_mapValue, ← normalizer_diagonalTorus_eq_monomialGL,
    ← map_quotientPointsSubgroup_diagonalTorusDefiningIdeal k n (AlgebraicClosure k),
    ← Subgroup.map_equiv_normalizer_eq, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]

/-- **The rational normalizer of the diagonal torus of `GLₙ` is the monomial subgroup**, over
every field. -/
theorem map_normalizerPoints_diagonalTorusCoordinateMap :
    (BialgHom.normalizerPoints (diagonalTorusCoordinateMap (R := k) (N := n)).hom
        (diagonalTorusCoordinateMap_surjective k n)).map
        (pointsMulEquiv (R := k) (A := k) n).toMonoidHom = monomialGL k n := by
  ext g
  rw [Subgroup.mem_map_equiv, BialgHom.mem_normalizerPoints, ← diagonalTorusDefiningIdeal_eq_ker,
    conjugate_diagonalTorusDefiningIdeal_eq_self_iff, MulEquiv.apply_symm_apply]

/-- **The rational points of the scheme normalizer of the diagonal torus of `GLₙ` form the
monomial subgroup**, over every field. -/
theorem map_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal :
    (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k n)
        (diagonalTorusDefiningIdeal k n).normalizer (CommAlgCat.of k k)).map
        (pointsMulEquiv (R := k) (A := k) n).toMonoidHom = monomialGL k n := by
  ext g
  rw [Subgroup.mem_map_equiv, HopfIdeal.mem_quotientPointsSubgroup_normalizer_iff_conjugate_eq,
    conjugate_diagonalTorusDefiningIdeal_eq_self_iff, MulEquiv.apply_symm_apply]

/-- Over a field with a unit other than `1`, the rational normalizer of the diagonal torus of
`GLₙ` is the normalizer of the group of rational diagonal matrices. -/
theorem map_normalizerPoints_diagonalTorusCoordinateMap_eq_normalizer [Nontrivial kˣ] :
    (BialgHom.normalizerPoints (diagonalTorusCoordinateMap (R := k) (N := n)).hom
        (diagonalTorusCoordinateMap_surjective k n)).map
        (pointsMulEquiv (R := k) (A := k) n).toMonoidHom =
      Subgroup.normalizer
        (TauCeti.diagonalTorus k n : Set (Matrix.GeneralLinearGroup (Fin n) k)) := by
  rw [map_normalizerPoints_diagonalTorusCoordinateMap, normalizer_diagonalTorus_eq_monomialGL]

/-- **The subgroup `N` of the standard Tits system of `GLₙ₊₁` is the rational normalizer of the
diagonal torus**: over every field, it is the group of rational points normalizing the subgroup
scheme of diagonal matrices. -/
theorem glTitsSystem_subgroupN_eq_map_normalizerPoints :
    (glTitsSystem k n).subgroupN =
      (BialgHom.normalizerPoints (diagonalTorusCoordinateMap (R := k) (N := n + 1)).hom
        (diagonalTorusCoordinateMap_surjective k (n + 1))).map
        (pointsMulEquiv (R := k) (A := k) (n + 1)).toMonoidHom := by
  rw [glTitsSystem_subgroupN, map_normalizerPoints_diagonalTorusCoordinateMap]

/-- Over a field whose only unit is `1`, such as the field with two elements, the rational
normalizer of the diagonal torus of `GLₙ` for `n ≥ 2` is not the normalizer of the group of
rational diagonal matrices: that group is trivial, so every matrix normalizes it, while a
transvection does not normalize the torus. -/
theorem map_normalizerPoints_diagonalTorusCoordinateMap_ne_normalizer [Subsingleton kˣ]
    (hn : 2 ≤ n) :
    (BialgHom.normalizerPoints (diagonalTorusCoordinateMap (R := k) (N := n)).hom
        (diagonalTorusCoordinateMap_surjective k n)).map
        (pointsMulEquiv (R := k) (A := k) n).toMonoidHom ≠
      Subgroup.normalizer
        (TauCeti.diagonalTorus k n : Set (Matrix.GeneralLinearGroup (Fin n) k)) := by
  rw [map_normalizerPoints_diagonalTorusCoordinateMap, diagonalTorus_eq_bot,
    Subgroup.normalizer_eq_top_iff.mpr inferInstance]
  exact monomialGL_ne_top hn

end TauCeti.GeneralLinear
