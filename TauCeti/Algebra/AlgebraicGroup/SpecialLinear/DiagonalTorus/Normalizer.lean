/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.GeometricPoints
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Maximal
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Monomial
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.TitsSystem
-- Fermat's little theorem for the units of `ZMod 3`, used only in the closing check.
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Ring.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift

/-!
# The rational normalizer of the diagonal torus of `SLₙ` is the determinant-one monomial subgroup

Let `T ⊆ SL_{r+1}` be the diagonal torus over a field `k`. The rational points of `SL_{r+1}` that
normalize the subgroup scheme `T` are the determinant-one monomial matrices, over every field: a
matrix normalizes `T` exactly when it normalizes the determinant-one diagonal matrices over an
algebraic closure of `k`, and there the normalizer of the diagonal matrices is the group of
determinant-one monomial matrices.

Consequently the subgroup `N` of the Tits system `TauCeti.slTitsSystem` is the group of rational
points of the scheme normalizer of `T`, whenever that Tits system is defined. It is the normalizer
of the group `T(k)` of rational diagonal matrices exactly when `T(k)` separates the coordinates.
For `SL₂` this fails over `𝔽₂` and `𝔽₃`: there `T(k)` is the centre
(`Matrix.SpecialLinearGroup.diagonalTorus_two_eq_center_iff`), so its normalizer is all of
`SL₂(k)` (`Matrix.SpecialLinearGroup.normalizer_diagonalTorus_two_eq_top`), while the rational
points of the scheme normalizer are the determinant-one monomial matrices, a proper subgroup. The
file ends with these statements over `ZMod 3`.

## Main declarations

* `TauCeti.SpecialLinear.conjugate_diagonalTorusDefiningIdeal_eq_self_iff`: a rational point of
  `SL_{r+1}` normalizes the diagonal torus exactly when its matrix is monomial.
* `TauCeti.SpecialLinear.map_normalizerPoints_diagonalTorusCoordinateMap` and
  `TauCeti.SpecialLinear.map_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal`: the
  rational normalizer of the diagonal torus, and the group of rational points of its scheme
  normalizer, are the group of determinant-one monomial matrices.
* `TauCeti.SpecialLinear.slTitsSystem_subgroupN_eq_map_normalizerPoints`: the subgroup `N` of the
  standard Tits system is the rational normalizer of the diagonal torus.
* `TauCeti.SpecialLinear.map_normalizerPoints_diagonalTorusCoordinateMap_eq_normalizer_iff`: the
  rational normalizer is the normalizer of the rational diagonal matrices exactly when these
  separate coordinates.
* `TauCeti.SpecialLinear.map_normalizerPoints_diagonalTorusCoordinateMap_one_ne_normalizer`: for
  `SL₂` over a field in which every unit has square one, the rational normalizer is not the
  normalizer of the rational diagonal matrices.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.j, Example 17.42 and §21.1.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §8.10 and Example 14.20.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.SpecialLinear

universe u

variable (k : Type u) [Field k] (r : ℕ)

/-- **A rational point of `SL_{r+1}` normalizes the diagonal torus exactly when it is monomial.**
Over every field `k`, conjugation by a rational point `g` fixes the Hopf ideal of the diagonal
torus exactly when the matrix of `g` has a single nonzero entry in every row and column. -/
theorem conjugate_diagonalTorusDefiningIdeal_eq_self_iff
    (g : WithConv (coordinateHopfAlgebra k (r + 1) →ₐ[k] k)) :
    (diagonalTorusDefiningIdeal r k).conjugate g = diagonalTorusDefiningIdeal r k ↔
      Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := k) (A := k) (r + 1) g) ∈
        monomialGL k (r + 1) := by
  have : IsReduced (CommHopfAlgCat.quotient (coordinateHopfAlgebra k (r + 1))
      (diagonalTorusDefiningIdeal r k)) := by
    rw [diagonalTorusDefiningIdeal_eq_ker]
    exact HopfIdeal.isReduced_quotient_kerOfSurjective _ _
  -- Over an algebraic closure the determinant-one diagonal matrices separate coordinates.
  have hsep : Matrix.SpecialLinearGroup.DiagonalTorusSeparatesCoordinates (AlgebraicClosure k)
      (r + 1) := by
    obtain ⟨a, ha, hasq⟩ := exists_ne_zero_sq_ne_one_of_four_le_enatCard
      (R := AlgebraicClosure k) (by simp)
    exact Matrix.SpecialLinearGroup.diagonalTorusSeparatesCoordinates_of_exists_sq_ne_one
      ⟨Units.mk0 a ha, fun h ↦ hasq (by simpa using congrArg Units.val h)⟩
  -- Test the normalization on the diagonal matrices over an algebraic closure, where their
  -- normalizer is the group of determinant-one monomial matrices.
  rw [HopfIdeal.conjugate_eq_self_iff_mapValue_mem_normalizer _ (AlgebraicClosure k) g,
    ← map_mem_monomialGL_iff (Algebra.ofId k (AlgebraicClosure k)).toRingHom.injective,
    ← Matrix.SpecialLinearGroup.toGL_map, ← pointsMulEquiv_mapValue,
    ← Subgroup.mem_comap (f := Matrix.SpecialLinearGroup.toGL),
    ← Matrix.SpecialLinearGroup.normalizer_diagonalTorus_eq_comap_monomialGL hsep,
    ← map_quotientPointsSubgroup_diagonalTorusDefiningIdeal r k (AlgebraicClosure k),
    ← Subgroup.map_equiv_normalizer_eq, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]

/-- **The rational normalizer of the diagonal torus of `SL_{r+1}` is the group of determinant-one
monomial matrices**, over every field. -/
theorem map_normalizerPoints_diagonalTorusCoordinateMap :
    (BialgHom.normalizerPoints (diagonalTorusCoordinateMap r k).hom
        (diagonalTorusCoordinateMap_surjective r k)).map
        (pointsMulEquiv (R := k) (A := k) (r + 1)).toMonoidHom =
      (monomialGL k (r + 1)).comap Matrix.SpecialLinearGroup.toGL := by
  ext g
  rw [Subgroup.mem_map_equiv, BialgHom.mem_normalizerPoints, ← diagonalTorusDefiningIdeal_eq_ker,
    conjugate_diagonalTorusDefiningIdeal_eq_self_iff, MulEquiv.apply_symm_apply,
    Subgroup.mem_comap]

/-- **The rational points of the scheme normalizer of the diagonal torus of `SL_{r+1}` form the
group of determinant-one monomial matrices**, over every field. -/
theorem map_quotientPointsSubgroup_normalizer_diagonalTorusDefiningIdeal :
    (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k (r + 1))
        (diagonalTorusDefiningIdeal r k).normalizer (CommAlgCat.of k k)).map
        (pointsMulEquiv (R := k) (A := k) (r + 1)).toMonoidHom =
      (monomialGL k (r + 1)).comap Matrix.SpecialLinearGroup.toGL := by
  ext g
  rw [Subgroup.mem_map_equiv, HopfIdeal.mem_quotientPointsSubgroup_normalizer_iff_conjugate_eq,
    conjugate_diagonalTorusDefiningIdeal_eq_self_iff, MulEquiv.apply_symm_apply,
    Subgroup.mem_comap]

/-- **The subgroup `N` of the standard Tits system of `SL_{r+1}` is the rational normalizer of the
diagonal torus**: over a field with a unit other than `1`, it is the group of rational points
normalizing the subgroup scheme of diagonal matrices. -/
theorem slTitsSystem_subgroupN_eq_map_normalizerPoints [Nontrivial kˣ] :
    (slTitsSystem k r).subgroupN =
      (BialgHom.normalizerPoints (diagonalTorusCoordinateMap r k).hom
        (diagonalTorusCoordinateMap_surjective r k)).map
        (pointsMulEquiv (R := k) (A := k) (r + 1)).toMonoidHom := by
  rw [slTitsSystem_subgroupN, normalizer_diagonalTorus_eq_monomialGL,
    map_normalizerPoints_diagonalTorusCoordinateMap]

/-- **The rational normalizer of the diagonal torus of `SL_{r+1}` is the normalizer of the group
of rational diagonal matrices exactly when these separate coordinates.** -/
theorem map_normalizerPoints_diagonalTorusCoordinateMap_eq_normalizer_iff :
    (BialgHom.normalizerPoints (diagonalTorusCoordinateMap r k).hom
        (diagonalTorusCoordinateMap_surjective r k)).map
        (pointsMulEquiv (R := k) (A := k) (r + 1)).toMonoidHom =
        Subgroup.normalizer (Matrix.SpecialLinearGroup.diagonalTorus k (r + 1) :
          Set (Matrix.SpecialLinearGroup (Fin (r + 1)) k)) ↔
      Matrix.SpecialLinearGroup.DiagonalTorusSeparatesCoordinates k (r + 1) := by
  rw [map_normalizerPoints_diagonalTorusCoordinateMap, eq_comm,
    Matrix.SpecialLinearGroup.normalizer_diagonalTorus_eq_comap_monomialGL_iff]

/-- For `SL₂` over a field in which every unit has square one, such as the fields with two and
three elements, the rational normalizer of the diagonal torus is not the normalizer of the group
of rational diagonal matrices: that group is central, so every matrix normalizes it, while a
transvection does not normalize the torus. -/
theorem map_normalizerPoints_diagonalTorusCoordinateMap_one_ne_normalizer
    (h : ∀ a : kˣ, a ^ 2 = 1) :
    (BialgHom.normalizerPoints (diagonalTorusCoordinateMap 1 k).hom
        (diagonalTorusCoordinateMap_surjective 1 k)).map
        (pointsMulEquiv (R := k) (A := k) 2).toMonoidHom ≠
      Subgroup.normalizer (Matrix.SpecialLinearGroup.diagonalTorus k 2 :
        Set (Matrix.SpecialLinearGroup (Fin 2) k)) := fun heq ↦ by
  obtain ⟨a, ha⟩ := Matrix.SpecialLinearGroup.diagonalTorusSeparatesCoordinates_two_iff.mp
    ((map_normalizerPoints_diagonalTorusCoordinateMap_eq_normalizer_iff k 1).mp heq)
  exact ha (h a)

/-- Over the field `𝔽₃` with three elements, the group `T(𝔽₃)` of rational diagonal matrices of
`SL₂` is the centre and its normalizer is all of `SL₂(𝔽₃)`, while the rational normalizer of the
diagonal torus is the group of determinant-one monomial matrices, a proper subgroup. -/
example :
    Matrix.SpecialLinearGroup.diagonalTorus (ZMod 3) 2 =
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∧
      Subgroup.normalizer (Matrix.SpecialLinearGroup.diagonalTorus (ZMod 3) 2 :
        Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) = ⊤ ∧
      (BialgHom.normalizerPoints (diagonalTorusCoordinateMap 1 (ZMod 3)).hom
          (diagonalTorusCoordinateMap_surjective 1 (ZMod 3))).map
          (pointsMulEquiv (R := ZMod 3) (A := ZMod 3) 2).toMonoidHom =
        (monomialGL (ZMod 3) 2).comap Matrix.SpecialLinearGroup.toGL ∧
      (monomialGL (ZMod 3) 2).comap Matrix.SpecialLinearGroup.toGL ≠ ⊤ := by
  have h : ∀ a : (ZMod 3)ˣ, a ^ 2 = 1 := ZMod.units_pow_card_sub_one_eq_one 3
  refine ⟨Matrix.SpecialLinearGroup.diagonalTorus_two_eq_center_iff.mpr h,
    Matrix.SpecialLinearGroup.normalizer_diagonalTorus_two_eq_top h,
    map_normalizerPoints_diagonalTorusCoordinateMap (ZMod 3) 1, fun htop ↦ ?_⟩
  exact map_normalizerPoints_diagonalTorusCoordinateMap_one_ne_normalizer (ZMod 3) h
    ((map_normalizerPoints_diagonalTorusCoordinateMap (ZMod 3) 1).trans
      (htop.trans (Matrix.SpecialLinearGroup.normalizer_diagonalTorus_two_eq_top h).symm))

end TauCeti.SpecialLinear
