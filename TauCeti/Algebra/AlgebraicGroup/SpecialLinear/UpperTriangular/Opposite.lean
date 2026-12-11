/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Character
import TauCeti.LinearAlgebra.Matrix.WeylElementFinTwo

/-!
# The lower-triangular subgroup of `SL₂`, as a conjugate of the upper-triangular subgroup

Let `B ⊆ SL₂` be the subgroup scheme of upper-triangular matrices over a commutative ring `R`, and
let `w = [[0, -1], [1, 0]]` be the Weyl point of `SL₂`. Conjugation by `w` is

```text
w [[a, b], [c, d]] w⁻¹ = [[d, -c], [-b, a]],
```

so `B⁻ = w B w⁻¹` is the subgroup scheme of lower-triangular matrices, the Borel subgroup opposite
to `B` with respect to the diagonal torus. This file describes `B⁻` through the morphism
`b ↦ w b w⁻¹` from `B` to `SL₂`, whose coordinate morphism is the quotient map of `B` composed with
the coordinate automorphism of conjugation by `w`. Its kernel is the conjugate
`TauCeti.HopfIdeal.conjugate` of the Hopf ideal of `B`, and the points of that ideal are exactly
the lower-triangular matrices.

The parametrization exchanges the two diagonal entries: the first diagonal character `χ` of `B`,
`χ [[t, u], [0, t⁻¹]] = t`, takes at `b` the value of the *second* diagonal entry of
`w b w⁻¹ = [[t⁻¹, 0], [-u, t]]`, the inverse of its first diagonal entry.

## Main declarations

* `TauCeti.SpecialLinear.weylPoint`: the rational point `[[0, -1], [1, 0]]` of `SL₂`.
* `TauCeti.SpecialLinear.UpperTriangular.oppositeCoordinateMap`: the coordinate morphism of
  `b ↦ w b w⁻¹`, from `O(SL₂)` to the coordinate Hopf algebra of `B`.
* `TauCeti.SpecialLinear.UpperTriangular.oppositeCoordinateMap_eq_zero_iff`: its kernel is the
  conjugate by `w` of the Hopf ideal of `B`.
* `TauCeti.SpecialLinear.UpperTriangular.mem_quotientPointsSubgroup_conjugate_weylPoint_iff`: a
  point of `SL₂` lies in `w B w⁻¹` exactly when its matrix is lower triangular.
* `TauCeti.SpecialLinear.UpperTriangular.coe_pointsMulEquiv_comp_oppositeCoordinateMap`: the
  matrix of `w b w⁻¹`.
* `TauCeti.SpecialLinear.UpperTriangular.coe_pointsMulEquiv_comp_oppositeCoordinateMap_one_one`:
  the second diagonal entry of `w b w⁻¹` is the first diagonal character of `B`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 21.2 and Section 21.e.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.1.8.
-/

public section

open WithConv
open scoped MatrixGroups

namespace TauCeti.SpecialLinear

universe u w

variable (R : Type u) [CommRing R]

/-- The Weyl point of `SL₂`: the rational point with matrix `[[0, -1], [1, 0]]`, the image of
`ModularGroup.S`. It normalizes the diagonal torus and represents the nontrivial element of the
Weyl group. -/
noncomputable def weylPoint : WithConv (coordinateHopfAlgebra R 2 →ₐ[R] R) :=
  (pointsMulEquiv (R := R) (A := R) 2).symm ((ModularGroup.S : SL(2, ℤ)) : SL(2, R))

/-- The matrix of the Weyl point is the image of `ModularGroup.S`. -/
@[simp]
theorem pointsMulEquiv_weylPoint :
    pointsMulEquiv (R := R) (A := R) 2 (weylPoint R) = ((ModularGroup.S : SL(2, ℤ)) : SL(2, R)) :=
  MulEquiv.apply_symm_apply _ _

variable {A : Type w} [CommRing A] [Algebra R A]

/-- The matrix of the Weyl point, extended to a commutative algebra, is `[[0, -1], [1, 0]]`. -/
theorem coe_pointsMulEquiv_mapValue_weylPoint :
    (pointsMulEquiv (R := R) (A := A) 2
        (AlgHom.mapValue (H := coordinateHopfAlgebra R 2) (Algebra.ofId R A) (weylPoint R)) :
      Matrix (Fin 2) (Fin 2) A) = !![0, -1; 1, 0] := by
  rw [pointsMulEquiv_mapValue, pointsMulEquiv_weylPoint]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S]

namespace UpperTriangular

/-- The coordinate morphism of the lower-triangular subgroup `B⁻ = w B w⁻¹` of `SL₂`, parametrized
by the upper-triangular subgroup `B` through `b ↦ w b w⁻¹`, where `w` is the Weyl point: the
quotient map of `B` composed with the coordinate automorphism of conjugation by `w`. -/
noncomputable abbrev oppositeCoordinateMap :
    SpecialLinear.coordinateHopfAlgebra R 2 →ₐc[R] coordinateHopfAlgebra R 2 :=
  (coordinateMap R 2).hom.comp (HopfAlgebra.pointConjugationBialgEquiv (weylPoint R)).toBialgHom

/-- The morphism `b ↦ w b w⁻¹` is a closed immersion: its coordinate morphism is surjective. -/
theorem oppositeCoordinateMap_surjective : Function.Surjective (oppositeCoordinateMap R) := by
  rw [BialgHom.coe_comp]
  exact (CommHopfAlgCat.mkQuotient_surjective _ _).comp
    (HopfAlgebra.pointConjugationBialgEquiv_surjective (weylPoint R))

variable {R} in
/-- **The kernel of the opposite coordinate morphism.** A function vanishes on `w B w⁻¹` exactly
when it lies in the conjugate by `w` of the Hopf ideal of the upper-triangular subgroup. -/
theorem oppositeCoordinateMap_eq_zero_iff {f : SpecialLinear.coordinateHopfAlgebra R 2} :
    oppositeCoordinateMap R f = 0 ↔ f ∈ (definingHopfIdeal R 2).conjugate (weylPoint R) := by
  rw [HopfIdeal.mem_conjugate, BialgHom.comp_apply, CommHopfAlgCat.mkQuotient_eq_zero_iff,
    ← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom, BialgHom.coe_toAlgHom]

/-- **The conjugate of the upper-triangular subgroup by the Weyl point is the lower-triangular
subgroup.** A point of `SL₂` belongs to `w B w⁻¹` exactly when the upper-right entry of its matrix
vanishes. -/
theorem mem_quotientPointsSubgroup_conjugate_weylPoint_iff
    (g : HopfAlgebra.points (R := R) (H := SpecialLinear.coordinateHopfAlgebra R 2)
      (CommAlgCat.of R A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (SpecialLinear.coordinateHopfAlgebra R 2)
        ((definingHopfIdeal R 2).conjugate (weylPoint R)) (CommAlgCat.of R A) ↔
      (SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 g : Matrix (Fin 2) (Fin 2) A) 0 1 = 0 := by
  rw [← CommHopfAlgCat.extendPoint_inv_mul_mul_mem_quotientPointsSubgroup_iff_mem_conjugate,
    mem_definingPointsSubgroup_iff, UpperTriangularGroup.mem_iff,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, HopfAlgebra.extendPoint_apply,
    ← AlgHom.mapValue_apply, map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    coe_pointsMulEquiv_mapValue_weylPoint, Matrix.adjugate_fin_two_of, neg_neg,
    weylElement_inv_mul_mul_fin_two]
  constructor
  · intro h
    simpa using h (i := 1) (j := 0) (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- **The matrix of `w b w⁻¹`.** For a point `b` of the upper-triangular subgroup with matrix
`[[t, u], [0, s]]`, the point `w b w⁻¹` of `SL₂` has the lower-triangular matrix
`[[s, 0], [-u, t]]`. -/
theorem coe_pointsMulEquiv_comp_oppositeCoordinateMap
    (b : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 2) (CommAlgCat.of R A)) :
    (SpecialLinear.pointsMulEquiv (R := R) (A := A) 2
        (toConv (b.ofConv.comp (oppositeCoordinateMap R : _ →ₐ[R] _))) :
      Matrix (Fin 2) (Fin 2) A) =
      !![((pointsMulEquiv R 2 (A := A) b : Matrix.SpecialLinearGroup (Fin 2) A) :
            Matrix (Fin 2) (Fin 2) A) 1 1, 0;
        -((pointsMulEquiv R 2 (A := A) b : Matrix.SpecialLinearGroup (Fin 2) A) :
            Matrix (Fin 2) (Fin 2) A) 0 1,
        ((pointsMulEquiv R 2 (A := A) b : Matrix.SpecialLinearGroup (Fin 2) A) :
            Matrix (Fin 2) (Fin 2) A) 0 0] := by
  -- The point is the conjugate by `w` of the image of `b` in `SL₂`.
  have hq : (oppositeCoordinateMap R : _ →ₐ[R] _) =
      ((coordinateMap R 2).hom :
          SpecialLinear.coordinateHopfAlgebra R 2 →ₐ[R] coordinateHopfAlgebra R 2).comp
        (HopfAlgebra.pointConjugationAlgHom (weylPoint R)) := by
    rw [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
    rfl
  have hconj : toConv (b.ofConv.comp (oppositeCoordinateMap R : _ →ₐ[R] _)) =
      AlgHom.mapValue (H := SpecialLinear.coordinateHopfAlgebra R 2) (Algebra.ofId R A)
          (weylPoint R) *
        CommHopfAlgCat.quotientPointsHom (SpecialLinear.coordinateHopfAlgebra R 2)
          (definingHopfIdeal R 2) (CommAlgCat.of R A) b *
        (AlgHom.mapValue (H := SpecialLinear.coordinateHopfAlgebra R 2) (Algebra.ofId R A)
          (weylPoint R))⁻¹ := by
    rw [← HopfAlgebra.comp_pointConjugationAlgHom, CommHopfAlgCat.quotientPointsHom_apply,
      ofConv_toConv, AlgHom.comp_assoc, hq]
  have hlow : ((pointsMulEquiv R 2 (A := A) b : Matrix.SpecialLinearGroup (Fin 2) A) :
      Matrix (Fin 2) (Fin 2) A) 1 0 = 0 := by
    have h := (pointsMulEquiv R 2 (A := A) b).property
    rw [Subgroup.mem_comap, UpperTriangularGroup.mem_iff] at h
    simpa using h (i := 1) (j := 0) (by decide)
  rw [hconj, map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    coe_pointsMulEquiv_mapValue_weylPoint, pointsMulEquiv_coe, Matrix.adjugate_fin_two_of,
    neg_neg, weylElement_mul_mul_inv_fin_two, hlow, neg_zero]

/-- **The diagonal character through the opposite parametrization.** The second diagonal entry of
the lower-triangular matrix `w b w⁻¹`, that is, the inverse of its first diagonal entry, is the
value at `b` of the first diagonal character of the upper-triangular subgroup. -/
theorem coe_pointsMulEquiv_comp_oppositeCoordinateMap_one_one
    (b : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 2) (CommAlgCat.of R A)) :
    (SpecialLinear.pointsMulEquiv (R := R) (A := A) 2
        (toConv (b.ofConv.comp (oppositeCoordinateMap R : _ →ₐ[R] _))) :
      Matrix (Fin 2) (Fin 2) A) 1 1 = ((diagonalGroupLike R 2 0).characterValue A b : A) := by
  rw [coe_pointsMulEquiv_comp_oppositeCoordinateMap, val_characterValue_diagonalGroupLike]
  simp

end UpperTriangular

end TauCeti.SpecialLinear
