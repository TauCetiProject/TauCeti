/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# The Cartan involution of the special linear group

Inverse transpose `θ(g) = (g⁻¹)ᵀ` preserves determinant one, so it restricts from `GLₙ` to an
involution of the special linear group scheme `SLₙ` over every commutative ring. Over `ℝ` it is a
Cartan involution of `SLₙ`: a complex point `g` of `SLₙ` satisfies `g = θ(conj g)` exactly when `g`
is unitary, so the twisted real form of `θ` is the compact group `SU(n)`. Its fixed points are the
special orthogonal matrices, so its real fixed-point group is `SO(n)`.

For `n = 2` the involution is inner. For `J = (0, 1; -1, 0)`, the inverse of Mathlib's
`ModularGroup.S`, every `g ∈ SL₂` satisfies `J g J⁻¹ = (g⁻¹)ᵀ`
(`Matrix.SpecialLinearGroup.coe_S_inv_mul_mul_S`). Hence inner conjugation by the real point `J`
is inverse transpose (`TauCeti.SpecialLinear.innerConjugationIso_S_inv`). It is therefore a Cartan
involution of `SL₂` with twisted real form `SU(2)` and fixed group `SO(2)`.

## Main declarations

* `TauCeti.SpecialLinear.inverseTransposeCoordinateIso`: inverse transpose on `SLₙ`, as a
  coordinate Hopf-algebra automorphism.

## Main results

* `TauCeti.SpecialLinear.toGL_pointsMulEquiv_comp_inverseTransposeCoordinateIso`: on
  algebra-valued points it is inverse transpose of matrices.
* `TauCeti.SpecialLinear.pointsMulEquiv_comp_inverseTransposeCoordinateIso`: the same statement
  inside `SLₙ`, with Mathlib's transpose `Matrix.SpecialLinearGroup.transpose`.
* `TauCeti.SpecialLinear.comp_inverseTransposeCoordinateIso_eq_self_iff`: its fixed points are the
  special orthogonal matrices.
* `TauCeti.SpecialLinear.mem_twistedRealPoints_inverseTransposeCoordinateIso_iff`: its twisted
  real points are the special unitary matrices.
* `TauCeti.SpecialLinear.isCartanInvolution_inverseTransposeCoordinateIso`: inverse transpose is a
  Cartan involution of `SLₙ` over `ℝ`.
* `TauCeti.SpecialLinear.innerConjugationIso_S_inv`: on `SL₂`, inner conjugation by
  `J = (0, 1; -1, 0)` is inverse transpose.
* `TauCeti.SpecialLinear.mem_twistedRealPoints_innerConjugationIso_S_inv_iff` and
  `TauCeti.SpecialLinear.isCartanInvolution_innerConjugationIso_S_inv`: inner conjugation by `J`
  has twisted real form `SU(2)`, so it is a Cartan involution of `SL₂` over `ℝ`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, notes, version of 16 September 2017, §1,
  Example 1.15 and Example 1.17(b), p. 15.
-/

public section

open CategoryTheory WithConv
open scoped MatrixGroups

namespace TauCeti.SpecialLinear

universe u w

section GeneralRing

variable {R : Type u} [CommRing R] {n : ℕ}

/-- **The determinant-one Hopf ideal is stable under inverse transpose**: inverse transpose of a
matrix of determinant one again has determinant one. -/
theorem comapOfSurjective_inverseTransposeCoordinateIso_definingHopfIdeal :
    (definingHopfIdeal R n).comapOfSurjective
        (GeneralLinear.inverseTransposeCoordinateIso R n).hom.hom
        (ConcreteCategory.bijective_of_isIso
          (GeneralLinear.inverseTransposeCoordinateIso R n).hom).2 =
      definingHopfIdeal R n := by
  rw [GeneralLinear.comapOfSurjective_inverseTransposeCoordinateIso_eq_iff]
  intro A _ _ g hg
  rw [hopfIdealPointsSubgroup_definingHopfIdeal, MonoidHom.mem_ker] at hg ⊢
  rw [← Units.val_eq_one, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.GeneralLinearGroup.coe_inverseTranspose, Matrix.det_transpose,
    ← Matrix.GeneralLinearGroup.val_det_apply, map_inv, hg, inv_one, Units.val_one]

variable (R n) in
/-- **Inverse transpose on `SLₙ`.** The coordinate Hopf-algebra automorphism of `SLₙ` induced by
the inverse-transpose automorphism `g ↦ (g⁻¹)ᵀ` of `GLₙ`, which preserves determinant one. -/
noncomputable def inverseTransposeCoordinateIso :
    coordinateHopfAlgebra R n ≅ coordinateHopfAlgebra R n :=
  GeneralLinear.inverseTransposeQuotientIso (definingHopfIdeal R n)
    comapOfSurjective_inverseTransposeCoordinateIso_definingHopfIdeal

/-- Unfolding `TauCeti.SpecialLinear.inverseTransposeCoordinateIso`. -/
theorem inverseTransposeCoordinateIso_def :
    inverseTransposeCoordinateIso R n =
      GeneralLinear.inverseTransposeQuotientIso (definingHopfIdeal R n)
        comapOfSurjective_inverseTransposeCoordinateIso_definingHopfIdeal :=
  (rfl)

/-- Inverse transpose on `SLₙ` is an involution. -/
@[reassoc (attr := simp)]
theorem inverseTransposeCoordinateIso_hom_comp_self :
    (inverseTransposeCoordinateIso R n).hom ≫ (inverseTransposeCoordinateIso R n).hom =
      𝟙 (coordinateHopfAlgebra R n) :=
  inverseTransposeCoordinateIso_def (R := R) (n := n) ▸
    GeneralLinear.inverseTransposeQuotientIso_hom_comp_self _ _

/-- Inverse transpose on `SLₙ` is its own inverse. -/
@[simp]
theorem inverseTransposeCoordinateIso_symm :
    (inverseTransposeCoordinateIso R n).symm = inverseTransposeCoordinateIso R n :=
  inverseTransposeCoordinateIso_def (R := R) (n := n) ▸
    GeneralLinear.inverseTransposeQuotientIso_symm _ _

/-- Inverse transpose on `SLₙ` sends the class of a coordinate function of `GLₙ` to the class of
its inverse transpose. -/
@[simp↓]
theorem inverseTransposeCoordinateIso_hom_mk (x : GeneralLinear.coordinateHopfAlgebra R n) :
    (inverseTransposeCoordinateIso R n).hom.hom
        (Ideal.Quotient.mk (definingHopfIdeal R n).toIdeal x) =
      Ideal.Quotient.mk (definingHopfIdeal R n).toIdeal
        ((GeneralLinear.inverseTransposeCoordinateIso R n).hom.hom x) := by
  rw [inverseTransposeCoordinateIso_def, GeneralLinear.inverseTransposeQuotientIso_hom_mk]

/-- The inverse of inverse transpose on `SLₙ` is inverse transpose. -/
@[simp]
theorem inverseTransposeCoordinateIso_inv :
    (inverseTransposeCoordinateIso R n).inv = (inverseTransposeCoordinateIso R n).hom :=
  congrArg Iso.hom (inverseTransposeCoordinateIso_symm (R := R) (n := n))

/-- The inverse of inverse transpose on `SLₙ` sends the class of a coordinate function of `GLₙ` to
the class of its inverse transpose. -/
@[simp↓]
theorem inverseTransposeCoordinateIso_inv_mk (y : GeneralLinear.coordinateHopfAlgebra R n) :
    (inverseTransposeCoordinateIso R n).inv.hom
        (Ideal.Quotient.mk (definingHopfIdeal R n).toIdeal y) =
      Ideal.Quotient.mk (definingHopfIdeal R n).toIdeal
        ((GeneralLinear.inverseTransposeCoordinateIso R n).hom.hom y) := by
  rw [inverseTransposeCoordinateIso_inv, inverseTransposeCoordinateIso_hom_mk]

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **Inverse transpose on `SLₙ`, on points.** Precomposing an algebra-valued point of `SLₙ` with
the inverse-transpose coordinate automorphism replaces its matrix `g` by `(g⁻¹)ᵀ`. -/
theorem toGL_pointsMulEquiv_comp_inverseTransposeCoordinateIso
    (φ : coordinateHopfAlgebra R n →ₐ[R] A) :
    Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := A) n
        (toConv (φ.comp ((inverseTransposeCoordinateIso R n).hom.hom :
          coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n)))) =
      Matrix.GeneralLinearGroup.inverseTranspose
        (Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := A) n (toConv φ))) := by
  have hcomp : (φ.comp ((inverseTransposeCoordinateIso R n).hom.hom :
        coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n)).comp
          ((coordinateMap R n).hom : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
            coordinateHopfAlgebra R n) =
      (φ.comp ((coordinateMap R n).hom : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
        coordinateHopfAlgebra R n)).comp
          ((GeneralLinear.inverseTransposeCoordinateIso R n).hom.hom :
            GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
              GeneralLinear.coordinateHopfAlgebra R n) :=
    AlgHom.ext fun x ↦ congrArg φ (inverseTransposeCoordinateIso_hom_mk x)
  rw [toGL_pointsMulEquiv, toGL_pointsMulEquiv, ofConv_toConv, hcomp,
    ← GeneralLinear.pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso, ofConv_toConv]

/-- **Inverse transpose on `SLₙ`, on points, inside `SLₙ`.** Precomposing an algebra-valued point
of `SLₙ` with the inverse-transpose coordinate automorphism replaces its element `g` of `SLₙ(A)` by
`(g⁻¹)ᵀ`. -/
@[simp]
theorem pointsMulEquiv_comp_inverseTransposeCoordinateIso
    (φ : coordinateHopfAlgebra R n →ₐ[R] A) :
    pointsMulEquiv (R := R) (A := A) n
        (toConv (φ.comp ((inverseTransposeCoordinateIso R n).hom.hom :
          coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n))) =
      Matrix.SpecialLinearGroup.transpose (pointsMulEquiv (R := R) (A := A) n (toConv φ))⁻¹ := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [toGL_pointsMulEquiv_comp_inverseTransposeCoordinateIso]
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← map_inv Matrix.SpecialLinearGroup.toGL]
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.coe_transpose]

/-- **The fixed points of inverse transpose on `SLₙ` are the special orthogonal matrices.** A point
of `SLₙ` is fixed by inverse transpose exactly when its matrix is special orthogonal; over `ℝ`
these are the real points of `SO(n)`. -/
theorem comp_inverseTransposeCoordinateIso_eq_self_iff (φ : coordinateHopfAlgebra R n →ₐ[R] A) :
    φ.comp ((inverseTransposeCoordinateIso R n).hom.hom :
        coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R n) = φ ↔
      (pointsMulEquiv (R := R) (A := A) n (toConv φ) : Matrix (Fin n) (Fin n) A) ∈
        Matrix.specialOrthogonalGroup (Fin n) A := by
  rw [← toConv_injective.eq_iff, ← (pointsMulEquiv (R := R) (A := A) n).injective.eq_iff,
    ← Matrix.SpecialLinearGroup.toGL_inj, toGL_pointsMulEquiv_comp_inverseTransposeCoordinateIso,
    ← GLOrthogonal.mem_iff_inverseTranspose_eq, GLOrthogonal.mem_iff_mem_orthogonalGroup,
    Matrix.mem_specialOrthogonalGroup_iff]
  simp

end GeneralRing

section Real

variable {n : ℕ}

/-- **The twisted real points of inverse transpose on `SLₙ` are the special unitary matrices.** A
complex point `p` of `SLₙ` satisfies `p = θ(conj p)` for inverse transpose `θ` exactly when its
matrix lies in `SU(n)`. -/
theorem mem_twistedRealPoints_inverseTransposeCoordinateIso_iff
    (p : coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℂ) :
    p ∈ twistedRealPoints (inverseTransposeCoordinateIso ℝ n) ↔
      (pointsMulEquiv (R := ℝ) (A := ℂ) n (toConv p) : Matrix (Fin n) (Fin n) ℂ) ∈
        Matrix.specialUnitaryGroup (Fin n) ℂ := by
  have hmk : (coordinateMap ℝ n).hom.toAlgHom =
      Ideal.Quotient.mkₐ ℝ (definingHopfIdeal ℝ n).toIdeal :=
    AlgHom.ext (CommHopfAlgCat.mkQuotient_apply _ _)
  rw [inverseTransposeCoordinateIso_def,
    GeneralLinear.mem_twistedRealPoints_inverseTransposeQuotientIso_iff, ← hmk,
    ← toGL_pointsMulEquiv, mem_unitarySubgroup_GL_iff_mem_unitaryGroup,
    Matrix.mem_specialUnitaryGroup_iff]
  simp

/-- **Inverse transpose is a Cartan involution of `SLₙ` over `ℝ`**: its twisted real form is the
compact special unitary group `SU(n)`. -/
theorem isCartanInvolution_inverseTransposeCoordinateIso :
    IsCartanInvolution (inverseTransposeCoordinateIso ℝ n) :=
  inverseTransposeCoordinateIso_def (R := ℝ) (n := n) ▸
    GeneralLinear.isCartanInvolution_inverseTransposeQuotientIso _ _

end Real

section Two

variable {R : Type u} [CommRing R]

/-- **On `SL₂`, inner conjugation by `J = (0, 1; -1, 0)` is inverse transpose.** Here `J` is the
image in `SL₂(R)` of the inverse of Mathlib's `ModularGroup.S = (0, -1; 1, 0)`, and on points the
coordinate automorphism is `g ↦ J g J⁻¹ = (g⁻¹)ᵀ`. -/
theorem innerConjugationIso_S_inv :
    (coordinateHopfAlgebra R 2).innerConjugationIso
        ((pointsMulEquiv (R := R) (A := R) 2).symm
          ((ModularGroup.S : SL(2, ℤ)) : SL(2, R))⁻¹) =
      inverseTransposeCoordinateIso R 2 := by
  -- Both coordinate automorphisms are determined by their action on the universal point of
  -- `SL₂`, the identity of its coordinate algebra, so it suffices to compare the matrices
  -- `J g J⁻¹` and `(g⁻¹)ᵀ` for the generic matrix `g`.
  apply Iso.ext
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  rw [CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
  refine (AlgHom.id_comp _).symm.trans (Eq.trans ?_ (AlgHom.id_comp _))
  apply toConv_injective
  apply (pointsMulEquiv (R := R) (A := coordinateHopfAlgebra R 2) 2).injective
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [pointsMulEquiv_comp_pointConjugationAlgHom_symm]
  rw [toGL_pointsMulEquiv_comp_inverseTransposeCoordinateIso, ← toGL_pointsMulEquiv]
  generalize pointsMulEquiv (R := R) (A := coordinateHopfAlgebra R 2) 2
    (toConv (AlgHom.id R _)) = g
  rw [← Matrix.SpecialLinearGroup.toGL_map, Matrix.SpecialLinearGroup.map_intCast_coe,
    ← map_inv Matrix.SpecialLinearGroup.toGL, ← map_mul, ← map_mul]
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← map_inv Matrix.SpecialLinearGroup.toGL]
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_S_inv_mul_mul_S]

/-- **The twisted real points of inner conjugation by `J = (0, 1; -1, 0)` on `SL₂` are `SU(2)`.**
A complex point `p` of `SL₂` satisfies `p = J conj(p) J⁻¹` exactly when its matrix is special
unitary. -/
theorem mem_twistedRealPoints_innerConjugationIso_S_inv_iff
    (p : coordinateHopfAlgebra ℝ 2 →ₐ[ℝ] ℂ) :
    p ∈ twistedRealPoints ((coordinateHopfAlgebra ℝ 2).innerConjugationIso
        ((pointsMulEquiv (R := ℝ) (A := ℝ) 2).symm
          ((ModularGroup.S : SL(2, ℤ)) : SL(2, ℝ))⁻¹)) ↔
      (pointsMulEquiv (R := ℝ) (A := ℂ) 2 (toConv p) : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [innerConjugationIso_S_inv, mem_twistedRealPoints_inverseTransposeCoordinateIso_iff]

/-- **Inner conjugation by `J = (0, 1; -1, 0)` is a Cartan involution of `SL₂` over `ℝ`**: its
twisted real form is the compact group `SU(2)` (Milne, *Introduction to Shimura varieties*,
Example 1.15). -/
theorem isCartanInvolution_innerConjugationIso_S_inv :
    IsCartanInvolution ((coordinateHopfAlgebra ℝ 2).innerConjugationIso
      ((pointsMulEquiv (R := ℝ) (A := ℝ) 2).symm ((ModularGroup.S : SL(2, ℤ)) : SL(2, ℝ))⁻¹)) :=
  innerConjugationIso_S_inv (R := ℝ) ▸ isCartanInvolution_inverseTransposeCoordinateIso

end Two

end TauCeti.SpecialLinear
