/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Algebra.FixedInvertedUnits
public import TauCeti.LinearAlgebra.Matrix.SkewAdjoint
import TauCeti.LinearAlgebra.BilinearForm.Isometry

/-!
# The matrix group preserving a constant form

For a commutative semiring `A` and a square matrix `C` over `A`, this file defines the subgroup

```text
{g ∈ GL_ι(A) : g C gᵀ = C}
```

of the invertible matrices preserving `C` in the row convention of `TauCeti.ConstantForm`, and
shows that entrywise mapping along a ring homomorphism `f` sends it into the subgroup for
`C.map f`. Nothing is assumed of `C`. These are the matrix point groups that the constant-form
group schemes specialize, for instance `TauCeti.AntidiagonalSpecialOrthogonal.pointsSubgroup`.

If `C` is invertible, the subgroup consists of the units of the matrix algebra inverted by the
anti-endomorphism `a ↦ C aᵀ C⁻¹`.

## Main declarations

* `TauCeti.ConstantForm.pointsSubgroup`: the subgroup of `GL_ι(A)` preserving `C`, closed under
  products by `TauCeti.ConstantForm.mul_mul_mul_transpose_mul`.
* `TauCeti.ConstantForm.map_mem_pointsSubgroup`: entrywise mapping along a ring homomorphism
  preserves membership, with `C` replaced by `C.map f`.
* `TauCeti.ConstantForm.det_sq_eq_one_of_mem_pointsSubgroup`: a matrix preserving a form of regular
  determinant has determinant of square one.
* `TauCeti.ConstantForm.fixedInvertedUnits_transposeConjAlgHom_eq_pointsSubgroup`: for invertible
  `C`, the group consists of the units inverted by the anti-endomorphism `a ↦ C aᵀ C⁻¹`.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10, the group `{A ∈ GLₙ(R) | AᵗCA = C}` (in the
  column convention).
-/

public section

open Matrix MulOpposite

namespace TauCeti.ConstantForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section CommSemiring

variable {A : Type*} [CommSemiring A]

omit [DecidableEq ι] in
/-- The matrices `g` with `g C gᵀ = C` are closed under products. -/
theorem mul_mul_mul_transpose_mul {C a b : Matrix ι ι A} (ha : a * C * aᵀ = C)
    (hb : b * C * bᵀ = C) : a * b * C * (a * b)ᵀ = C :=
  calc a * b * C * (a * b)ᵀ = a * (b * C * bᵀ) * aᵀ := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = C := by rw [hb, ha]

/-- **The matrices preserving a constant form**: the invertible matrices `g` with `g C gᵀ = C`,
in the row convention of `TauCeti.ConstantForm`. -/
def pointsSubgroup (C : Matrix ι ι A) : Subgroup (GL ι A) where
  carrier := {g | (g : Matrix ι ι A) * C * (g : Matrix ι ι A)ᵀ = C}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at hg hh ⊢
    exact mul_mul_mul_transpose_mul hg hh
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one, transpose_one, Matrix.one_mul, Matrix.mul_one]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have hinv : ((g⁻¹ : GL ι A) : Matrix ι ι A) * (g : Matrix ι ι A) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    conv_lhs => rw [← hg]
    calc _ = (((g⁻¹ : GL ι A) : Matrix ι ι A) * (g : Matrix ι ι A)) * C *
            (((g⁻¹ : GL ι A) : Matrix ι ι A) * (g : Matrix ι ι A))ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = C := by rw [hinv, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Membership in the matrix group preserving `C`: `g C gᵀ = C`. -/
@[simp]
theorem mem_pointsSubgroup_iff {C : Matrix ι ι A} (g : GL ι A) :
    g ∈ pointsSubgroup C ↔ (g : Matrix ι ι A) * C * (g : Matrix ι ι A)ᵀ = C :=
  Iff.rfl

end CommSemiring

/-- **An isometry of a form of regular determinant has determinant squaring to one**: if
`g C gᵀ = C` and `det C` is not a zero divisor, then `(det g) ^ 2 = 1`. -/
theorem det_sq_eq_one_of_mem_pointsSubgroup {A : Type*} [CommRing A] {C : Matrix ι ι A}
    (hC : IsRegular C.det) {g : GL ι A} (hg : g ∈ pointsSubgroup C) :
    (g : Matrix ι ι A).det ^ 2 = 1 := by
  have h : BilinForm.IsIsometry (toBilin' C) (g : Matrix ι ι A)ᵀ.mulVecLin :=
    (BilinForm.isIsometry_iff_toMatrix (Pi.basisFun A ι)).mpr <| by
      simpa [LinearMap.BilinForm.toMatrix_basisFun] using (mem_pointsSubgroup_iff g).mp hg
  have hdet := h.det_sq_eq_one (Pi.basisFun A ι)
    (by simpa [LinearMap.BilinForm.toMatrix_basisFun] using hC.mem_nonZeroDivisors)
  rwa [det_mulVecLin, det_transpose] at hdet

/-- Entrywise mapping along a ring homomorphism `f` sends a matrix preserving `C` to a matrix
preserving `C.map f`. -/
theorem map_mem_pointsSubgroup {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {C : Matrix ι ι A} {g : GL ι A} (hg : g ∈ pointsSubgroup C) :
    Matrix.GeneralLinearGroup.map f g ∈ pointsSubgroup (C.map f) := by
  have hcoe : (Matrix.GeneralLinearGroup.map f g : Matrix ι ι B) = (g : Matrix ι ι A).map f := by
    ext i j
    exact Matrix.GeneralLinearGroup.map_apply f i j g
  rw [mem_pointsSubgroup_iff, hcoe, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
    (mem_pointsSubgroup_iff g).mp hg]

/-- An invertible matrix preserves the form `J` exactly when the anti-endomorphism `a ↦ J aᵀ J⁻¹`
inverts it. -/
theorem mem_fixedInvertedUnits_transposeConjAlgHom_iff {A : Type*} [CommRing A] (J g : GL ι A) :
    g ∈ fixedInvertedUnits (k := A) ∅ {transposeConjAlgHom _ J⁻¹.isUnit} ↔
      g ∈ pointsSubgroup (J : Matrix ι ι A) := by
  simp only [mem_fixedInvertedUnits, Set.mem_empty_iff_false, false_imp_iff, implies_true,
    true_and, Set.mem_singleton_iff, forall_eq, transposeConjAlgHom_apply, op_inj,
    transposeConj_apply, mem_pointsSubgroup_iff, ← coe_units_inv, inv_inv]
  rw [Units.mul_inv_eq_iff_eq_mul, Units.eq_inv_mul_iff_mul_eq, ← Matrix.mul_assoc]

/-- **The isometry group of `J` as a group of inverted units**: the invertible matrices preserving
the form `J` are those inverted by the anti-endomorphism `a ↦ J aᵀ J⁻¹`. -/
theorem fixedInvertedUnits_transposeConjAlgHom_eq_pointsSubgroup {A : Type*} [CommRing A]
    (J : GL ι A) : fixedInvertedUnits (k := A) ∅ {transposeConjAlgHom _ J⁻¹.isUnit} =
      pointsSubgroup (J : Matrix ι ι A) :=
  Subgroup.ext (mem_fixedInvertedUnits_transposeConjAlgHom_iff J)

end TauCeti.ConstantForm
