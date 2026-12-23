/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.SMatrix
public import TauCeti.CategoryTheory.Simple.Rigid

/-!
# The Dong–Lin–Ng conventions for categorical modular matrices

`TauCeti.sMatrixDLN` takes the pivotal trace of the double braiding on `Xᘁ ⊗ Y`,
whereas `TauCeti.sMatrix` uses `X ⊗ Y`. On the same simple classes this replaces `S`
by `E * S`, where `E = dualMatrix k C` is charge conjugation. In a spherical category
this also equals `S * E`, so the two matrices have the same square.

The diagonal matrix `TauCeti.thetaMatrix` uses the forward twist of the braided pivotal
structure. It is inverse to `TauCeti.tMatrix`, which uses the inverse twist. Neither
comparison requires a choice of square root of the global dimension.

## References

* C. Dong, X. Lin and S.-H. Ng, *Congruence property in conformal field theory*,
  Algebra & Number Theory 9 (2015), §1.3, equations (1-3) and (1-4).
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.13.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u

namespace TauCeti

section ChargeConjugation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The pivotal identification with the double dual makes charge conjugation symmetric. -/
@[simp] theorem dualMatrix_transpose [Limits.HasZeroMorphisms C] [PivotalCategory C]
    {R : Type*} [Zero R] [One R] : (dualMatrix R C).transpose = dualMatrix R C := by
  classical
  have flip {X Y : C} : Nonempty (X ≅ Yᘁ) → Nonempty (Y ≅ Xᘁ) :=
    fun ⟨e⟩ ↦ ⟨pivotalIsoApp Y ≪≫ e.rightAdjointMate⟩
  ext i j
  rw [Matrix.transpose_apply, dualMatrix_apply, dualMatrix_apply]
  exact if_congr ⟨flip, flip⟩ rfl rfl

variable [Abelian C] [MonoidalPreadditive C] [DecidableEq (SimpleClasses C)]

/-- Charge conjugation is the identity matrix with columns indexed by the dual classes. -/
theorem dualMatrix_eq_submatrix_one {R : Type*} [Zero R] [One R] :
    dualMatrix R C = (1 : Matrix (SimpleClasses C) (SimpleClasses C) R).submatrix
      (Equiv.refl _) SimpleClasses.dual := by
  classical
  ext i j
  rw [dualMatrix_apply, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.one_apply]
  exact if_congr (SimpleClasses.eq_dual_iff j i).symm rfl rfl

/-- Charge conjugation squares to the identity on the simple classes. -/
@[simp] theorem dualMatrix_sq [PivotalCategory C] [Fintype (SimpleClasses C)]
    {R : Type*} [Semiring R] : dualMatrix R C ^ 2 = 1 := by
  rw [sq, dualMatrix_eq_submatrix_one, Matrix.mul_submatrix_one]
  ext i j
  have hj : j = j.dual.dual := (SimpleClasses.eq_dual_iff _ _).mpr
    ⟨pivotalIsoApp j.repr ≪≫ j.dualReprIso.rightAdjointMate⟩
  simp only [Matrix.submatrix_apply, Matrix.one_apply, Equiv.refl_apply, id_eq,
    Function.comp_apply, Equiv.refl_symm, ← hj]

end ChargeConjugation

section Matrices

variable (k : Type w) [Field k] [IsAlgClosed k]
variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [Limits.HasKernels C] [Linear k C] [PivotalCategory C] [BraidedCategory C]

section HopfLink

variable [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- The Dong–Lin–Ng S-matrix: dualize the first strand before tracing the double braiding. -/
noncomputable def sMatrixDLN : Matrix (SimpleClasses C) (SimpleClasses C) k := fun i j =>
  endAlgEquivOfSimple k (𝟙_ C)
    (End.of (leftTrace ((β_ i.reprᘁ j.repr).hom ≫ (β_ j.repr i.reprᘁ).hom)))

variable {k C}

/-- The Hopf-link trace defining the Dong–Lin–Ng matrix entry. -/
theorem sMatrixDLN_apply (i j : SimpleClasses C) :
    sMatrixDLN k C i j = endAlgEquivOfSimple k (𝟙_ C)
      (End.of (leftTrace ((β_ i.reprᘁ j.repr).hom ≫ (β_ j.repr i.reprᘁ).hom))) := (rfl)

/-- The unit row still records the dimensions, since the dual of the unit is the unit. -/
@[simp] theorem sMatrixDLN_classOf_unit (j : SimpleClasses C) :
    sMatrixDLN k C (SimpleClasses.classOf (𝟙_ C)) j = simpleDim k C j := by
  -- Take the mate against the canonical self-duality of the unit.
  let e : (SimpleClasses.classOf (𝟙_ C)).reprᘁ ≅ 𝟙_ C :=
    (SimpleClasses.classOfReprIso (𝟙_ C)).rightAdjointMate.symm
  rw [sMatrixDLN_apply, ← e.leftTrace_braiding_comp_braiding_congr (Iso.refl j.repr),
    leftTrace_braiding_unit_comp_braiding, simpleDim_def]

/-- In a spherical category dualizing the first strand is symmetric in the two labels. -/
@[simp] theorem sMatrixDLN_transpose [SphericalCategory C] :
    (sMatrixDLN k C).transpose = sMatrixDLN k C := by
  ext i j
  rw [Matrix.transpose_apply, sMatrixDLN_apply, sMatrixDLN_apply,
    ← (Iso.refl j.reprᘁ).leftTrace_braiding_comp_braiding_congr (pivotalIsoApp i.repr),
    leftTrace_braiding_comp_braiding_rightDual]

/-- In a spherical category the unit column also records the dimensions. -/
@[simp] theorem sMatrixDLN_classOf_unit_right [SphericalCategory C] (i : SimpleClasses C) :
    sMatrixDLN k C i (SimpleClasses.classOf (𝟙_ C)) = simpleDim k C i := by
  rw [← sMatrixDLN_transpose, Matrix.transpose_apply, sMatrixDLN_classOf_unit]

end HopfLink

section Twist

variable [∀ i : SimpleClasses C, FiniteDimensional k (i.repr ⟶ i.repr)]

/-- The forward twist in the basis of simple classes, with the Dong–Lin–Ng convention. -/
noncomputable def thetaMatrix : Matrix (SimpleClasses C) (SimpleClasses C) k := by
  classical
  exact Matrix.diagonal fun i => endAlgEquivOfSimple k i.repr
    (End.of ((balancedOfBraidedPivotal C).twist.hom.app i.repr))

variable {k C}

open Classical in
/-- The forward twist is diagonal with the Schur scalars of the twist on the diagonal. -/
theorem thetaMatrix_apply (i j : SimpleClasses C) :
    thetaMatrix k C i j = if i = j then endAlgEquivOfSimple k i.repr
      (End.of ((balancedOfBraidedPivotal C).twist.hom.app i.repr)) else 0 := by
  rw [thetaMatrix, Matrix.diagonal_apply]

/-- The diagonal entry at `i` is the twist scalar of its representative. -/
@[simp] theorem thetaMatrix_apply_eq (i : SimpleClasses C) :
    thetaMatrix k C i i = endAlgEquivOfSimple k i.repr
      (End.of ((balancedOfBraidedPivotal C).twist.hom.app i.repr)) := by
  rw [thetaMatrix_apply, ite_eq_left rfl]

/-- Off-diagonal entries of the forward twist vanish. -/
@[simp] theorem thetaMatrix_apply_ne {i j : SimpleClasses C} (h : i ≠ j) :
    thetaMatrix k C i j = 0 := by
  rw [thetaMatrix_apply, ite_eq_right h]

/-- The diagonal twist scalar can be computed on any representative of the simple class. -/
theorem _root_.CategoryTheory.Iso.thetaMatrix_eq_of_iso {i : SimpleClasses C} {X : C}
    [Simple X] [FiniteDimensional k (X ⟶ X)] (e : i.repr ≅ X) :
    thetaMatrix k C i i = endAlgEquivOfSimple k X
      (End.of ((balancedOfBraidedPivotal C).twist.hom.app X)) := by
  let θ := (balancedOfBraidedPivotal C).twist.hom
  have h : θ.app i.repr ≫ e.hom = e.hom ≫ θ.app X := θ.naturality e.hom |>.symm
  rw [thetaMatrix_apply_eq, ← e.endAlgEquivOfSimple_conj, h, e.inv_hom_id_assoc]

-- Use explicitly: `simp` expands every diagonal entry via `thetaMatrix_apply_eq`.
/-- The diagonal entry of the forward twist at the unit class is one. -/
theorem thetaMatrix_classOf_unit [Simple (𝟙_ C)] :
    thetaMatrix k C (SimpleClasses.classOf (𝟙_ C)) (SimpleClasses.classOf (𝟙_ C)) = 1 := by
  let := balancedOfBraidedPivotal C
  let e := SimpleClasses.classOfReprIso (𝟙_ C)
  have := (Linear.homCongr k e e).finiteDimensional
  rw [e.thetaMatrix_eq_of_iso, BalancedCategory.twist_hom_app_unit, End.of_id, map_one]

/-- The diagonal description of `Θ` for any choice of decidable equality on the labels. -/
theorem thetaMatrix_eq_diagonal [DecidableEq (SimpleClasses C)] :
    thetaMatrix k C = Matrix.diagonal fun i => endAlgEquivOfSimple k i.repr
      (End.of ((balancedOfBraidedPivotal C).twist.hom.app i.repr)) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [thetaMatrix_apply_eq, Matrix.diagonal_apply_eq]
  · rw [thetaMatrix_apply_ne h, Matrix.diagonal_apply_ne _ h]

variable [Fintype (SimpleClasses C)] [DecidableEq (SimpleClasses C)]

/-- The forward twist cancels the inverse twist on every simple summand. -/
@[simp] theorem thetaMatrix_mul_tMatrix : thetaMatrix k C * tMatrix k C = 1 := by
  ext i j
  rw [thetaMatrix_eq_diagonal, Matrix.diagonal_mul, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [tMatrix_apply_eq, ← map_mul, ← End.of_comp]
    simp only [Iso.inv_hom_id_app, Functor.id_obj, End.of_id, map_one, ite_true]
  · rw [tMatrix_apply_ne C h, mul_zero, ite_eq_right h]

/-- The inverse twist also cancels the forward twist. -/
@[simp] theorem tMatrix_mul_thetaMatrix : tMatrix k C * thetaMatrix k C = 1 :=
  mul_eq_one_comm.mp thetaMatrix_mul_tMatrix

/-- Inverting the inverse-twist matrix gives the Dong–Lin–Ng generator `Θ`. -/
@[simp] theorem inv_tMatrix : (tMatrix k C)⁻¹ = thetaMatrix k C :=
  Matrix.inv_eq_left_inv thetaMatrix_mul_tMatrix

/-- Inverting the Dong–Lin–Ng generator `Θ` gives the inverse-twist matrix. -/
@[simp] theorem inv_thetaMatrix : (thetaMatrix k C)⁻¹ = tMatrix k C :=
  Matrix.inv_eq_right_inv thetaMatrix_mul_tMatrix

end Twist

end Matrices

section Comparison

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [PivotalCategory C] [BraidedCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- The first strand can be dualized on simple classes instead of on objects. -/
theorem sMatrixDLN_eq_sMatrix_dual (i j : SimpleClasses C) :
    sMatrixDLN k C i j = sMatrix k C i.dual j := by
  rw [sMatrixDLN_apply, i.dualReprIso.sMatrix_eq_of_iso (Iso.refl j.repr)]

variable [Fintype (SimpleClasses C)]

/-- Passing to the Dong–Lin–Ng convention permutes the rows by charge conjugation. -/
theorem sMatrixDLN_eq_dualMatrix_mul_sMatrix :
    sMatrixDLN k C = dualMatrix k C * sMatrix k C := by
  classical
  rw [← dualMatrix_transpose, dualMatrix_eq_submatrix_one, Matrix.transpose_submatrix,
    Matrix.transpose_one, Matrix.one_submatrix_mul]
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply,
    id_eq, sMatrixDLN_eq_sMatrix_dual]

/-- The change of convention preserves nonsingularity. -/
@[simp] theorem isUnit_sMatrixDLN_iff [DecidableEq (SimpleClasses C)] :
    IsUnit (sMatrixDLN k C) ↔ IsUnit (sMatrix k C) := by
  have h : IsUnit (dualMatrix k C) := by
    rw [← isUnit_pow_iff (by decide : 2 ≠ 0), dualMatrix_sq]
    exact isUnit_one
  rw [sMatrixDLN_eq_dualMatrix_mul_sMatrix, IsUnit.mul_iff, and_iff_right h]

variable [SphericalCategory C]

/-- In the spherical case the same convention change can be made on the columns. -/
theorem sMatrixDLN_eq_sMatrix_mul_dualMatrix :
    sMatrixDLN k C = sMatrix k C * dualMatrix k C := by
  simpa only [sMatrixDLN_transpose, Matrix.transpose_mul, sMatrix_transpose,
    dualMatrix_transpose] using congrArg Matrix.transpose
      (sMatrixDLN_eq_dualMatrix_mul_sMatrix (k := k) (C := C))

/-- Both conventions give the same square, so the charge-conjugation relation transfers
without changing its scalar. -/
theorem sMatrixDLN_sq [DecidableEq (SimpleClasses C)] :
    sMatrixDLN k C ^ 2 = sMatrix k C ^ 2 := by
  have h : Commute (dualMatrix k C) (sMatrix k C) :=
    sMatrixDLN_eq_dualMatrix_mul_sMatrix.symm.trans sMatrixDLN_eq_sMatrix_mul_dualMatrix
  rw [sMatrixDLN_eq_dualMatrix_mul_sMatrix, h.mul_pow, dualMatrix_sq, one_mul]

end Comparison

end TauCeti
