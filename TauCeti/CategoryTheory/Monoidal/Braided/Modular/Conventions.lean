/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.SMatrix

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

section HopfLink

variable (k : Type w) [Field k] [IsAlgClosed k]
variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [Limits.HasKernels C] [Linear k C] [PivotalCategory C] [BraidedCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- The Dong–Lin–Ng S-matrix: dualize the first strand before tracing the double braiding. -/
noncomputable def sMatrixDLN : Matrix (SimpleClasses C) (SimpleClasses C) k := fun i j =>
  endAlgEquivOfSimple k (𝟙_ C)
    (End.of (leftTrace ((β_ i.reprᘁ j.repr).hom ≫ (β_ j.repr i.reprᘁ).hom)))

variable {k C}

/-- The Hopf-link trace defining the Dong–Lin–Ng matrix entry. -/
theorem sMatrixDLN_apply (i j : SimpleClasses C) :
    sMatrixDLN k C i j = endAlgEquivOfSimple k (𝟙_ C)
      (End.of (leftTrace ((β_ i.reprᘁ j.repr).hom ≫ (β_ j.repr i.reprᘁ).hom))) := (rfl)

/-- The Dong–Lin–Ng S-matrix can be computed with any representatives of the simple classes. -/
theorem _root_.CategoryTheory.Iso.sMatrixDLN_eq_of_iso
    {i j : SimpleClasses C} {X Y : C} (eX : i.repr ≅ X) (eY : j.repr ≅ Y) :
    sMatrixDLN k C i j = endAlgEquivOfSimple k (𝟙_ C)
      (End.of (leftTrace ((β_ Xᘁ Y).hom ≫ (β_ Y Xᘁ).hom))) := by
  rw [sMatrixDLN_apply, eX.rightAdjointMate.symm.leftTrace_braiding_comp_braiding_congr eY]

/-- The unit row still records the dimensions, since the dual of the unit is the unit. -/
@[simp] theorem sMatrixDLN_classOf_unit (j : SimpleClasses C) :
    sMatrixDLN k C (SimpleClasses.classOf (𝟙_ C)) j = simpleDim k C j := by
  rw [(SimpleClasses.classOfReprIso (𝟙_ C)).sMatrixDLN_eq_of_iso (Iso.refl j.repr),
    ← (rightDualUnitIso C).leftTrace_braiding_comp_braiding_congr (Iso.refl j.repr),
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
  rw [← dualMatrix_transpose, transpose_dualMatrix_mul]
  ext i j
  rw [Matrix.submatrix_apply, id_eq, sMatrixDLN_eq_sMatrix_dual]

/-- The change of convention preserves nonsingularity. -/
@[simp] theorem isUnit_sMatrixDLN_iff [DecidableEq (SimpleClasses C)] :
    IsUnit (sMatrixDLN k C) ↔ IsUnit (sMatrix k C) := by
  rw [sMatrixDLN_eq_dualMatrix_mul_sMatrix, IsUnit.mul_iff, and_iff_right isUnit_dualMatrix]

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
  rw [sq, sq]
  calc
    _ = (sMatrix k C * dualMatrix k C) * (dualMatrix k C * sMatrix k C) :=
      congrArg₂ (· * ·) sMatrixDLN_eq_sMatrix_mul_dualMatrix sMatrixDLN_eq_dualMatrix_mul_sMatrix
    _ = _ := by rw [Matrix.mul_assoc, dualMatrix_mul_dualMatrix_mul]

end Comparison

end TauCeti
