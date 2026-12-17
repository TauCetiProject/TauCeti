/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Braided
public import TauCeti.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Simple.Classes

/-!
# The S-matrix of a braided pivotal category

For a braided pivotal category `C` over `ℂ` with simple unit, the (unnormalized) S-matrix is
indexed by the isomorphism classes of simple objects:
`S_ij` is the left trace of the double braiding `β_(Sᵢ, Sⱼ) ≫ β_(Sⱼ, Sᵢ)` of the chosen
representatives, read as a complex number through `End (𝟙_ C) ≃ ℂ`. We also define the dimensions
`d_i` of the simple classes, the duality matrix `E` with `E_ij = 1` exactly when `Sᵢ ≅ Sⱼᘁ`, and
the diagonal matrix `T` of inverse twists.

The double braiding is natural, so the trace does not depend on the chosen representatives
(`CategoryTheory.Iso.sMatrix_eq_of_iso`). Trace cyclicity makes `S` symmetric. The double braiding
with the unit is the identity, so the unit row of `S` is the row of dimensions, `S_0i = d_i`. In
a spherical category, the double braiding of `Xᘁ ⊗ Yᘁ` is the mate of that of `Y ⊗ X`, which gives
`S_{i* j*} = S_ij`.

## Main declarations

* `TauCeti.sMatrix`, `TauCeti.dualMatrix`, `TauCeti.tMatrix`, `TauCeti.simpleDim`: the S-matrix,
  the duality matrix, the T-matrix and the dimensions of the simple classes;
* `TauCeti.leftTrace_braiding_unit_comp_braiding`: the double braiding with the unit has trace
  the dimension;
* `CategoryTheory.Iso.leftTrace_braiding_comp_braiding_congr`: the trace depends only on
  the isomorphism classes, so any representatives give the same S-matrix and dimensions
  (`CategoryTheory.Iso.sMatrix_eq_of_iso`, `CategoryTheory.Iso.simpleDim_eq_of_iso`);
* `TauCeti.sMatrix_comm`, `TauCeti.sMatrix_transpose`: the S-matrix is symmetric;
* `CategoryTheory.Iso.sMatrix_eq_simpleDim_of_iso_unit`, `TauCeti.sMatrix_classOf_unit`,
  `TauCeti.sMatrix_classOf_unit_right`: the unit row and column are the dimensions;
* `TauCeti.leftTrace_braiding_comp_braiding_rightDual`,
  `CategoryTheory.Iso.sMatrix_eq_of_iso_rightDual`:
  in a spherical category, `S_{i* j*} = S_ij`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.13
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TauCeti

variable (C : Type u) [Category.{v} C]

section Duality

variable [Limits.HasZeroMorphisms C] [MonoidalCategory C] [RightRigidCategory C]

/-- The duality matrix: `E_ij = 1` if `Sᵢ ≅ Sⱼᘁ` and `E_ij = 0` otherwise. -/
noncomputable def dualMatrix : Matrix (SimpleClasses C) (SimpleClasses C) ℂ := by
  classical
  exact fun i j => if Nonempty (i.repr ≅ (j.repr)ᘁ) then 1 else 0

open Classical in
/-- Entries of the duality matrix test for an isomorphism with the right dual. -/
theorem dualMatrix_apply (i j : SimpleClasses C) :
    dualMatrix C i j = if Nonempty (i.repr ≅ (j.repr)ᘁ) then 1 else 0 := by
  simp only [dualMatrix]

/-- Dual representatives give an entry of one. -/
@[simp] theorem dualMatrix_apply_of_iso {i j : SimpleClasses C}
    (h : Nonempty (i.repr ≅ (j.repr)ᘁ)) : dualMatrix C i j = 1 := by
  rw [dualMatrix_apply, ite_eq_left h]

/-- Nondual representatives give an entry of zero. -/
@[simp] theorem dualMatrix_apply_of_not_iso {i j : SimpleClasses C}
    (h : ¬ Nonempty (i.repr ≅ (j.repr)ᘁ)) : dualMatrix C i j = 0 := by
  rw [dualMatrix_apply, ite_eq_right h]

end Duality

variable [Preadditive C] [MonoidalCategory C] [RigidCategory C]
variable [Limits.HasKernels C] [Linear ℂ C] [PivotalCategory C]

section Twist

variable [BraidedCategory C] [∀ i : SimpleClasses C, FiniteDimensional ℂ (i.repr ⟶ i.repr)]

/-- The T-matrix: the diagonal matrix of the inverse twists `θ_i⁻¹` of the simple classes, for
the twist of the braided pivotal structure. -/
noncomputable def tMatrix : Matrix (SimpleClasses C) (SimpleClasses C) ℂ := by
  classical
  exact Matrix.diagonal fun i => endAlgEquivOfSimple ℂ i.repr
    (End.of ((balancedOfBraidedPivotal C).twist.inv.app i.repr))

open Classical in
/-- The T-matrix has inverse twists on the diagonal and zeros elsewhere. -/
theorem tMatrix_apply (i j : SimpleClasses C) :
    tMatrix C i j = if i = j then endAlgEquivOfSimple ℂ i.repr
      (End.of ((balancedOfBraidedPivotal C).twist.inv.app i.repr)) else 0 := by
  rw [tMatrix, Matrix.diagonal_apply]

/-- A diagonal entry of the T-matrix is the inverse twist scalar. -/
@[simp] theorem tMatrix_apply_eq (i : SimpleClasses C) :
    tMatrix C i i = endAlgEquivOfSimple ℂ i.repr
      (End.of ((balancedOfBraidedPivotal C).twist.inv.app i.repr)) := by
  rw [tMatrix_apply, ite_eq_left rfl]

/-- Off-diagonal entries of the T-matrix vanish. -/
@[simp] theorem tMatrix_apply_ne {i j : SimpleClasses C} (h : i ≠ j) :
    tMatrix C i j = 0 := by
  rw [tMatrix_apply, ite_eq_right h]

end Twist

variable [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]

/-- The dimension `d_i` of a simple class: the left dimension of its representative, read as a
complex number. -/
noncomputable def simpleDim (i : SimpleClasses C) : ℂ :=
  endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim i.repr))

variable {C} in
/-- The dimension of a simple class can be computed with any representative. -/
theorem _root_.CategoryTheory.Iso.simpleDim_eq_of_iso
    {i : SimpleClasses C} {X : C} (e : i.repr ≅ X) :
    simpleDim C i = endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim X)) := by
  rw [simpleDim, leftDim_congr e]

variable [BraidedCategory C]

/-- The unnormalized S-matrix: `S_ij` is the left trace of the double braiding
`β_(Sᵢ, Sⱼ) ≫ β_(Sⱼ, Sᵢ)` of the chosen representatives of the simple classes `i` and `j`, read
as a complex number. -/
noncomputable def sMatrix : Matrix (SimpleClasses C) (SimpleClasses C) ℂ := fun i j =>
  endAlgEquivOfSimple ℂ (𝟙_ C)
    (End.of (leftTrace ((β_ i.repr j.repr).hom ≫ (β_ j.repr i.repr).hom)))

variable {C}

/-- The S-matrix can be computed with any representatives of the simple classes. -/
theorem _root_.CategoryTheory.Iso.sMatrix_eq_of_iso
    {i j : SimpleClasses C} {X Y : C} (eX : i.repr ≅ X)
    (eY : j.repr ≅ Y) : sMatrix C i j =
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftTrace ((β_ X Y).hom ≫ (β_ Y X).hom))) := by
  rw [sMatrix, eX.leftTrace_braiding_comp_braiding_congr eY]

/-- **Symmetry of the S-matrix**: `S_ij = S_ji`. -/
theorem sMatrix_comm (i j : SimpleClasses C) : sMatrix C i j = sMatrix C j i := by
  rw [sMatrix, sMatrix, leftTrace_comm]

/-- The S-matrix is symmetric. -/
@[simp] theorem sMatrix_transpose : (sMatrix C).transpose = sMatrix C :=
  Matrix.ext fun i j => sMatrix_comm j i

/-- **The unit row of the S-matrix**: if `Sᵢ` is the unit object then `S_ij = d_j`. -/
theorem _root_.CategoryTheory.Iso.sMatrix_eq_simpleDim_of_iso_unit
    {i : SimpleClasses C} (e : i.repr ≅ 𝟙_ C)
    (j : SimpleClasses C) : sMatrix C i j = simpleDim C j := by
  rw [e.sMatrix_eq_of_iso (Iso.refl _), leftTrace_braiding_unit_comp_braiding, simpleDim]

/-- The row of the S-matrix at the class of the unit object is the row of dimensions:
`S_0j = d_j`. -/
@[simp] theorem sMatrix_classOf_unit (j : SimpleClasses C) :
    sMatrix C (SimpleClasses.classOf (𝟙_ C)) j = simpleDim C j :=
  (SimpleClasses.classOfReprIso _).sMatrix_eq_simpleDim_of_iso_unit j

/-- The column of the S-matrix at the class of the unit object is the column of dimensions:
`S_i0 = d_i`. -/
@[simp] theorem sMatrix_classOf_unit_right (i : SimpleClasses C) :
    sMatrix C i (SimpleClasses.classOf (𝟙_ C)) = simpleDim C i := by
  rw [sMatrix_comm, sMatrix_classOf_unit]

/-- **Duality of the S-matrix**: in a spherical category, if `Sᵢ'` and `Sⱼ'` are the duals of `Sᵢ`
and `Sⱼ` then `S_i'j' = S_ij`. -/
theorem _root_.CategoryTheory.Iso.sMatrix_eq_of_iso_rightDual
    [SphericalCategory C] {i j i' j' : SimpleClasses C}
    (ei : i'.repr ≅ (i.repr)ᘁ) (ej : j'.repr ≅ (j.repr)ᘁ) : sMatrix C i' j' = sMatrix C i j := by
  rw [ei.sMatrix_eq_of_iso ej, leftTrace_braiding_comp_braiding_rightDual, ← sMatrix,
    sMatrix_comm]

end TauCeti
