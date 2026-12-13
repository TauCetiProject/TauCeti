/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Simple.Classes
import TauCeti.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The S-matrix of a braided pivotal category

For a braided pivotal category `C` over `ℂ` with simple unit, the (unnormalized) S-matrix is
indexed by the isomorphism classes of simple objects:
`S_ij` is the left trace of the double braiding `β_(Sᵢ, Sⱼ) ≫ β_(Sⱼ, Sᵢ)` of the chosen
representatives, read as a complex number through `End (𝟙_ C) ≃ ℂ`. We also define the dimensions
`d_i` of the simple classes, the duality matrix `E` with `E_ij = 1` exactly when `Sᵢ ≅ Sⱼᘁ`, and
the diagonal matrix `T` of inverse twists.

The double braiding is natural, so the trace does not depend on the chosen representatives
(`TauCeti.sMatrix_eq_of_iso`). Cyclicity of the trace makes `S` symmetric. The double braiding
with the unit is the identity, so the unit row of `S` is the row of dimensions, `S_0i = d_i`. In
a spherical category, the double braiding of `Xᘁ ⊗ Yᘁ` is the mate of that of `Y ⊗ X`, which gives
`S_{i* j*} = S_ij`.

## Main declarations

* `TauCeti.sMatrix`, `TauCeti.dualMatrix`, `TauCeti.tMatrix`, `TauCeti.simpleDim`: the S-matrix,
  the duality matrix, the T-matrix and the dimensions of the simple classes;
* `TauCeti.leftTrace_braiding_unit_comp_braiding`: the double braiding with the unit has trace
  the dimension;
* `TauCeti.leftTrace_braiding_comp_braiding_congr`: the trace of the double braiding depends only
  on the isomorphism classes of the two objects, so the S-matrix and the dimensions can be
  computed with any representatives (`TauCeti.sMatrix_eq_of_iso`, `TauCeti.simpleDim_eq_of_iso`);
* `TauCeti.sMatrix_comm`, `TauCeti.sMatrix_transpose`: the S-matrix is symmetric;
* `TauCeti.sMatrix_eq_simpleDim_of_iso_unit`, `TauCeti.sMatrix_classOf_unit`,
  `TauCeti.sMatrix_classOf_unit_right`: the unit row and column are the dimensions;
* `TauCeti.leftTrace_braiding_comp_braiding_rightDual`, `TauCeti.sMatrix_eq_of_iso_rightDual`:
  in a spherical category, `S_{i* j*} = S_ij`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.13
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TauCeti

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [PivotalCategory C]

/-- The left trace of the double braiding `β_(X, Y) ≫ β_(Y, X)` only depends on `X` and `Y` up to
isomorphism. -/
theorem leftTrace_braiding_comp_braiding_congr {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') :
    leftTrace ((β_ X' Y').hom ≫ (β_ Y' X').hom) = leftTrace ((β_ X Y).hom ≫ (β_ Y X).hom) := by
  -- the double braiding is natural, so it is conjugated by `eX ⊗ eY`
  have h : (β_ X' Y').hom ≫ (β_ Y' X').hom =
      (eX ⊗ᵢ eY).inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (eX ⊗ᵢ eY).hom := by
    rw [Iso.eq_inv_comp, tensorIso_hom, braiding_naturality_assoc, braiding_naturality,
      Category.assoc]
  rw [h, leftTrace_conj]

/-- The double braiding with the unit object is the identity, so its left trace is the left
dimension. -/
theorem leftTrace_braiding_unit_comp_braiding (X : C) :
    leftTrace ((β_ (𝟙_ C) X).hom ≫ (β_ X (𝟙_ C)).hom) = leftDim X := by
  rw [braiding_tensorUnit_left, braiding_tensorUnit_right, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id, leftTrace_id, leftDim_congr (λ_ X)]

/-- In a spherical category, the left trace of the double braiding of `Xᘁ ⊗ Yᘁ` is that of
`Y ⊗ X`: the double braiding of `Xᘁ ⊗ Yᘁ` is the mate of the double braiding of `Y ⊗ X` with
respect to the tensor product pairing, and the trace of a mate is the trace. -/
theorem leftTrace_braiding_comp_braiding_rightDual [SphericalCategory C] (X Y : C) :
    leftTrace ((β_ (Xᘁ : C) (Yᘁ : C)).hom ≫ (β_ (Yᘁ : C) (Xᘁ : C)).hom) =
      leftTrace ((β_ Y X).hom ≫ (β_ X Y).hom) := by
  let p : ExactPairing (Y ⊗ X) ((Xᘁ : C) ⊗ (Yᘁ : C)) := ExactPairing.tensor
  let q : ExactPairing (Y ⊗ X) ((Y ⊗ X)ᘁ) := HasRightDual.exact
  set f := (β_ Y X).hom ≫ (β_ X Y).hom
  -- the mate of `f` for the tensor product pairing is the double braiding of `Xᘁ ⊗ Yᘁ`
  have h₁ : ExactPairing.rightMate p p f =
      (β_ (Xᘁ : C) (Yᘁ : C)).hom ≫ (β_ (Yᘁ : C) (Xᘁ : C)).hom :=
    ExactPairing.rightHom_ext (X := Y ⊗ X) (by
      rw [ExactPairing.rightMate_comp_evaluation]
      exact whiskerLeft_braiding_comp_braiding_comp_tensor_evaluation Y (Yᘁ) X (Xᘁ))
  -- and it is conjugate to Mathlib's mate `fᘁ`
  have h₂ : ExactPairing.rightMate p p f =
      (rightDualIso p q).hom ≫ fᘁ ≫ (rightDualIso p q).inv := by
    rw [ExactPairing.rightDualIso_hom, ExactPairing.rightDualIso_inv,
      rightAdjointMate_eq_rightMate, ← ExactPairing.comp_rightMate,
      ← ExactPairing.comp_rightMate, Category.id_comp, Category.comp_id]
  rw [← h₁, h₂, ← trace_eq_leftTrace, ← trace_eq_leftTrace, ← trace_rightAdjointMate f]
  exact trace_conj (rightDualIso p q).symm (fᘁ)

end Trace

variable (C : Type u) [Category.{v} C] [Preadditive C] [Limits.HasKernels C] [Linear ℂ C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategory C] [Simple (𝟙_ C)]
  [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]

/-- The dimension `d_i` of a simple class: the left dimension of its representative, read as a
complex number. -/
noncomputable def simpleDim (i : SimpleClasses C) : ℂ :=
  endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim i.repr))

/-- The dimension of a simple class can be computed with any representative. -/
theorem simpleDim_eq_of_iso {i : SimpleClasses C} {X : C} (e : i.repr ≅ X) :
    simpleDim C i = endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim X)) := by
  rw [simpleDim, leftDim_congr e]

/-- The duality matrix: `E_ij = 1` if `Sᵢ ≅ Sⱼᘁ` and `E_ij = 0` otherwise. -/
noncomputable def dualMatrix : Matrix (SimpleClasses C) (SimpleClasses C) ℂ := by
  classical
  exact fun i j => if Nonempty (i.repr ≅ (j.repr)ᘁ) then 1 else 0

variable [BraidedCategory C]

/-- The unnormalized S-matrix: `S_ij` is the left trace of the double braiding
`β_(Sᵢ, Sⱼ) ≫ β_(Sⱼ, Sᵢ)` of the chosen representatives of the simple classes `i` and `j`, read
as a complex number. -/
noncomputable def sMatrix : Matrix (SimpleClasses C) (SimpleClasses C) ℂ := fun i j =>
  endAlgEquivOfSimple ℂ (𝟙_ C)
    (End.of (leftTrace ((β_ i.repr j.repr).hom ≫ (β_ j.repr i.repr).hom)))

/-- The T-matrix: the diagonal matrix of the inverse twists `θ_i⁻¹` of the simple classes, for
the twist of the braided pivotal structure. -/
noncomputable def tMatrix [∀ X : C, FiniteDimensional ℂ (X ⟶ X)] :
    Matrix (SimpleClasses C) (SimpleClasses C) ℂ := by
  classical
  exact Matrix.diagonal fun i => endAlgEquivOfSimple ℂ i.repr
    (End.of ((balancedOfBraidedPivotal C).twist.inv.app i.repr))

variable {C}

/-- The S-matrix can be computed with any representatives of the simple classes. -/
theorem sMatrix_eq_of_iso {i j : SimpleClasses C} {X Y : C} (eX : i.repr ≅ X)
    (eY : j.repr ≅ Y) : sMatrix C i j =
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftTrace ((β_ X Y).hom ≫ (β_ Y X).hom))) := by
  rw [sMatrix, leftTrace_braiding_comp_braiding_congr eX eY]

/-- **Symmetry of the S-matrix**: `S_ij = S_ji`. -/
theorem sMatrix_comm (i j : SimpleClasses C) : sMatrix C i j = sMatrix C j i := by
  rw [sMatrix, sMatrix, leftTrace_comm]

/-- The S-matrix is symmetric. -/
theorem sMatrix_transpose : (sMatrix C).transpose = sMatrix C :=
  Matrix.ext fun i j => sMatrix_comm j i

/-- **The unit row of the S-matrix**: if `Sᵢ` is the unit object then `S_ij = d_j`. -/
theorem sMatrix_eq_simpleDim_of_iso_unit {i : SimpleClasses C} (e : i.repr ≅ 𝟙_ C)
    (j : SimpleClasses C) : sMatrix C i j = simpleDim C j := by
  rw [sMatrix_eq_of_iso e (Iso.refl _), leftTrace_braiding_unit_comp_braiding, simpleDim]

/-- The row of the S-matrix at the class of the unit object is the row of dimensions:
`S_0j = d_j`. -/
theorem sMatrix_classOf_unit (j : SimpleClasses C) :
    sMatrix C (SimpleClasses.classOf (𝟙_ C)) j = simpleDim C j :=
  sMatrix_eq_simpleDim_of_iso_unit (SimpleClasses.classOfReprIso _) j

/-- The column of the S-matrix at the class of the unit object is the column of dimensions:
`S_i0 = d_i`. -/
theorem sMatrix_classOf_unit_right (i : SimpleClasses C) :
    sMatrix C i (SimpleClasses.classOf (𝟙_ C)) = simpleDim C i := by
  rw [sMatrix_comm, sMatrix_classOf_unit]

/-- **Duality of the S-matrix**: in a spherical category, if `Sᵢ'` and `Sⱼ'` are the duals of `Sᵢ`
and `Sⱼ` then `S_i'j' = S_ij`. -/
theorem sMatrix_eq_of_iso_rightDual [SphericalCategory C] {i j i' j' : SimpleClasses C}
    (ei : i'.repr ≅ (i.repr)ᘁ) (ej : j'.repr ≅ (j.repr)ᘁ) : sMatrix C i' j' = sMatrix C i j := by
  rw [sMatrix_eq_of_iso ei ej, leftTrace_braiding_comp_braiding_rightDual, ← sMatrix,
    sMatrix_comm]

end TauCeti
