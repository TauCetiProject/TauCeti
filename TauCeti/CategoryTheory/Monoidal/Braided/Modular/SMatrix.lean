/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Braided
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Nondegenerate
public import TauCeti.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Semisimple.Rigid

/-!
# The S-matrix of a braided pivotal category

For a braided pivotal category `C` over an algebraically closed field `k` with simple unit, the
(unnormalized) S-matrix is indexed by the isomorphism classes of simple objects:
`S_ij` is the left trace of the double braiding `β_(Sᵢ, Sⱼ) ≫ β_(Sⱼ, Sᵢ)` of the chosen
representatives, read in `k` through `End (𝟙_ C) ≃ₐ[k] k`. We also define the dimensions `d_i` of
the simple classes, the duality matrix `E` with `E_ij = 1` exactly when `Sᵢ ≅ Sⱼᘁ`, and the
diagonal matrix `T` of inverse twists.

The double braiding is natural, so the trace does not depend on the chosen representatives
(`CategoryTheory.Iso.sMatrix_eq_of_iso`). Trace cyclicity makes `S` symmetric. The double braiding
with the unit is the identity, so the unit row of `S` is the row of dimensions, `S_0i = d_i`.
Multiplying a matrix on the right or left by `E` dualizes its column or row index. In a spherical
category, the double braiding of `Xᘁ ⊗ Yᘁ` is the mate of that of `Y ⊗ X`, which gives
`S_{i* j*} = S_ij` and hence `E * S = S * E`. In a finite semisimple category, the dimension `d_i`
of every simple class is nonzero (`TauCeti.simpleDim_ne_zero`).

## Main declarations

* `TauCeti.sMatrix`, `TauCeti.dualMatrix`, `TauCeti.tMatrix`, `TauCeti.simpleDim`: the S-matrix,
  the duality matrix, the T-matrix and the dimensions of the simple classes;
* `TauCeti.mul_dualMatrix`, `TauCeti.dualMatrix_mul`: multiplying by `E` dualizes the column or
  row index;
* `TauCeti.simpleDim_classOf_unit`, `TauCeti.simpleDim_ne_zero`: the unit has dimension `1`, and
  every simple class of a finite semisimple pivotal category has nonzero dimension;
* `CategoryTheory.Iso.sMatrix_eq_of_iso`, `CategoryTheory.Iso.simpleDim_eq_of_iso`: independence of
  the chosen simple representatives;
* `TauCeti.sMatrix_comm`, `TauCeti.sMatrix_transpose`: the S-matrix is symmetric;
* `CategoryTheory.Iso.sMatrix_eq_simpleDim_of_iso_unit`, `TauCeti.sMatrix_classOf_unit`,
  `TauCeti.sMatrix_classOf_unit_right`: the unit row and column are the dimensions;
* `CategoryTheory.Iso.sMatrix_eq_of_iso_rightDual`, `TauCeti.commute_dualMatrix_sMatrix`: in a
  spherical category, `S_{i* j*} = S_ij` and `E * S = S * E`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.13
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u

namespace TauCeti

section Duality

variable (k : Type w) [Zero k] [One k]
variable (C : Type u) [Category.{v} C] [Limits.HasZeroMorphisms C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The duality matrix: `E_ij = 1` if `Sᵢ ≅ Sⱼᘁ` and `E_ij = 0` otherwise. -/
noncomputable def dualMatrix : Matrix (SimpleClasses C) (SimpleClasses C) k := by
  classical
  exact fun i j => if Nonempty (i.repr ≅ (j.repr)ᘁ) then 1 else 0

variable {k}

open Classical in
/-- Entries of the duality matrix test for an isomorphism with the right dual. -/
theorem dualMatrix_apply (i j : SimpleClasses C) :
    dualMatrix k C i j = if Nonempty (i.repr ≅ (j.repr)ᘁ) then 1 else 0 := by
  simp only [dualMatrix]

/-- Dual representatives give an entry of one. -/
@[simp] theorem dualMatrix_apply_of_iso {i j : SimpleClasses C}
    (h : Nonempty (i.repr ≅ (j.repr)ᘁ)) : dualMatrix k C i j = 1 := by
  rw [dualMatrix_apply, ite_eq_left h]

/-- Nondual representatives give an entry of zero. -/
@[simp] theorem dualMatrix_apply_of_not_iso {i j : SimpleClasses C}
    (h : ¬ Nonempty (i.repr ≅ (j.repr)ᘁ)) : dualMatrix k C i j = 0 := by
  rw [dualMatrix_apply, ite_eq_right h]

end Duality

section DualityMul

variable {k : Type w} [NonAssocSemiring k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Fintype (SimpleClasses C)]

/-- Multiplying by the duality matrix on the right dualizes the column index:
`(A * E)_ij = A_{i j*}`. -/
theorem mul_dualMatrix {m : Type*} (A : Matrix m (SimpleClasses C) k) :
    A * dualMatrix k C = A.submatrix id SimpleClasses.dual := by
  classical
  ext i j
  simp only [Matrix.mul_apply, dualMatrix_apply, ← SimpleClasses.eq_dual_iff j, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.submatrix_apply, id]

/-- Multiplying by the duality matrix on the left dualizes the row index:
`(E * A)_ij = A_{i* j}`. -/
theorem dualMatrix_mul [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
    {n : Type*} (A : Matrix (SimpleClasses C) n k) :
    dualMatrix k C * A = A.submatrix SimpleClasses.dual id := by
  ext i j
  rw [Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_eq_single i.dual]
  · rw [dualMatrix_apply_of_iso C
      ((SimpleClasses.eq_dual_iff _ _).1 (SimpleClasses.dual_dual i).symm), one_mul]
  · intro l _ hl
    rw [dualMatrix_apply_of_not_iso C
      (mt (SimpleClasses.eq_dual_iff _ _).2 fun h ↦ hl (by rw [h, SimpleClasses.dual_dual])),
      zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end DualityMul

section Pivotal

variable (k : Type w) [Field k] [IsAlgClosed k]
variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
variable [Limits.HasKernels C] [Linear k C] [PivotalCategory C]

section Twist

variable [BraidedCategory C] [∀ i : SimpleClasses C, FiniteDimensional k (i.repr ⟶ i.repr)]

/-- The T-matrix: the diagonal matrix of the inverse twists `θ_i⁻¹` of the simple classes, for
the twist of the braided pivotal structure. -/
noncomputable def tMatrix : Matrix (SimpleClasses C) (SimpleClasses C) k := by
  classical
  exact Matrix.diagonal fun i => endAlgEquivOfSimple k i.repr
    (End.of ((balancedOfBraidedPivotal C).twist.inv.app i.repr))

variable {k}

open Classical in
/-- The T-matrix has inverse twists on the diagonal and zeros elsewhere. -/
theorem tMatrix_apply (i j : SimpleClasses C) :
    tMatrix k C i j = if i = j then endAlgEquivOfSimple k i.repr
      (End.of ((balancedOfBraidedPivotal C).twist.inv.app i.repr)) else 0 := by
  rw [tMatrix, Matrix.diagonal_apply]

/-- A diagonal entry of the T-matrix is the inverse twist scalar. -/
@[simp] theorem tMatrix_apply_eq (i : SimpleClasses C) :
    tMatrix k C i i = endAlgEquivOfSimple k i.repr
      (End.of ((balancedOfBraidedPivotal C).twist.inv.app i.repr)) := by
  rw [tMatrix_apply, ite_eq_left rfl]

/-- Off-diagonal entries of the T-matrix vanish. -/
@[simp] theorem tMatrix_apply_ne {i j : SimpleClasses C} (h : i ≠ j) :
    tMatrix k C i j = 0 := by
  rw [tMatrix_apply, ite_eq_right h]

end Twist

variable [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- The dimension `d_i` of a simple class: the left dimension of its representative, read in `k`. -/
noncomputable def simpleDim (i : SimpleClasses C) : k :=
  endAlgEquivOfSimple k (𝟙_ C) (End.of (leftDim i.repr))

section SimpleDim

variable {k C}

/-- The defining formula of `TauCeti.simpleDim`. -/
theorem simpleDim_def (i : SimpleClasses C) :
    simpleDim k C i = endAlgEquivOfSimple k (𝟙_ C) (End.of (leftDim i.repr)) :=
  (rfl)

/-- The dimension of a simple class can be computed with any representative. -/
theorem _root_.CategoryTheory.Iso.simpleDim_eq_of_iso {i : SimpleClasses C} {X : C}
    (e : i.repr ≅ X) :
    simpleDim k C i = endAlgEquivOfSimple k (𝟙_ C) (End.of (leftDim X)) := by
  rw [simpleDim_def, leftDim_congr e]

/-- The dimension of the simple class of the tensor unit is `1`. -/
@[simp] theorem simpleDim_classOf_unit :
    simpleDim k C (SimpleClasses.classOf (𝟙_ C)) = 1 := by
  rw [(SimpleClasses.classOfReprIso (𝟙_ C)).simpleDim_eq_of_iso, leftDim_unit, End.of_id, map_one]

end SimpleDim

variable [BraidedCategory C]

/-- The unnormalized S-matrix: `S_ij` is the left trace of the double braiding
`β_(Sᵢ, Sⱼ) ≫ β_(Sⱼ, Sᵢ)` of the chosen representatives of the simple classes `i` and `j`, read
in `k`. -/
noncomputable def sMatrix : Matrix (SimpleClasses C) (SimpleClasses C) k := fun i j =>
  endAlgEquivOfSimple k (𝟙_ C)
    (End.of (leftTrace ((β_ i.repr j.repr).hom ≫ (β_ j.repr i.repr).hom)))

variable {k C}

/-- The defining formula of `TauCeti.sMatrix`. -/
theorem sMatrix_apply (i j : SimpleClasses C) :
    sMatrix k C i j =
      endAlgEquivOfSimple k (𝟙_ C)
        (End.of (leftTrace ((β_ i.repr j.repr).hom ≫ (β_ j.repr i.repr).hom))) :=
  (rfl)

/-- The S-matrix can be computed with any representatives of the simple classes. -/
theorem _root_.CategoryTheory.Iso.sMatrix_eq_of_iso
    {i j : SimpleClasses C} {X Y : C} (eX : i.repr ≅ X)
    (eY : j.repr ≅ Y) : sMatrix k C i j =
      endAlgEquivOfSimple k (𝟙_ C) (End.of (leftTrace ((β_ X Y).hom ≫ (β_ Y X).hom))) := by
  rw [sMatrix, eX.leftTrace_braiding_comp_braiding_congr eY]

/-- **Symmetry of the S-matrix**: `S_ij = S_ji`. -/
theorem sMatrix_comm (i j : SimpleClasses C) : sMatrix k C i j = sMatrix k C j i := by
  rw [sMatrix, sMatrix, leftTrace_comm]

/-- The S-matrix is symmetric. -/
@[simp] theorem sMatrix_transpose : (sMatrix k C).transpose = sMatrix k C :=
  Matrix.ext fun i j => sMatrix_comm j i

/-- **The unit row of the S-matrix**: if `Sᵢ` is the unit object then `S_ij = d_j`. -/
theorem _root_.CategoryTheory.Iso.sMatrix_eq_simpleDim_of_iso_unit
    {i : SimpleClasses C} (e : i.repr ≅ 𝟙_ C)
    (j : SimpleClasses C) : sMatrix k C i j = simpleDim k C j := by
  rw [e.sMatrix_eq_of_iso (Iso.refl _), leftTrace_braiding_unit_comp_braiding, simpleDim]

/-- The row of the S-matrix at the class of the unit object is the row of dimensions:
`S_0j = d_j`. -/
@[simp] theorem sMatrix_classOf_unit (j : SimpleClasses C) :
    sMatrix k C (SimpleClasses.classOf (𝟙_ C)) j = simpleDim k C j :=
  (SimpleClasses.classOfReprIso _).sMatrix_eq_simpleDim_of_iso_unit j

/-- The column of the S-matrix at the class of the unit object is the column of dimensions:
`S_i0 = d_i`. -/
@[simp] theorem sMatrix_classOf_unit_right (i : SimpleClasses C) :
    sMatrix k C i (SimpleClasses.classOf (𝟙_ C)) = simpleDim k C i := by
  rw [sMatrix_comm, sMatrix_classOf_unit]

/-- **Duality of the S-matrix**: in a spherical category, if `Sᵢ'` and `Sⱼ'` are the duals of `Sᵢ`
and `Sⱼ` then `S_i'j' = S_ij`. -/
theorem _root_.CategoryTheory.Iso.sMatrix_eq_of_iso_rightDual
    [SphericalCategory C] {i j i' j' : SimpleClasses C}
    (ei : i'.repr ≅ (i.repr)ᘁ) (ej : j'.repr ≅ (j.repr)ᘁ) :
    sMatrix k C i' j' = sMatrix k C i j := by
  rw [ei.sMatrix_eq_of_iso ej, leftTrace_braiding_comp_braiding_rightDual, ← sMatrix,
    sMatrix_comm]

end Pivotal

section Semisimple

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [PivotalCategory C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- In a finite semisimple pivotal category over an algebraically closed field, every simple class
with finite-dimensional endomorphisms has nonzero dimension. -/
theorem simpleDim_ne_zero (i : SimpleClasses C) [FiniteDimensional k (i.repr ⟶ i.repr)] :
    simpleDim k C i ≠ 0 := by
  intro h
  refine leftDim_ne_zero_of_surjective (R := k) (Simple.not_isZero i.repr)
    (bijective_algebraMap_end_of_simple k i.repr).surjective ?_
  have h0 : End.of (leftDim i.repr) = 0 :=
    (endAlgEquivOfSimple k (𝟙_ C)).injective (by simpa [simpleDim_def] using h)
  simpa using congrArg End.asHom h0

omit [MonoidalLinear k C] in
/-- In a finite semisimple braided spherical category, the duality matrix commutes with the
S-matrix: `E * S = S * E`. -/
theorem commute_dualMatrix_sMatrix [BraidedCategory C] [SphericalCategory C]
    [Fintype (SimpleClasses C)] : Commute (dualMatrix k C) (sMatrix k C) := by
  ext i j
  rw [dualMatrix_mul, mul_dualMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply, id, id,
    ← (SimpleClasses.dualReprIso i).sMatrix_eq_of_iso_rightDual
      (SimpleClasses.dualReprIso j.dual), SimpleClasses.dual_dual]

end Semisimple

end TauCeti
