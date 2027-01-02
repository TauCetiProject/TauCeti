/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Braided
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Nondegenerate
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.OfSpherical
public import TauCeti.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Simple.Rigid
import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon.Scalar

/-!
# The S-matrix of a braided pivotal category

For a braided pivotal category `C` over an algebraically closed field `k` with simple unit, the
(unnormalized) S-matrix is indexed by the isomorphism classes of simple objects:
`S_ij` is the left trace of the double braiding `β_(Sᵢ, Sⱼ) ≫ β_(Sⱼ, Sᵢ)` of the chosen
representatives, read in `k` through `End (𝟙_ C) ≃ₐ[k] k`. We also define the dimensions `d_i` of
the simple classes, the duality matrix `E` with `E_ij = 1` exactly when `Sᵢ ≅ Sⱼᘁ`, and the
diagonal matrices `T` of inverse twists and `Θ` of forward twists.

The double braiding is natural, so the trace does not depend on the chosen representatives
(`CategoryTheory.Iso.sMatrix_eq_of_iso`). Trace cyclicity makes `S` symmetric. The double braiding
with the unit is the identity, so the unit row of `S` is the row of dimensions, `S_0i = d_i`. In
a spherical category, the double braiding of `Xᘁ ⊗ Yᘁ` is the mate of that of `Y ⊗ X`, which gives
`S_{i* j*} = S_ij`, and left and right dimensions agree, which gives `d_{i*} = d_i`. In a finite
semisimple category, the dimension `d_i` of every simple class is nonzero
(`TauCeti.simpleDim_ne_zero`). A spherical twist on a finite semisimple category is ribbon, so
dual classes have equal twists, `θ_{i*} = θ_i` (`TauCeti.thetaMatrix_dual`), and equal inverse
twists (`TauCeti.tMatrix_dual`).

## Main declarations

* `TauCeti.sMatrix`, `TauCeti.dualMatrix`, `TauCeti.tMatrix`, `TauCeti.simpleDim`: the S-matrix,
  the duality matrix, the T-matrix and the dimensions of the simple classes;
* `TauCeti.dualMatrix_sq`, `TauCeti.inv_dualMatrix`: charge conjugation is its own inverse;
* `TauCeti.dualMatrix_mulVec_apply`: charge conjugation evaluates a vector at the dual class;
* `TauCeti.thetaMatrix`, `TauCeti.inv_tMatrix`: the forward twist matrix is the inverse of `T`;
* `TauCeti.balancedOfBraidedPivotal_twist_hom_app_repr`,
  `TauCeti.thetaMatrix_apply_mul_tMatrix_apply`, `TauCeti.thetaMatrix_mulVec_apply`,
  `TauCeti.tMatrix_mulVec_apply`: the twist of a simple representative is the scalar `θ_i`, and
  `Θ` and `T` act on vectors by the scalars `θ_i` and `θ_i⁻¹`;
* `TauCeti.endAlgEquivOfSimple_leftTrace_twist`: the trace of the twist of a simple class is
  `θ_i * d_i`;
* `TauCeti.simpleDim_classOf_unit`, `TauCeti.simpleDim_ne_zero`: the unit has dimension `1`, and
  every simple class of a finite semisimple pivotal category has nonzero dimension;
* `CategoryTheory.Iso.sMatrix_eq_of_iso`, `CategoryTheory.Iso.simpleDim_eq_of_iso`: independence of
  the chosen simple representatives;
* `TauCeti.sMatrix_comm`, `TauCeti.sMatrix_transpose`: the S-matrix is symmetric;
* `CategoryTheory.Iso.sMatrix_eq_simpleDim_of_iso_unit`, `TauCeti.sMatrix_classOf_unit`,
  `TauCeti.sMatrix_classOf_unit_right`: the unit row and column are the dimensions;
* `CategoryTheory.Iso.sMatrix_eq_of_iso_rightDual`,
  `CategoryTheory.Iso.simpleDim_eq_of_iso_rightDual`, `TauCeti.simpleDim_dual`: in a spherical
  category, `S_{i* j*} = S_ij` and `d_{i*} = d_i`;
* `TauCeti.thetaMatrix_dual`, `TauCeti.tMatrix_dual`, `TauCeti.commute_thetaMatrix_dualMatrix`:
  in a spherical semisimple category, dual classes have equal twists and inverse twists.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.13
* C. Dong, X. Lin and S.-H. Ng, *Congruence property in conformal field theory*,
  Algebra & Number Theory 9 (2015), §1.3, equation (1-4).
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

section ChargeConjugation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The pivotal identification with the double dual makes charge conjugation symmetric. -/
@[simp] theorem dualMatrix_transpose [Limits.HasZeroMorphisms C] [PivotalCategory C]
    {R : Type*} [Zero R] [One R] : (dualMatrix R C).transpose = dualMatrix R C := by
  classical
  ext i j
  rw [Matrix.transpose_apply, dualMatrix_apply, dualMatrix_apply]
  exact if_congr nonempty_iso_rightDual_comm rfl rfl

variable [Abelian C] [DecidableEq (SimpleClasses C)]

/-- Charge conjugation is the identity matrix with columns indexed by the dual classes. -/
theorem dualMatrix_eq_submatrix_one {R : Type*} [Zero R] [One R] :
    dualMatrix R C = (1 : Matrix (SimpleClasses C) (SimpleClasses C) R).submatrix
      (Equiv.refl _) SimpleClasses.dual := by
  classical
  ext i j
  rw [dualMatrix_apply, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.one_apply]
  exact if_congr (SimpleClasses.eq_dual_iff j i).symm rfl rfl

variable [Fintype (SimpleClasses C)] {R : Type*}

omit [DecidableEq (SimpleClasses C)] in
/-- Left multiplication by the transpose of charge conjugation dualizes the row index. -/
theorem transpose_dualMatrix_mul [NonAssocSemiring R] {ι : Type*}
    (A : Matrix (SimpleClasses C) ι R) :
    (dualMatrix R C).transpose * A = A.submatrix SimpleClasses.dual id := by
  classical
  rw [dualMatrix_eq_submatrix_one, Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.one_submatrix_mul, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp]

/-- The transpose is a left inverse of charge conjugation since duality is injective. -/
@[simp] theorem transpose_dualMatrix_mul_dualMatrix [NonAssocSemiring R] :
    (dualMatrix R C).transpose * dualMatrix R C = 1 := by
  rw [transpose_dualMatrix_mul, dualMatrix_eq_submatrix_one, Matrix.submatrix_submatrix,
    Equiv.coe_refl, Function.id_comp, Function.comp_id,
    Matrix.submatrix_one _ SimpleClasses.dual_injective]

/-- On finitely many simple classes duality is bijective, so the transpose is a right inverse. -/
@[simp] theorem dualMatrix_mul_transpose_dualMatrix [NonAssocSemiring R] :
    dualMatrix R C * (dualMatrix R C).transpose = 1 := by
  have h := Finite.injective_iff_bijective.mp (SimpleClasses.dual_injective (C := C))
  rw [dualMatrix_eq_submatrix_one, Matrix.transpose_submatrix, Matrix.transpose_one,
    ← Matrix.submatrix_mul _ _ _ _ _ h, Matrix.one_mul, Matrix.submatrix_one_equiv]

/-- Charge conjugation is invertible even without a pivotal structure. -/
@[simp] theorem isUnit_dualMatrix [Semiring R] : IsUnit (dualMatrix R C) :=
  isUnit_iff_exists.mpr
    ⟨_, dualMatrix_mul_transpose_dualMatrix, transpose_dualMatrix_mul_dualMatrix⟩

/-- The inverse of charge conjugation is its transpose. -/
@[simp] theorem inv_dualMatrix_eq_transpose [CommRing R] :
    (dualMatrix R C)⁻¹ = (dualMatrix R C).transpose :=
  Matrix.inv_eq_left_inv transpose_dualMatrix_mul_dualMatrix

variable [PivotalCategory C]

/-- Multiplying charge conjugation by itself gives the identity. -/
@[simp] theorem dualMatrix_mul_dualMatrix [NonAssocSemiring R] :
    dualMatrix R C * dualMatrix R C = 1 := by
  simpa only [dualMatrix_transpose] using transpose_dualMatrix_mul_dualMatrix (R := R) (C := C)

omit [DecidableEq (SimpleClasses C)] in
/-- Applying charge conjugation twice to the rows of a matrix leaves it unchanged. -/
@[simp] theorem dualMatrix_mul_dualMatrix_mul [NonAssocSemiring R] {ι : Type*}
    (A : Matrix (SimpleClasses C) ι R) : dualMatrix R C * (dualMatrix R C * A) = A := by
  rw [← dualMatrix_transpose, transpose_dualMatrix_mul, transpose_dualMatrix_mul]
  ext i j
  simp only [Matrix.submatrix_apply, SimpleClasses.dual_dual_of_pivotal, id_eq]

omit [DecidableEq (SimpleClasses C)] in
/-- Multiplying a vector by charge conjugation evaluates it at the dual class:
`(E v)_i = v_{i*}`. -/
@[simp] theorem dualMatrix_mulVec_apply [NonAssocSemiring R] (v : SimpleClasses C → R)
    (i : SimpleClasses C) : (dualMatrix R C).mulVec v i = v i.dual := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i.dual, dualMatrix_apply_of_iso (h :=
    (SimpleClasses.eq_dual_iff _ _).1 (SimpleClasses.dual_dual_of_pivotal i).symm), one_mul]
  · intro j _ hj
    rw [dualMatrix_apply_of_not_iso, zero_mul]
    intro h
    exact hj (by rw [(SimpleClasses.eq_dual_iff j i).2 h, SimpleClasses.dual_dual_of_pivotal])
  · simp

/-- Charge conjugation squares to the identity on the simple classes. -/
@[simp] theorem dualMatrix_sq [Semiring R] : dualMatrix R C ^ 2 = 1 := by
  rw [sq, dualMatrix_mul_dualMatrix]

/-- In a pivotal category charge conjugation is its own inverse. -/
theorem inv_dualMatrix [CommRing R] : (dualMatrix R C)⁻¹ = dualMatrix R C := by
  rw [inv_dualMatrix_eq_transpose, dualMatrix_transpose]

end ChargeConjugation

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

/-- The forward twist in the basis of simple classes, with the Dong–Lin–Ng convention. -/
noncomputable def thetaMatrix : Matrix (SimpleClasses C) (SimpleClasses C) k := by
  classical
  exact Matrix.diagonal fun i => endAlgEquivOfSimple k i.repr
    (End.of ((balancedOfBraidedPivotal C).twist.hom.app i.repr))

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

variable {C}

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

-- Simplify the unit entry before `thetaMatrix_apply_eq` expands the diagonal.
/-- The diagonal entry of the forward twist at the unit class is one. -/
@[simp high] theorem thetaMatrix_classOf_unit [Simple (𝟙_ C)] :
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

/-- The diagonal description of `T` for any choice of decidable equality on the labels. -/
theorem tMatrix_eq_diagonal [DecidableEq (SimpleClasses C)] :
    tMatrix k C = Matrix.diagonal fun i => endAlgEquivOfSimple k i.repr
      (End.of ((balancedOfBraidedPivotal C).twist.inv.app i.repr)) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [tMatrix_apply_eq, Matrix.diagonal_apply_eq]
  · rw [tMatrix_apply_ne C h, Matrix.diagonal_apply_ne _ h]

/-- The twist of the representative of a simple class is the diagonal entry `θ_i` of the forward
twist matrix times the identity. -/
theorem balancedOfBraidedPivotal_twist_hom_app_repr (i : SimpleClasses C) :
    (balancedOfBraidedPivotal C).twist.hom.app i.repr = thetaMatrix k C i i • 𝟙 i.repr := by
  rw [thetaMatrix_apply_eq]
  exact (endAlgEquivOfSimple_smul_id _).symm

/-- The forward and inverse twist of a simple class multiply to one: `θ_i * θ_i⁻¹ = 1`. -/
theorem thetaMatrix_apply_mul_tMatrix_apply (i : SimpleClasses C) :
    thetaMatrix k C i i * tMatrix k C i i = 1 := by
  rw [thetaMatrix_apply_eq, tMatrix_apply_eq, ← map_mul, ← End.of_comp]
  simp only [Iso.inv_hom_id_app, Functor.id_obj, End.of_id, map_one]

/-- The inverse and forward twist of a simple class multiply to one: `θ_i⁻¹ * θ_i = 1`. -/
theorem tMatrix_apply_mul_thetaMatrix_apply (i : SimpleClasses C) :
    tMatrix k C i i * thetaMatrix k C i i = 1 := by
  rw [mul_comm, thetaMatrix_apply_mul_tMatrix_apply]

-- Simplify the unit entry before `tMatrix_apply_eq` expands the diagonal.
/-- The diagonal entry of the T-matrix at the unit class is one. -/
@[simp high]
theorem tMatrix_classOf_unit [Simple (𝟙_ C)] :
    tMatrix k C (SimpleClasses.classOf (𝟙_ C)) (SimpleClasses.classOf (𝟙_ C)) = 1 := by
  have h := tMatrix_apply_mul_thetaMatrix_apply (k := k) (SimpleClasses.classOf (𝟙_ C))
  rwa [thetaMatrix_classOf_unit, mul_one] at h

section MulVec

variable [Fintype (SimpleClasses C)]

/-- Multiplying a vector by the forward twist matrix scales its entry at `i` by `θ_i`. -/
@[simp] theorem thetaMatrix_mulVec_apply (v : SimpleClasses C → k) (i : SimpleClasses C) :
    (thetaMatrix k C).mulVec v i = thetaMatrix k C i i * v i := by
  classical
  rw [thetaMatrix_eq_diagonal, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]

/-- Multiplying a vector by the T-matrix scales its entry at `i` by `θ_i⁻¹`. -/
@[simp] theorem tMatrix_mulVec_apply (v : SimpleClasses C → k) (i : SimpleClasses C) :
    (tMatrix k C).mulVec v i = tMatrix k C i i * v i := by
  classical
  rw [tMatrix_eq_diagonal, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]

end MulVec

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

/-- **Duality of dimensions**: in a spherical category, if `Sᵢ'` is the dual of `Sᵢ` then
`d_i' = d_i`. -/
theorem _root_.CategoryTheory.Iso.simpleDim_eq_of_iso_rightDual [SphericalCategory C]
    {i i' : SimpleClasses C} (e : i'.repr ≅ (i.repr)ᘁ) : simpleDim k C i' = simpleDim k C i := by
  rw [e.simpleDim_eq_of_iso, leftDim_rightDual, ← leftDim_eq_rightDim, simpleDim_def]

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

section TwistTrace

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ i : SimpleClasses C, FiniteDimensional k (i.repr ⟶ i.repr)]

/-- The twist of a simple object is a scalar multiple of the identity, and its trace is that
scalar times the dimension: `Tr(θ_{Sᵢ}) = θ_i * d_i`. -/
theorem endAlgEquivOfSimple_leftTrace_twist (i : SimpleClasses C) :
    endAlgEquivOfSimple k (𝟙_ C)
        (End.of (leftTrace ((balancedOfBraidedPivotal C).twist.hom.app i.repr))) =
      thetaMatrix k C i i * simpleDim k C i := by
  simp only [Functor.id_obj, balancedOfBraidedPivotal_twist_hom_app_repr (k := k), leftTrace_smul,
    leftTrace_id, End.of_smul, map_smul, smul_eq_mul, simpleDim_def]

end TwistTrace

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

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C] in
/-- **Duality of dimensions**: in a spherical category, `d_{i*} = d_i`. -/
@[simp] theorem simpleDim_dual [SphericalCategory C] (i : SimpleClasses C) :
    simpleDim k C i.dual = simpleDim k C i :=
  i.dualReprIso.simpleDim_eq_of_iso_rightDual

end Semisimple

section Spherical

variable {k : Type w} [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [SphericalCategory C] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
  [∀ i : SimpleClasses C, FiniteDimensional k (i.repr ⟶ i.repr)]

-- Simplify the dual entry before `thetaMatrix_apply_eq` expands the diagonal.
/-- In a spherical semisimple category the twist is ribbon, so dual simple classes have equal
twists: `θ_{i*} = θ_i`. -/
@[simp high]
theorem thetaMatrix_dual (i : SimpleClasses C) :
    thetaMatrix k C i.dual i.dual = thetaMatrix k C i i := by
  let := balancedOfBraidedPivotal C
  have := ribbonCategory_of_sphericalCategory (C := C)
  have := (Linear.homCongr k i.dualReprIso i.dualReprIso).finiteDimensional
  rw [i.dualReprIso.thetaMatrix_eq_of_iso, RibbonCategory.twist_hom_app_rightDual_eq_smul
    (balancedOfBraidedPivotal_twist_hom_app_repr (k := k) i)]
  simp only [End.of_smul, map_smul, End.of_id, map_one, smul_eq_mul, mul_one]

-- Simplify the dual entry before `tMatrix_apply_eq` expands the diagonal.
/-- In a spherical semisimple category dual simple classes have equal inverse twists:
`θ_{i*}⁻¹ = θ_i⁻¹`. -/
@[simp high]
theorem tMatrix_dual (i : SimpleClasses C) :
    tMatrix k C i.dual i.dual = tMatrix k C i i := by
  calc tMatrix k C i.dual i.dual
      = tMatrix k C i.dual i.dual * (thetaMatrix k C i i * tMatrix k C i i) := by
        rw [thetaMatrix_apply_mul_tMatrix_apply, mul_one]
    _ = tMatrix k C i i := by
        rw [← mul_assoc, ← thetaMatrix_dual, tMatrix_apply_mul_thetaMatrix_apply, one_mul]

/-- In a spherical semisimple category the forward twist matrix commutes with charge
conjugation. -/
theorem commute_thetaMatrix_dualMatrix [Fintype (SimpleClasses C)] :
    Commute (thetaMatrix k C) (dualMatrix k C) := by
  classical
  ext i j
  rw [thetaMatrix_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, ← thetaMatrix_apply_eq,
    ← thetaMatrix_apply_eq]
  by_cases h : i = j.dual
  · rw [h, thetaMatrix_dual, mul_comm]
  · rw [dualMatrix_apply_of_not_iso (h := fun e ↦ h ((SimpleClasses.eq_dual_iff j i).2 e)),
      mul_zero, zero_mul]

end Spherical

end TauCeti
