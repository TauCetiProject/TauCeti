/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.Cartan
public import TauCeti.Algebra.Lie.Orthogonal.TypeB.DiagonalCartan
import TauCeti.Algebra.Lie.GeneralLinear.Root.Space
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.Algebra.Lie.Weights.Semisimple

/-!
# Root-space coordinates for the split odd orthogonal Lie algebra

The standard coordinates of the split type-B module have weights `0`, `εᵢ`, and `-εᵢ`.
An ambient matrix entry therefore has weight equal to its row weight minus its column weight.
This file characterizes generalized root-space membership by those entry weights. These computations
are the coordinate input for classifying the roots and matching them to the abstract type-B root
datum.
`TauCeti.Algebra.Lie.Orthogonal.TypeB.Root.AllGenerators` locates all five standard root-generator
families in their root spaces.

Generalized root spaces are honest simultaneous eigenspaces over a reduced ring. Without zero
divisors, a root vector is supported exactly on entries of the requested weight. Neither statement
requires characteristic zero or invertibility of two.

## Main results

* `TauCeti.rootSpace_typeBDiagonalCartan_eq_weightSpace`: over a reduced ring, generalized root
  spaces are honest simultaneous eigenspaces.
* `TauCeti.rootSpace_typeBDiagonalCartan_apply_eq_zero_of_isRegular`: over any commutative ring, an
  entry of a generalized root vector vanishes when its weight difference from the root takes a
  regular value.
* `TauCeti.mem_rootSpace_typeBDiagonalCartan_iff`: without zero divisors, membership is
  equivalent to entrywise support on positions of the requested weight.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate II.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§8, 12.
-/

public section

namespace TauCeti

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K ι : Type*} [CommRing K] [DecidableEq ι] [Fintype ι]

/-- The coordinate weight in the split odd orthogonal module: zero in the middle, followed by
`εᵢ` and `-εᵢ` on the paired isotropic summands. -/
noncomputable def typeBCoordinateWeight (a : Unit ⊕ ι ⊕ ι) :
    Module.Dual K (typeBDiagonalCartan K ι) :=
  match a with
  | .inl _ => 0
  | .inr (.inl i) => typeBEpsilon i
  | .inr (.inr i) => -typeBEpsilon i

/-- The middle coordinate has zero weight. -/
@[simp] theorem typeBCoordinateWeight_inl (i : Unit) :
    typeBCoordinateWeight (K := K) (ι := ι) (.inl i) = 0 := (rfl)

/-- The first isotropic summand has coordinate weights `εᵢ`. -/
@[simp] theorem typeBCoordinateWeight_inr_inl (i : ι) :
    typeBCoordinateWeight (K := K) (.inr (.inl i)) = typeBEpsilon i := (rfl)

/-- The second isotropic summand has coordinate weights `-εᵢ`. -/
@[simp] theorem typeBCoordinateWeight_inr_inr (i : ι) :
    typeBCoordinateWeight (K := K) (.inr (.inr i)) = -typeBEpsilon i := (rfl)

/-- Coordinate weights evaluate as the corresponding diagonal entries. -/
@[simp] theorem typeBCoordinateWeight_apply (a : Unit ⊕ ι ⊕ ι)
    (A : typeBDiagonalCartan K ι) :
    typeBCoordinateWeight a A =
      (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) K) a a := by
  obtain ⟨d, hd⟩ := mem_typeBDiagonalCartan_iff.mp A.property
  rcases a with a | (a | a) <;>
    simp [typeBCoordinateWeight, typeBEpsilon_apply, hd]

/-- The weight of a matrix entry is its row weight minus its column weight. -/
noncomputable def typeBMatrixWeight (a b : Unit ⊕ ι ⊕ ι) :
    Module.Dual K (typeBDiagonalCartan K ι) :=
  typeBCoordinateWeight a - typeBCoordinateWeight b

/-- The defining equation of a matrix-entry weight. -/
theorem typeBMatrixWeight_def (a b : Unit ⊕ ι ⊕ ι) :
    typeBMatrixWeight (K := K) a b = typeBCoordinateWeight a - typeBCoordinateWeight b := (rfl)

/-- The middle-to-positive entry has weight `-εⱼ`. -/
@[simp] theorem typeBMatrixWeight_inl_inr_inl (u : Unit) (j : ι) :
    typeBMatrixWeight (K := K) (.inl u) (.inr (.inl j)) = -typeBEpsilon j := by
  simp [typeBMatrixWeight]

/-- The middle-to-negative entry has weight `εⱼ`. -/
@[simp] theorem typeBMatrixWeight_inl_inr_inr (u : Unit) (j : ι) :
    typeBMatrixWeight (K := K) (.inl u) (.inr (.inr j)) = typeBEpsilon j := by
  simp [typeBMatrixWeight]

/-- The positive-to-middle entry has weight `εᵢ`. -/
@[simp] theorem typeBMatrixWeight_inr_inl_inl (i : ι) (u : Unit) :
    typeBMatrixWeight (K := K) (.inr (.inl i)) (.inl u) = typeBEpsilon i := by
  simp [typeBMatrixWeight]

/-- The positive-to-positive entry has weight `εᵢ - εⱼ`. -/
@[simp] theorem typeBMatrixWeight_inr_inl_inr_inl (i j : ι) :
    typeBMatrixWeight (K := K) (.inr (.inl i)) (.inr (.inl j)) =
      typeBEpsilon i - typeBEpsilon j := by
  simp [typeBMatrixWeight]

/-- The positive-to-negative entry has weight `εᵢ + εⱼ`. -/
@[simp] theorem typeBMatrixWeight_inr_inl_inr_inr (i j : ι) :
    typeBMatrixWeight (K := K) (.inr (.inl i)) (.inr (.inr j)) =
      typeBEpsilon i + typeBEpsilon j := by
  simp [typeBMatrixWeight]

/-- The negative-to-middle entry has weight `-εᵢ`. -/
@[simp] theorem typeBMatrixWeight_inr_inr_inl (i : ι) (u : Unit) :
    typeBMatrixWeight (K := K) (.inr (.inr i)) (.inl u) = -typeBEpsilon i := by
  simp [typeBMatrixWeight]

/-- The negative-to-positive entry has weight `-(εᵢ + εⱼ)`. -/
@[simp] theorem typeBMatrixWeight_inr_inr_inr_inl (i j : ι) :
    typeBMatrixWeight (K := K) (.inr (.inr i)) (.inr (.inl j)) =
      -(typeBEpsilon i + typeBEpsilon j) := by
  simp [typeBMatrixWeight, sub_eq_add_neg, add_comm]

/-- The negative-to-negative entry has weight `εⱼ - εᵢ`. -/
@[simp] theorem typeBMatrixWeight_inr_inr_inr_inr (i j : ι) :
    typeBMatrixWeight (K := K) (.inr (.inr i)) (.inr (.inr j)) =
      typeBEpsilon j - typeBEpsilon i := by
  simp [typeBMatrixWeight, sub_eq_add_neg, add_comm]

/-- Matrix-entry weights evaluate as differences of diagonal entries. -/
@[simp] theorem typeBMatrixWeight_apply (a b : Unit ⊕ ι ⊕ ι)
    (A : typeBDiagonalCartan K ι) :
    typeBMatrixWeight a b A =
      (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) K) a a -
        (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) K) b b := by
  simp [typeBMatrixWeight]

/-- Diagonal entries have zero weight. -/
@[simp] theorem typeBMatrixWeight_self (a : Unit ⊕ ι ⊕ ι) :
    typeBMatrixWeight (K := K) a a = 0 := by
  simp [typeBMatrixWeight]

/-- The adjoint action of an element of the split diagonal Cartan is diagonal in the ambient
matrix-unit basis. -/
theorem toEnd_typeBDiagonalCartan_matrix_eq_toLin_diagonal (A : typeBDiagonalCartan K ι) :
    LieModule.toEnd K (typeBDiagonalCartan K ι) (Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) K) A =
      Matrix.toLin (Matrix.stdBasis K (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι))
        (Matrix.stdBasis K (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι))
        (Matrix.diagonal fun p : (Unit ⊕ ι ⊕ ι) × (Unit ⊕ ι ⊕ ι) =>
          typeBMatrixWeight p.1 p.2 A) := by
  obtain ⟨d, hd⟩ := mem_typeBDiagonalCartan_iff.mp A.property
  let D : diagonalCartan K (Unit ⊕ ι ⊕ ι) :=
    ⟨typeBDiagonalMatrix d, mem_diagonalCartan_iff_isDiag.mpr (isDiag_typeBDiagonalMatrix d)⟩
  -- Both restrictions act by the same ambient commutator; identify the acting endomorphism.
  have h : LieModule.toEnd K (typeBDiagonalCartan K ι)
      (Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) K) A =
      LieModule.toEnd K (diagonalCartan K (Unit ⊕ ι ⊕ ι))
        (Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) K) D := by
    ext X a b
    simp only [LieModule.toEnd_apply_apply, LieSubalgebra.coe_bracket_of_module]
    rw [hd]
  rw [h, toEnd_diagonalCartan_eq_toLin_diagonal]
  congr 2
  funext p
  rw [typeBMatrixWeight_apply, hd]

/-- Over a reduced ring, the root spaces for the split diagonal Cartan are honest simultaneous
eigenspaces rather than merely generalized eigenspaces. -/
theorem rootSpace_typeBDiagonalCartan_eq_weightSpace
    [IsReduced K] (χ : typeBDiagonalCartan K ι → K) :
    LieAlgebra.rootSpace (typeBDiagonalCartan K ι) χ =
      LieModule.weightSpace (LieAlgebra.Orthogonal.typeB ι K) χ :=
  genWeightSpace_eq_weightSpace_of_injective
    (f := (LieAlgebra.Orthogonal.typeB ι K).incl'.restrictLie (typeBDiagonalCartan K ι))
    (by simp) <|
    genWeightSpace_eq_weightSpace_of_maxGenEigenspace_eq_eigenspace (fun A μ => by
      rw [toEnd_typeBDiagonalCartan_matrix_eq_toLin_diagonal,
        maxGenEigenspace_toLin_diagonal_eq_eigenspace_of_isReduced]) χ

/-- The diagonal Cartan acts on each ambient matrix entry through its signed coordinate-difference
weight. The matrix need not itself lie in the type-`B` subalgebra. -/
@[simp]
theorem typeBDiagonalCartan_lie_apply (A : typeBDiagonalCartan K ι)
    (X : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) K) (a b : Unit ⊕ ι ⊕ ι) :
    ⁅(A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) K),
        X⁆ a b = typeBMatrixWeight a b A * X a b := by
  have hA : (A : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) K).IsDiag := by
    obtain ⟨d, hd⟩ := mem_typeBDiagonalCartan_iff.mp A.property
    exact hd ▸ isDiag_typeBDiagonalMatrix d
  rw [hA.lie_apply, typeBMatrixWeight_apply]

/-- Reading off the `(a, b)` entry of a type-`B` matrix turns the action of the diagonal Cartan
into scaling by the weight of that entry. -/
private theorem entryLinearMap_comp_incl_typeBDiagonalCartan_lie (A : typeBDiagonalCartan K ι)
    (Y : LieAlgebra.Orthogonal.typeB ι K) (a b : Unit ⊕ ι ⊕ ι) :
    ((entryLinearMap K K a b).comp (LieAlgebra.Orthogonal.typeB ι K).incl.toLinearMap) ⁅A, Y⁆ =
      typeBMatrixWeight a b A •
        ((entryLinearMap K K a b).comp (LieAlgebra.Orthogonal.typeB ι K).incl.toLinearMap) Y := by
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
    entryLinearMap_apply, LieSubalgebra.coe_bracket_of_module, LieSubalgebra.coe_bracket,
    smul_eq_mul, typeBDiagonalCartan_lie_apply]

/-- An entry of a generalized root vector vanishes when its weight difference from the root is
regular at some element of the diagonal Cartan. No reducedness or domain hypothesis is needed. -/
theorem rootSpace_typeBDiagonalCartan_apply_eq_zero_of_isRegular
    {χ : typeBDiagonalCartan K ι → K}
    {X : LieAlgebra.Orthogonal.typeB ι K}
    (hX : X ∈ LieAlgebra.rootSpace (typeBDiagonalCartan K ι) χ)
    (a b : Unit ⊕ ι ⊕ ι) (A : typeBDiagonalCartan K ι)
    (hreg : IsRegular (typeBMatrixWeight a b A - χ A)) :
    (X : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) K) a b = 0 := by
  simpa only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
    entryLinearMap_apply] using
    apply_eq_zero_of_mem_genWeightSpace hX A
      ((entryLinearMap K K a b).comp (LieAlgebra.Orthogonal.typeB ι K).incl.toLinearMap)
      (fun Y => entryLinearMap_comp_incl_typeBDiagonalCartan_lie A Y a b) hreg.left.isSMulRegular

/-- A type-`B` matrix supported on entries of weight `χ` belongs to the `χ` root space. -/
theorem mem_rootSpace_typeBDiagonalCartan_of_forall
    {χ : typeBDiagonalCartan K ι → K}
    {X : LieAlgebra.Orthogonal.typeB ι K}
    (h : ∀ a b, (typeBMatrixWeight a b : typeBDiagonalCartan K ι → K) ≠ χ →
      (X : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) K) a b = 0) :
    X ∈ LieAlgebra.rootSpace (typeBDiagonalCartan K ι) χ :=
  LieModule.weightSpace_le_genWeightSpace _ _ <|
    mem_weightSpace_of_forall_apply_eq_zero
      (φ := fun p : (Unit ⊕ ι ⊕ ι) × (Unit ⊕ ι ⊕ ι) =>
        (entryLinearMap K K p.1 p.2).comp (LieAlgebra.Orthogonal.typeB ι K).incl.toLinearMap)
      (fun p A Y => entryLinearMap_comp_incl_typeBDiagonalCartan_lie A Y p.1 p.2)
      (fun _ hm => Subtype.ext (Matrix.ext fun a b => by simpa using hm (a, b)))
      fun p hp => by
        simpa only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
          entryLinearMap_apply] using h p.1 p.2 hp

/-- For `[NoZeroDivisors K]`, a matrix in the split type-`B` Lie algebra belongs to the root space
of `χ` exactly when all entries whose signed coordinate difference is not `χ` vanish. -/
@[simp]
theorem mem_rootSpace_typeBDiagonalCartan_iff
    [NoZeroDivisors K]
    (χ : typeBDiagonalCartan K ι → K)
    (X : LieAlgebra.Orthogonal.typeB ι K) :
    X ∈ LieAlgebra.rootSpace (typeBDiagonalCartan K ι) χ ↔
      ∀ a b, (typeBMatrixWeight a b : typeBDiagonalCartan K ι → K) ≠ χ →
        (X : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) K) a b = 0 := by
  refine ⟨fun hX a b hab => ?_, mem_rootSpace_typeBDiagonalCartan_of_forall⟩
  obtain ⟨A, hA⟩ := Function.ne_iff.mp hab
  exact rootSpace_typeBDiagonalCartan_apply_eq_zero_of_isRegular hX a b A
    (IsRegular.of_ne_zero (sub_ne_zero.mpr hA))

end TauCeti
