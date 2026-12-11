/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Hamilton
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
public import TauCeti.RepresentationTheory.ScalarCommutator
public import TauCeti.RepresentationTheory.SU2.BinaryDihedral

/-!
# The two-dimensional complex representation of `Q₈`

The quaternion group `Q₈ = QuaternionGroup 2` acts on `ℂ²` through its binary dihedral embedding
in `SU(2)` (`TauCeti.SU2.binaryDihedralHom 2`): `i = a 1 ↦ !![√-1, 0; 0, -√-1]`,
`j = xa 0 ↦ !![0, 1; -1, 0]` and `k = xa 3 ↦ !![0, √-1; √-1, 0]`. In quaternion coordinates these
are the matrices `Quaternion.toComplexMatrix` of the images of Hamilton's quaternions
(`TauCeti.quaternionGroupTwoToQuaternion`).
Its commutant is the scalars, it is irreducible, and its character is `2` at `1`, `-2` at
`-1 = a 2` and `0` elsewhere, so it is invariant under every automorphism of `Q₈`.

## Main definitions

* `TauCeti.quaternionGroupTwoMatrix`: the representation as a homomorphism to `2 × 2` matrices.
* `TauCeti.quaternionGroupTwoRep`: the representation on `Fin 2 → ℂ`.
* `TauCeti.quaternionGroupTwoToSpecialLinear`: the embedding in `SL₂(ℂ)` obtained from
  `Matrix.specialUnitaryGroup.toSL`.

## Main results

* `TauCeti.quaternionGroupTwoMatrix_eq_toComplexMatrix` and
  `TauCeti.toComplexEnd_quaternionGroupTwoToQuaternion`: its matrices and linear maps in
  quaternion coordinates.
* `QuaternionGroup.det_quaternionGroupTwoMatrix`: its matrices have determinant one.
* `QuaternionGroup.quaternionGroupTwoRep_area`: the representation preserves the standard
  alternating form on `ℂ²` by `Matrix.mulVec_area_fin_two`.
* `TauCeti.exists_eq_algebraMap_of_commute_quaternionGroupTwoRep`: its commutant is the scalars.
* `TauCeti.isIrreducible_quaternionGroupTwoRep`: it is irreducible.
* `TauCeti.trace_quaternionGroupTwoMatrix`: its character values.
* `TauCeti.character_quaternionGroupTwoRep_mulAut_apply`: its character is invariant under every
  automorphism of `Q₈`.
-/

public section

open Complex Matrix QuaternionGroup
open scoped Quaternion

namespace TauCeti

/-- The two-dimensional complex representation of `Q₈ = QuaternionGroup 2`, as matrices: the
binary dihedral representation `SU2.binaryDihedralHom 2` of `Q₈` in `SU(2)` (`a 1 ↦ i`,
`xa 0 ↦ j`), followed by the inclusion of `SU(2)` in the matrices. -/
noncomputable def quaternionGroupTwoMatrix : QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype.comp (SU2.binaryDihedralHom 2)

/-- `ρ(g)` is the matrix of the binary dihedral element of `g`. -/
theorem quaternionGroupTwoMatrix_apply (g : QuaternionGroup 2) :
    quaternionGroupTwoMatrix g = SU2.binaryDihedralHom 2 g :=
  (rfl)

/-- `ρ(i) = !![√-1, 0; 0, -√-1]`. -/
@[simp]
theorem quaternionGroupTwoMatrix_a_one : quaternionGroupTwoMatrix (a 1) = !![I, 0; 0, -I] := by
  have h : Complex.exp (Real.pi * I / 2) = I := by
    rw [mul_div_right_comm, exp_pi_div_two_mul_I]
  rw [quaternionGroupTwoMatrix_apply, SU2.binaryDihedralHom_a, ← SU2.binaryDihedralRotation_def,
    SU2.coe_binaryDihedralRotation, Nat.cast_ofNat, h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.exp_neg, h]

/-- `ρ(j) = !![0, 1; -1, 0]`. -/
@[simp]
theorem quaternionGroupTwoMatrix_xa_zero : quaternionGroupTwoMatrix (xa 0) = !![0, 1; -1, 0] := by
  rw [quaternionGroupTwoMatrix_apply, SU2.binaryDihedralHom_xa, AddChar.map_zero_eq_one, map_one,
    mul_one, SU2.coe_weylElement_inv]

/-- `ρ(-1) = -1`. -/
@[simp]
theorem quaternionGroupTwoMatrix_a_two : quaternionGroupTwoMatrix (a 2) = -1 := by
  have h := SU2.coe_binaryDihedralRotation_pow_self 2
  rw [SU2.binaryDihedralRotation_pow, Nat.cast_ofNat] at h
  rw [quaternionGroupTwoMatrix_apply]
  exact h

/-- `ρ(k) = !![0, √-1; √-1, 0]`. -/
@[simp]
theorem quaternionGroupTwoMatrix_xa_three : quaternionGroupTwoMatrix (xa 3) = !![0, I; I, 0] := by
  rw [show (xa 3 : QuaternionGroup 2) = xa 0 * a 1 * a 2 by decide, map_mul, map_mul,
    quaternionGroupTwoMatrix_xa_zero, quaternionGroupTwoMatrix_a_one,
    quaternionGroupTwoMatrix_a_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- In quaternion coordinates, `ρ(g)` is the matrix of the quaternion
`quaternionGroupTwoToQuaternion g`. -/
theorem quaternionGroupTwoMatrix_eq_toComplexMatrix (g : QuaternionGroup 2) :
    quaternionGroupTwoMatrix g = Quaternion.toComplexMatrix (quaternionGroupTwoToQuaternion g) := by
  -- Both sides are homomorphisms of `Q₈`, so it suffices to compare them on `i` and `j`.
  refine DFunLike.congr_fun (QuaternionGroup.monoidHom_ext (f := quaternionGroupTwoMatrix)
    (g := (Quaternion.toComplexMatrix : ℍ[ℝ] →* Matrix (Fin 2) (Fin 2) ℂ).comp
      quaternionGroupTwoToQuaternion) ?_ ?_) g <;>
  · have h1 : (1 : ZMod (2 * 2)).val = 1 := by decide
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h1, Quaternion.toComplexMatrix_apply, Quaternion.coe_ofComplex, Quaternion.coeComplex,
        quaternionGroupTwoToQuaternion_a, quaternionGroupTwoToQuaternion_xa]

/-- The two-dimensional complex representation of `Q₈` on `Fin 2 → ℂ`. -/
noncomputable def quaternionGroupTwoRep : Representation ℂ (QuaternionGroup 2) (Fin 2 → ℂ) :=
  (MonoidHom.ofClass (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2))).comp quaternionGroupTwoMatrix

/-- `quaternionGroupTwoRep g` is the linear map of the matrix `quaternionGroupTwoMatrix g`. -/
theorem quaternionGroupTwoRep_apply (g : QuaternionGroup 2) :
    quaternionGroupTwoRep g = Matrix.toLin' (quaternionGroupTwoMatrix g) :=
  (rfl)

/-- The matrix of `quaternionGroupTwoRep g` is `quaternionGroupTwoMatrix g`. -/
@[simp]
theorem toMatrix'_quaternionGroupTwoRep (g : QuaternionGroup 2) :
    LinearMap.toMatrix' (quaternionGroupTwoRep g) = quaternionGroupTwoMatrix g := by
  rw [quaternionGroupTwoRep_apply, Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin]

/-- `ρ(g)` is the image of the quaternion `quaternionGroupTwoToQuaternion g` under
`Quaternion.toComplexEnd`. -/
theorem toComplexEnd_quaternionGroupTwoToQuaternion (g : QuaternionGroup 2) :
    Quaternion.toComplexEnd (quaternionGroupTwoToQuaternion g) = quaternionGroupTwoRep g := by
  rw [Quaternion.toComplexEnd_apply, quaternionGroupTwoRep_apply,
    quaternionGroupTwoMatrix_eq_toComplexMatrix]

/-- The two-dimensional matrix representation of `QuaternionGroup 2` with codomain `SL₂(ℂ)`. -/
noncomputable def quaternionGroupTwoToSpecialLinear :
    QuaternionGroup 2 →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  Matrix.specialUnitaryGroup.toSL.comp (SU2.binaryDihedralHom 2)

/-- Coercing the special linear representation to matrices recovers `quaternionGroupTwoMatrix`. -/
@[simp]
theorem _root_.QuaternionGroup.coe_quaternionGroupTwoToSpecialLinear (g : QuaternionGroup 2) :
    (quaternionGroupTwoToSpecialLinear g : Matrix (Fin 2) (Fin 2) ℂ) =
      quaternionGroupTwoMatrix g := by
  rw [quaternionGroupTwoToSpecialLinear, MonoidHom.comp_apply, specialUnitaryGroup.coe_toSL,
    quaternionGroupTwoMatrix_apply]

/-- The special linear representation of `QuaternionGroup 2` is faithful. -/
theorem quaternionGroupTwoToSpecialLinear_injective :
    Function.Injective quaternionGroupTwoToSpecialLinear :=
  Matrix.specialUnitaryGroup.toSL_injective.comp (SU2.binaryDihedralHom_injective 2)

/-- Every matrix of `quaternionGroupTwoMatrix` has determinant one. -/
@[simp]
theorem _root_.QuaternionGroup.det_quaternionGroupTwoMatrix (g : QuaternionGroup 2) :
    (quaternionGroupTwoMatrix g).det = 1 := by
  simpa only [QuaternionGroup.coe_quaternionGroupTwoToSpecialLinear] using
    (quaternionGroupTwoToSpecialLinear g).det_coe

/-- The action of `quaternionGroupTwoRep` preserves the standard alternating form
`(x, y) ↦ x 0 * y 1 - x 1 * y 0` on `Fin 2 → ℂ`. -/
theorem _root_.QuaternionGroup.quaternionGroupTwoRep_area
    (g : QuaternionGroup 2) (x y : Fin 2 → ℂ) :
    quaternionGroupTwoRep g x 0 * quaternionGroupTwoRep g y 1 -
      quaternionGroupTwoRep g x 1 * quaternionGroupTwoRep g y 0 = x 0 * y 1 - x 1 * y 0 := by
  simp only [quaternionGroupTwoRep_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  rw [Matrix.mulVec_area_fin_two, QuaternionGroup.det_quaternionGroupTwoMatrix, one_mul]

/-- A matrix commuting with `ρ(i)` and `ρ(j)` is a scalar. -/
theorem exists_eq_smul_one_of_commute_quaternionGroupTwoMatrix {N : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : Commute N (quaternionGroupTwoMatrix (a 1)))
    (h₂ : Commute N (quaternionGroupTwoMatrix (xa 0))) :
    ∃ c : ℂ, N = c • 1 := by
  rw [quaternionGroupTwoMatrix_a_one, show !![I, 0; 0, -I] = diagonal ![I, -I] by
    simp [diagonal_fin_two]] at h₁
  rw [quaternionGroupTwoMatrix_xa_zero] at h₂
  -- `ρ(i)` is diagonal with distinct entries `√-1 ≠ -√-1`, so `N` is diagonal.
  have hI : I ≠ -I := by simp [eq_neg_iff_add_eq_zero, ← two_mul, I_ne_zero]
  have n01 : N 0 1 = 0 := apply_eq_zero_of_commute_diagonal (t := ![I, -I]) h₁.symm hI
  have n10 : N 1 0 = 0 := apply_eq_zero_of_commute_diagonal (t := ![I, -I]) h₁.symm hI.symm
  have s01 : N 0 0 = N 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h₂.eq 0) 1
  refine ⟨N 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [n01, n10, s01]

/-- **The commutant of `quaternionGroupTwoRep` is the scalars.** -/
theorem exists_eq_algebraMap_of_commute_quaternionGroupTwoRep (f : Module.End ℂ (Fin 2 → ℂ))
    (hf : ∀ g, Commute f (quaternionGroupTwoRep g)) :
    ∃ c : ℂ, f = algebraMap ℂ (Module.End ℂ (Fin 2 → ℂ)) c := by
  have hc (g : QuaternionGroup 2) :
      Commute (LinearMap.toMatrix' f) (quaternionGroupTwoMatrix g) := by
    rw [← toMatrix'_quaternionGroupTwoRep]
    exact (hf g).map (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := Fin 2))
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_quaternionGroupTwoMatrix (hc (a 1)) (hc (xa 0))
  refine ⟨c, LinearMap.toMatrix'.injective ?_⟩
  rw [hc, LinearMap.toMatrix'_algebraMap, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

/-- **The two-dimensional representation of `Q₈` is irreducible**: `-1 = a 2` is a commutator and
acts by `-1`, a primitive square root of unity. -/
instance isIrreducible_quaternionGroupTwoRep : quaternionGroupTwoRep.IsIrreducible := by
  have h := quaternionGroup_a_two_mul_mem_commutator (n := 2) 1
  rw [mul_one] at h
  refine Representation.isIrreducible_of_mem_commutator h (ζ := -1) ?_ ?_
  · rw [Module.finrank_fin_fun]
    exact IsPrimitiveRoot.neg_one 0 (by norm_num)
  · ext v i
    simp [quaternionGroupTwoRep_apply, quaternionGroupTwoMatrix_a_two]

/-- The character of `quaternionGroupTwoRep` is the trace of `quaternionGroupTwoMatrix`. -/
theorem character_quaternionGroupTwoRep_apply (g : QuaternionGroup 2) :
    quaternionGroupTwoRep.character g = (quaternionGroupTwoMatrix g).trace := by
  rw [Representation.character, ← toMatrix'_quaternionGroupTwoRep,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), LinearMap.toMatrix_eq_toMatrix']

/-- The trace of `ρ(g)` is `2` at `1`, `-2` at `-1 = a 2` and `0` elsewhere. -/
theorem trace_quaternionGroupTwoMatrix (g : QuaternionGroup 2) :
    (quaternionGroupTwoMatrix g).trace = if g = 1 then 2 else if g = a 2 then -2 else 0 := by
  rcases g with i | i
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    · rw [a_zero, map_one, ite_eq_left rfl, trace_one, Fintype.card_fin, Nat.cast_ofNat]
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), quaternionGroupTwoMatrix_a_one]
      simp [trace_fin_two]
    · rw [ite_eq_right (by decide), ite_eq_left rfl, quaternionGroupTwoMatrix_a_two, trace_neg,
        trace_one, Fintype.card_fin, Nat.cast_ofNat]
    · rw [ite_eq_right (by decide), ite_eq_right (by decide),
        show (a 3 : QuaternionGroup 2) = a 1 * a 2 by decide, map_mul,
        quaternionGroupTwoMatrix_a_one, quaternionGroupTwoMatrix_a_two]
      simp [trace_fin_two]
  · rw [ite_eq_right (by revert i; decide), ite_eq_right (by revert i; decide),
      quaternionGroupTwoMatrix_eq_toComplexMatrix, Quaternion.trace_toComplexMatrix]
    simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]

/-- **The character of `quaternionGroupTwoRep` is invariant under every automorphism of `Q₈`.** -/
@[simp]
theorem character_quaternionGroupTwoRep_mulAut_apply (τ : MulAut (QuaternionGroup 2))
    (g : QuaternionGroup 2) :
    quaternionGroupTwoRep.character (τ g) = quaternionGroupTwoRep.character g := by
  -- An automorphism fixes `-1 = a 2`, the only element of order `2`.
  have hτ : τ (a 2) = a 2 := orderOf_eq_two_quaternionGroup_iff.1 <| by
    rw [MulEquiv.orderOf_eq]
    exact orderOf_quaternionGroup_a_self
  have h' : τ g = a 2 ↔ g = a 2 := ⟨fun h ↦ τ.injective (h.trans hτ.symm), fun h ↦ h ▸ hτ⟩
  simp only [character_quaternionGroupTwoRep_apply, trace_quaternionGroupTwoMatrix,
    map_eq_one_iff _ τ.injective, h']

end TauCeti
