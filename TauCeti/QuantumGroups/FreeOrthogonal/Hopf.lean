/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.QuantumGroups.FreeOrthogonal.Presentation
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.TensorProduct

/-!
# The Hopf algebra structure of a free orthogonal quantum group

For every complex matrix `F`, the algebra `FreeOrthogonalAlgebra F` presented by the relations of
the free orthogonal quantum group `O_F^+` is a bialgebra with the matrix coproduct and counit of
its fundamental matrix `u` and of the conjugate matrix `ū`,

`Δ(u_ij) = ∑_k u_ik ⊗ u_kj`, `Δ(ū_ij) = ∑_k ū_ik ⊗ ū_kj`, `ε(u_ij) = ε(ū_ij) = δ_ij`.

The coproduct is well defined because the matrices `u ⊗ 1` and `1 ⊗ u` of the two tensor legs,
with their conjugates, satisfy the defining relations, the entries of the two legs commute, and
the product of such pairs satisfies the relations again
(`TauCeti.FreeOrthogonalAlgebra.IsGeneratorPair.mul`). The counit exists for every `F`, so
`FreeOrthogonalAlgebra F` is never the zero algebra.

For invertible `F` it is a Hopf algebra. The antipode inverts the two matrices of generators:
`S(u) = ūᵀ`, the two-sided inverse of `u`, and `S(ū) = F⁻¹ ūᵀ F`, the inverse of `ū = F⁻¹ u F`. In
entries, `S(u_ij) = ū_ji` and `S(ū_ij) = (F⁻¹ ūᵀ F)_ij`. No star structure is used here: `ūᵀ`
becomes the adjoint of `u` only under the star structure of
`TauCeti.QuantumGroups.FreeOrthogonal.Star`, which needs `F * F.map star` to be scalar as well.

## Main definitions

* `TauCeti.FreeOrthogonalAlgebra.instBialgebra`: for every `F`, the matrix bialgebra structure.
* `TauCeti.FreeOrthogonalAlgebra.instHopfAlgebra`: for invertible `F`, the Hopf algebra
  structure.

## Main results

* `TauCeti.FreeOrthogonalAlgebra.comul_fundamentalMatrix`,
  `TauCeti.FreeOrthogonalAlgebra.comul_conjFundamentalMatrix`: the matrix coproduct, stated for
  whole matrices in `TauCeti.FreeOrthogonalAlgebra.map_comulAlgHom_fundamentalMatrix` and
  `TauCeti.FreeOrthogonalAlgebra.map_comulAlgHom_conjFundamentalMatrix`.
* `TauCeti.FreeOrthogonalAlgebra.counit_fundamentalMatrix`,
  `TauCeti.FreeOrthogonalAlgebra.counit_conjFundamentalMatrix`: the counit is `δ_ij`, stated for
  whole matrices in `TauCeti.FreeOrthogonalAlgebra.map_counitAlgHom_fundamentalMatrix` and
  `TauCeti.FreeOrthogonalAlgebra.map_counitAlgHom_conjFundamentalMatrix`.
* `TauCeti.FreeOrthogonalAlgebra.antipode_fundamentalMatrix`,
  `TauCeti.FreeOrthogonalAlgebra.antipode_conjFundamentalMatrix`: the antipode on generators.
* `TauCeti.FreeOrthogonalAlgebra.instNontrivial`: for every `F`, the algebra is nonzero.

## References

* S. Wang and A. Van Daele, *Universal quantum groups*, Internat. J. Math. 7 (1996), 255–263.
* T. Banica, *Théorie des représentations du groupe quantique compact libre O(n)*,
  C. R. Acad. Sci. Paris Sér. I Math. 322 (1996), 241–244.
* The matrix coproduct and counit, defined through the universal property by the product of the
  two tensor legs and by the identity matrix, and the verification of the bialgebra axioms on the
  generators follow `TauCeti.QuantizedCoordinateAlgebra.comul`,
  `TauCeti.QuantizedCoordinateAlgebra.counit` and
  `TauCeti.QuantizedCoordinateAlgebra.instBialgebra`.
-/

public section

open Matrix
open scoped TensorProduct

namespace TauCeti.FreeOrthogonalAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] (F : Matrix n n ℂ)

/-! ### The bialgebra structure -/

private theorem isGeneratorPair_comul : IsGeneratorPair F
    ((fundamentalMatrix F).map
        (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (B := FreeOrthogonalAlgebra F)) *
      (fundamentalMatrix F).map
        (Algebra.TensorProduct.includeRight (R := ℂ) (A := FreeOrthogonalAlgebra F)))
    ((conjFundamentalMatrix F).map
        (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (B := FreeOrthogonalAlgebra F)) *
      (conjFundamentalMatrix F).map
        (Algebra.TensorProduct.includeRight (R := ℂ) (A := FreeOrthogonalAlgebra F))) :=
  ((isGeneratorPair F).map Algebra.TensorProduct.includeLeft).mul
    ((isGeneratorPair F).map Algebra.TensorProduct.includeRight)
    -- The entries `x ⊗ 1` of the left leg commute with the entries `1 ⊗ y` of the right leg.
    fun _ _ _ ↦ (Commute.one_right _).tmul (Commute.one_left _)

/-- The matrix coproduct, `Δ(u_ij) = ∑_k u_ik ⊗ u_kj` and `Δ(ū_ij) = ∑_k ū_ik ⊗ ū_kj`. -/
def comul : FreeOrthogonalAlgebra F →ₐ[ℂ] FreeOrthogonalAlgebra F ⊗[ℂ] FreeOrthogonalAlgebra F :=
  lift (isGeneratorPair_comul F)

@[local simp] private theorem comul_fundamentalMatrixAux (i j : n) :
    comul F (fundamentalMatrix F i j) =
      ∑ k, fundamentalMatrix F i k ⊗ₜ[ℂ] fundamentalMatrix F k j := by
  rw [comul, lift_fundamentalMatrix_apply, map_includeLeft_mul_map_includeRight_apply]

@[local simp] private theorem comul_conjFundamentalMatrixAux (i j : n) :
    comul F (conjFundamentalMatrix F i j) =
      ∑ k, conjFundamentalMatrix F i k ⊗ₜ[ℂ] conjFundamentalMatrix F k j := by
  rw [comul, lift_conjFundamentalMatrix_apply, map_includeLeft_mul_map_includeRight_apply]

/-- The counit, `ε(u_ij) = ε(ū_ij) = δ_ij`. -/
def counit : FreeOrthogonalAlgebra F →ₐ[ℂ] ℂ := lift isGeneratorPair_one

@[local simp] private theorem counit_fundamentalMatrixAux (i j : n) :
    counit F (fundamentalMatrix F i j) = (1 : Matrix n n ℂ) i j := by
  rw [counit, lift_fundamentalMatrix_apply]

@[local simp] private theorem counit_conjFundamentalMatrixAux (i j : n) :
    counit F (conjFundamentalMatrix F i j) = (1 : Matrix n n ℂ) i j := by
  rw [counit, lift_conjFundamentalMatrix_apply]

/-- For every `F`, the bialgebra structure of `FreeOrthogonalAlgebra F`, with the matrix coproduct
and counit of `u` and `ū`. -/
noncomputable instance instBialgebra : Bialgebra ℂ (FreeOrthogonalAlgebra F) :=
  Bialgebra.ofAlgHom (comul F) (counit F)
    (by
      ext i j <;>
        simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
          comul_fundamentalMatrixAux, comul_conjFundamentalMatrixAux, map_sum,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, TensorProduct.sum_tmul,
          TensorProduct.tmul_sum, Algebra.TensorProduct.assoc_tmul] <;>
        exact Finset.sum_comm)
    (by ext i j <;> simp [Matrix.one_apply, TensorProduct.ite_tmul])
    (by ext i j <;> simp [Matrix.one_apply, TensorProduct.tmul_ite])

/-- The coproduct of the fundamental matrix: `Δ(u_ij) = ∑_k u_ik ⊗ u_kj`. -/
@[simp]
theorem comul_fundamentalMatrix (i j : n) :
    Coalgebra.comul (R := ℂ) (fundamentalMatrix F i j) =
      ∑ k, fundamentalMatrix F i k ⊗ₜ[ℂ] fundamentalMatrix F k j :=
  comul_fundamentalMatrixAux F i j

/-- The coproduct of the conjugate fundamental matrix: `Δ(ū_ij) = ∑_k ū_ik ⊗ ū_kj`. -/
@[simp]
theorem comul_conjFundamentalMatrix (i j : n) :
    Coalgebra.comul (R := ℂ) (conjFundamentalMatrix F i j) =
      ∑ k, conjFundamentalMatrix F i k ⊗ₜ[ℂ] conjFundamentalMatrix F k j :=
  comul_conjFundamentalMatrixAux F i j

/-- The counit of the fundamental matrix: `ε(u_ij) = δ_ij`. -/
@[simp]
theorem counit_fundamentalMatrix (i j : n) :
    Coalgebra.counit (R := ℂ) (fundamentalMatrix F i j) = (1 : Matrix n n ℂ) i j :=
  counit_fundamentalMatrixAux F i j

/-- The counit of the conjugate fundamental matrix: `ε(ū_ij) = δ_ij`. -/
@[simp]
theorem counit_conjFundamentalMatrix (i j : n) :
    Coalgebra.counit (R := ℂ) (conjFundamentalMatrix F i j) = (1 : Matrix n n ℂ) i j :=
  counit_conjFundamentalMatrixAux F i j

/-- The coproduct sends the fundamental matrix to the product of its two tensor inclusions:
`Δ(u) = (u ⊗ 1)(1 ⊗ u)`. -/
@[simp]
theorem map_comulAlgHom_fundamentalMatrix :
    (fundamentalMatrix F).map (Bialgebra.comulAlgHom ℂ (FreeOrthogonalAlgebra F)) =
      (fundamentalMatrix F).map (Algebra.TensorProduct.includeLeft (S := ℂ)) *
        (fundamentalMatrix F).map Algebra.TensorProduct.includeRight :=
  (Comodule.map_comul_iff ℂ _).2 (comul_fundamentalMatrix F)

/-- The coproduct sends the conjugate fundamental matrix to the product of its two tensor
inclusions: `Δ(ū) = (ū ⊗ 1)(1 ⊗ ū)`. -/
@[simp]
theorem map_comulAlgHom_conjFundamentalMatrix :
    (conjFundamentalMatrix F).map (Bialgebra.comulAlgHom ℂ (FreeOrthogonalAlgebra F)) =
      (conjFundamentalMatrix F).map (Algebra.TensorProduct.includeLeft (S := ℂ)) *
        (conjFundamentalMatrix F).map Algebra.TensorProduct.includeRight :=
  (Comodule.map_comul_iff ℂ _).2 (comul_conjFundamentalMatrix F)

/-- The counit sends the fundamental matrix to the identity matrix. -/
@[simp]
theorem map_counitAlgHom_fundamentalMatrix :
    (fundamentalMatrix F).map (Bialgebra.counitAlgHom ℂ (FreeOrthogonalAlgebra F)) = 1 :=
  (Comodule.map_counit_iff ℂ _).2 fun i j ↦ by rw [counit_fundamentalMatrix, Matrix.one_apply]

/-- The counit sends the conjugate fundamental matrix to the identity matrix. -/
@[simp]
theorem map_counitAlgHom_conjFundamentalMatrix :
    (conjFundamentalMatrix F).map (Bialgebra.counitAlgHom ℂ (FreeOrthogonalAlgebra F)) = 1 :=
  (Comodule.map_counit_iff ℂ _).2 fun i j ↦ by rw [counit_conjFundamentalMatrix, Matrix.one_apply]

/-- The constructed coproduct agrees with the native coalgebra operation. -/
@[simp] theorem comul_apply (x : FreeOrthogonalAlgebra F) : comul F x = Coalgebra.comul x := (rfl)

/-- The constructed counit agrees with the native coalgebra operation. -/
@[simp] theorem counit_apply (x : FreeOrthogonalAlgebra F) : counit F x = Coalgebra.counit x :=
  (rfl)

/-- For every `F`, the algebra `FreeOrthogonalAlgebra F` is nonzero: its counit is a unital algebra
map to `ℂ`. -/
instance instNontrivial : Nontrivial (FreeOrthogonalAlgebra F) :=
  (counit F).toRingHom.domain_nontrivial

/-! ### The antipode -/

section Antipode

variable [Invertible F]

/-- The inverse `F⁻¹ ūᵀ F` of the conjugate fundamental matrix `ū = F⁻¹ u F`, the image of `ū`
under the antipode. -/
noncomputable def conjAntipodeMatrix : Matrix n n (FreeOrthogonalAlgebra F) :=
  (⅟F).map (algebraMap ℂ _) * (conjFundamentalMatrix F)ᵀ * F.map (algebraMap ℂ _)

/-- The matrix `conjAntipodeMatrix F` is `F⁻¹ ūᵀ F`. -/
theorem conjAntipodeMatrix_def :
    conjAntipodeMatrix F =
      (⅟F).map (algebraMap ℂ _) * (conjFundamentalMatrix F)ᵀ * F.map (algebraMap ℂ _) := (rfl)

/-- `F⁻¹ ūᵀ F` is a left inverse of `ū`. -/
theorem conjAntipodeMatrix_mul_conjFundamentalMatrix :
    conjAntipodeMatrix F * conjFundamentalMatrix F = 1 := by
  rw [conjAntipodeMatrix, Matrix.mul_assoc, ← (isGeneratorPair F).mul_map_algebraMap,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (fundamentalMatrix F),
    transpose_mul_fundamentalMatrix, Matrix.mul_one,
    Matrix.map_mul_map_eq_one _ _ (invOf_mul_self F)]

/-- `F⁻¹ ūᵀ F` is a right inverse of `ū`. -/
theorem conjFundamentalMatrix_mul_conjAntipodeMatrix :
    conjFundamentalMatrix F * conjAntipodeMatrix F = 1 := by
  rw [conjAntipodeMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (isGeneratorPair F).mul_map_invOf, Matrix.mul_assoc _ (fundamentalMatrix F),
    fundamentalMatrix_mul_transpose, Matrix.mul_one,
    Matrix.map_mul_map_eq_one _ _ (invOf_mul_self F)]

/-- The images of `u` and `ū` under the antipode, transposed into the opposite algebra, satisfy the
defining relations. -/
private theorem isGeneratorPair_antipode : IsGeneratorPair F
    ((conjFundamentalMatrix F)ᵀ.map MulOpposite.op) ((conjAntipodeMatrix F).map MulOpposite.op)
    where
  mul_transpose := by
    rw [← transpose_map, ← transpose_mul_map_op, conjAntipodeMatrix_mul_conjFundamentalMatrix,
      transpose_one, Matrix.map_one _ rfl rfl]
  transpose_mul := by
    rw [← transpose_map, ← transpose_mul_map_op, conjFundamentalMatrix_mul_conjAntipodeMatrix,
      transpose_one, Matrix.map_one _ rfl rfl]
  mul_map_algebraMap := by
    -- Applying `op` entrywise to `F⁻¹ ūᵀ F` only changes the middle factor: `op` is `ℂ`-linear
    -- and the entries of `F⁻¹` and `F` are scalars.
    have h := Matrix.map_map_algebraMap_mul_mul_map_algebraMap (MulOpposite.opLinearEquiv ℂ) (⅟F)
      (conjFundamentalMatrix F)ᵀ F
    rw [MulOpposite.coe_opLinearEquiv] at h
    rw [conjAntipodeMatrix, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.map_mul_map_eq_one _ _ (mul_invOf_self F), Matrix.one_mul]

/-- The antipode `S(u) = ūᵀ`, `S(ū) = F⁻¹ ūᵀ F`, as an algebra map into the opposite algebra. -/
noncomputable def antipodeOp : FreeOrthogonalAlgebra F →ₐ[ℂ] (FreeOrthogonalAlgebra F)ᵐᵒᵖ :=
  lift (isGeneratorPair_antipode F)

@[local simp] private theorem antipodeOp_fundamentalMatrixAux (i j : n) :
    antipodeOp F (fundamentalMatrix F i j) = MulOpposite.op (conjFundamentalMatrix F j i) := by
  rw [antipodeOp, lift_fundamentalMatrix_apply, map_apply, transpose_apply]

@[local simp] private theorem antipodeOp_conjFundamentalMatrixAux (i j : n) :
    antipodeOp F (conjFundamentalMatrix F i j) = MulOpposite.op (conjAntipodeMatrix F i j) := by
  rw [antipodeOp, lift_conjFundamentalMatrix_apply, map_apply]

/-- For invertible `F`, the Hopf algebra structure of `FreeOrthogonalAlgebra F`, whose antipode
inverts the matrices of generators: `S(u) = ūᵀ` and `S(ū) = F⁻¹ ūᵀ F`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra ℂ (FreeOrthogonalAlgebra F) :=
  -- Mathlib's constructor extends the antipode identities from the generators.
  HopfAlgebra.ofAntipodeOfAdjoin (antipodeOp F) (adjoin_range_generator F)
    (by
      rintro _ ⟨g, rfl⟩
      cases g with
      | entry i j =>
        have := congrFun (congrFun (transpose_mul_fundamentalMatrix F) i) j
        simp only [Matrix.mul_apply, transpose_apply] at this
        simpa [Matrix.one_apply, apply_ite] using this
      | conjEntry i j =>
        have := congrFun (congrFun (conjAntipodeMatrix_mul_conjFundamentalMatrix F) i) j
        simp only [Matrix.mul_apply] at this
        simpa [Matrix.one_apply, apply_ite] using this)
    (by
      rintro _ ⟨g, rfl⟩
      cases g with
      | entry i j =>
        have := congrFun (congrFun (fundamentalMatrix_mul_transpose F) i) j
        simp only [Matrix.mul_apply, transpose_apply] at this
        simpa [Matrix.one_apply, apply_ite] using this
      | conjEntry i j =>
        have := congrFun (congrFun (conjFundamentalMatrix_mul_conjAntipodeMatrix F) i) j
        simp only [Matrix.mul_apply] at this
        simpa [Matrix.one_apply, apply_ite] using this)

/-- The antipode takes the fundamental matrix to its two-sided inverse `ūᵀ`: `S(u_ij) = ū_ji`.
Under the star structure of `TauCeti.QuantumGroups.FreeOrthogonal.Star` this inverse is the adjoint
of `u`. -/
@[simp]
theorem antipode_fundamentalMatrix (i j : n) :
    HopfAlgebra.antipode ℂ (fundamentalMatrix F i j) = conjFundamentalMatrix F j i := by
  simp [HopfAlgebra.antipode]

/-- The antipode on the conjugate fundamental matrix is its inverse:
`S(ū_ij) = (F⁻¹ ūᵀ F)_ij`. -/
@[simp]
theorem antipode_conjFundamentalMatrix (i j : n) :
    HopfAlgebra.antipode ℂ (conjFundamentalMatrix F i j) = conjAntipodeMatrix F i j := by
  simp [HopfAlgebra.antipode]

/-- The opposite-valued antipode agrees with the native linear antipode. -/
@[simp] theorem antipodeOp_apply (x : FreeOrthogonalAlgebra F) :
    antipodeOp F x = MulOpposite.op (HopfAlgebra.antipode ℂ x) := (rfl)

end Antipode

end TauCeti.FreeOrthogonalAlgebra
