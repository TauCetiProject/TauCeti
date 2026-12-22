/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.QuantumGroups.FreeOrthogonal.Presentation
import TauCeti.Data.Matrix.Mul

/-!
# The Hopf algebra structure of a free orthogonal quantum group

The coordinate algebra `FreeOrthogonalAlgebra F` of the free orthogonal quantum group `O_F^+` is
a bialgebra with the matrix coproduct and counit of its fundamental matrix `u` and of the
conjugate matrix `ū`,

`Δ(u_ij) = ∑_k u_ik ⊗ u_kj`, `Δ(ū_ij) = ∑_k ū_ik ⊗ ū_kj`, `ε(u_ij) = ε(ū_ij) = δ_ij`.

The coproduct is well defined because the matrices `u ⊗ 1` and `1 ⊗ u` of the two tensor legs,
with their conjugates, satisfy the defining relations, the entries of the two legs commute, and
the product of such pairs satisfies the relations again
(`TauCeti.FreeOrthogonalAlgebra.IsGeneratorPair.mul`). The counit exists for every `F`, so
`FreeOrthogonalAlgebra F` is never the zero algebra.

For invertible `F` it is a Hopf algebra. The antipode inverts the two matrices of generators:
`S(u) = ūᵀ`, the adjoint of `u`, and `S(ū) = F⁻¹ ūᵀ F`, the inverse of `ū = F⁻¹ u F`. In entries,
`S(u_ij) = ū_ji` and `S(ū_ij) = (F⁻¹ ūᵀ F)_ij`.

## Main definitions

* `TauCeti.FreeOrthogonalAlgebra.instBialgebra`: the matrix bialgebra structure.
* `TauCeti.FreeOrthogonalAlgebra.instHopfAlgebra`: for invertible `F`, the Hopf algebra
  structure.

## Main results

* `TauCeti.FreeOrthogonalAlgebra.comul_fundamentalMatrix`,
  `TauCeti.FreeOrthogonalAlgebra.comul_conjFundamentalMatrix`: the matrix coproduct.
* `TauCeti.FreeOrthogonalAlgebra.counit_fundamentalMatrix`,
  `TauCeti.FreeOrthogonalAlgebra.counit_conjFundamentalMatrix`: the counit is `δ_ij`.
* `TauCeti.FreeOrthogonalAlgebra.antipode_fundamentalMatrix`,
  `TauCeti.FreeOrthogonalAlgebra.antipode_conjFundamentalMatrix`: the antipode on generators.
* `TauCeti.FreeOrthogonalAlgebra.instNontrivial`: the algebra is nonzero.

## References

* S. Wang and A. Van Daele, *Universal quantum groups*, Internat. J. Math. 7 (1996), 255–263.
* T. Banica, *Théorie des représentations du groupe quantique compact libre O(n)*,
  C. R. Acad. Sci. Paris Sér. I Math. 322 (1996), 241–244.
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
    fun _ _ _ _ ↦ (Commute.one_right _).tmul (Commute.one_left _)

/-- The matrix coproduct, `Δ(u_ij) = ∑_k u_ik ⊗ u_kj` and `Δ(ū_ij) = ∑_k ū_ik ⊗ ū_kj`. -/
def comul : FreeOrthogonalAlgebra F →ₐ[ℂ] FreeOrthogonalAlgebra F ⊗[ℂ] FreeOrthogonalAlgebra F :=
  lift (isGeneratorPair_comul F)

omit [DecidableEq n] in
/-- The product of the two tensor legs of a matrix, entrywise. -/
private theorem map_includeLeft_mul_map_includeRight_apply {A : Type*} [Ring A] [Algebra ℂ A]
    (M : Matrix n n A) (i j : n) :
    (M.map (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (B := A)) *
        M.map (Algebra.TensorProduct.includeRight (R := ℂ) (A := A))) i j =
      ∑ k, M i k ⊗ₜ[ℂ] M k j := by
  simp only [Matrix.mul_apply, map_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]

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

/-- The bialgebra structure of `O_F^+`, with the matrix coproduct and counit of `u` and `ū`. -/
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

/-- The constructed coproduct agrees with the native coalgebra operation. -/
@[simp] theorem comul_apply (x : FreeOrthogonalAlgebra F) : comul F x = Coalgebra.comul x := (rfl)

/-- The constructed counit agrees with the native coalgebra operation. -/
@[simp] theorem counit_apply (x : FreeOrthogonalAlgebra F) : counit F x = Coalgebra.counit x :=
  (rfl)

/-- The coordinate algebra of `O_F^+` is nonzero: its counit is a unital algebra map to `ℂ`. -/
instance instNontrivial : Nontrivial (FreeOrthogonalAlgebra F) :=
  (counit F).toRingHom.domain_nontrivial

/-! ### The antipode -/

section Antipode

variable [Invertible F]

/-- The inverse `F⁻¹ ūᵀ F` of the conjugate fundamental matrix `ū = F⁻¹ u F`, the image of `ū`
under the antipode. -/
noncomputable def conjAntipodeMatrix : Matrix n n (FreeOrthogonalAlgebra F) :=
  (⅟F).map (algebraMap ℂ _) * (conjFundamentalMatrix F)ᵀ * F.map (algebraMap ℂ _)

/-- `F⁻¹ ūᵀ F` is a left inverse of `ū`. -/
theorem conjAntipodeMatrix_mul_conjFundamentalMatrix :
    conjAntipodeMatrix F * conjFundamentalMatrix F = 1 := by
  rw [conjAntipodeMatrix, Matrix.mul_assoc, ← (isGeneratorPair F).mul_map_algebraMap,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (fundamentalMatrix F),
    transpose_mul_fundamentalMatrix, Matrix.mul_one, ← Matrix.map_mul, invOf_mul_self,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- `F⁻¹ ūᵀ F` is a right inverse of `ū`. -/
theorem conjFundamentalMatrix_mul_conjAntipodeMatrix :
    conjFundamentalMatrix F * conjAntipodeMatrix F = 1 := by
  rw [conjAntipodeMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (isGeneratorPair F).mul_map_invOf, Matrix.mul_assoc _ (fundamentalMatrix F),
    fundamentalMatrix_mul_transpose, Matrix.mul_one, ← Matrix.map_mul, invOf_mul_self,
    Matrix.map_one _ (map_zero _) (map_one _)]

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
    have hF : F.map (algebraMap ℂ (FreeOrthogonalAlgebra F)ᵐᵒᵖ) =
        (Fᵀ.map (algebraMap ℂ (FreeOrthogonalAlgebra F)))ᵀ.map MulOpposite.op := by
      ext i j
      simp [MulOpposite.algebraMap_apply]
    have hc : ∀ (M : Matrix n n (FreeOrthogonalAlgebra F)) (P : Matrix n n ℂ) (i j k l : n),
        Commute (M i j) (P.map (algebraMap ℂ _) k l) :=
      fun M P i j k l ↦ (Algebra.commutes (P k l) (M i j)).symm
    have key : Fᵀ.map (algebraMap ℂ _) * conjFundamentalMatrix F =
        (conjAntipodeMatrix F)ᵀ * Fᵀ.map (algebraMap ℂ _) := by
      apply transpose_injective
      rw [transpose_mul_of_commute fun i j k ↦ (hc _ Fᵀ j k i j).symm,
        transpose_mul_of_commute fun i j k ↦ hc _ Fᵀ i j j k, ← transpose_map, transpose_transpose,
        transpose_transpose, conjAntipodeMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.map_mul, mul_invOf_self, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.one_mul]
    calc (conjFundamentalMatrix F)ᵀ.map MulOpposite.op *
          F.map (algebraMap ℂ (FreeOrthogonalAlgebra F)ᵐᵒᵖ)
        = (Fᵀ.map (algebraMap ℂ _) * conjFundamentalMatrix F)ᵀ.map MulOpposite.op := by
          rw [hF, transpose_mul_map_op]
      _ = ((conjAntipodeMatrix F)ᵀ * Fᵀ.map (algebraMap ℂ _))ᵀ.map MulOpposite.op := by rw [key]
      _ = F.map (algebraMap ℂ (FreeOrthogonalAlgebra F)ᵐᵒᵖ) *
          (conjAntipodeMatrix F).map MulOpposite.op := by
          rw [hF, transpose_mul_map_op, transpose_transpose]

/-- The antipode `S(u) = ūᵀ`, `S(ū) = F⁻¹ ūᵀ F`, as an algebra map into the opposite algebra. -/
noncomputable def antipodeOp : FreeOrthogonalAlgebra F →ₐ[ℂ] (FreeOrthogonalAlgebra F)ᵐᵒᵖ :=
  lift (isGeneratorPair_antipode F)

@[local simp] private theorem antipodeOp_fundamentalMatrixAux (i j : n) :
    antipodeOp F (fundamentalMatrix F i j) = MulOpposite.op (conjFundamentalMatrix F j i) := by
  rw [antipodeOp, lift_fundamentalMatrix_apply, map_apply, transpose_apply]

@[local simp] private theorem antipodeOp_conjFundamentalMatrixAux (i j : n) :
    antipodeOp F (conjFundamentalMatrix F i j) = MulOpposite.op (conjAntipodeMatrix F i j) := by
  rw [antipodeOp, lift_conjFundamentalMatrix_apply, map_apply]

/-- For invertible `F`, the Hopf algebra structure of `O_F^+`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra ℂ (FreeOrthogonalAlgebra F) :=
  -- Mathlib's constructor extends the antipode identities from the generators.
  HopfAlgebra.ofAntipodeOfAdjoin (antipodeOp F) (adjoin_range_generator F)
    (by
      rintro _ ⟨g, rfl⟩
      cases g with
      | entry i j =>
        have := congrFun (congrFun (transpose_mul_fundamentalMatrix F) i) j
        simp only [Matrix.mul_apply, transpose_apply] at this
        simpa [← fundamentalMatrix_apply, Matrix.one_apply, apply_ite] using this
      | conjEntry i j =>
        have := congrFun (congrFun (conjAntipodeMatrix_mul_conjFundamentalMatrix F) i) j
        simp only [Matrix.mul_apply] at this
        simpa [← conjFundamentalMatrix_apply, Matrix.one_apply, apply_ite] using this)
    (by
      rintro _ ⟨g, rfl⟩
      cases g with
      | entry i j =>
        have := congrFun (congrFun (fundamentalMatrix_mul_transpose F) i) j
        simp only [Matrix.mul_apply, transpose_apply] at this
        simpa [← fundamentalMatrix_apply, Matrix.one_apply, apply_ite] using this
      | conjEntry i j =>
        have := congrFun (congrFun (conjFundamentalMatrix_mul_conjAntipodeMatrix F) i) j
        simp only [Matrix.mul_apply] at this
        simpa [← conjFundamentalMatrix_apply, Matrix.one_apply, apply_ite] using this)

/-- The antipode on the fundamental matrix is its adjoint: `S(u_ij) = ū_ji`. -/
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
