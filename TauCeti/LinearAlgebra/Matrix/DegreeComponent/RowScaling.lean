/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.Data.Matrix.Mul
public import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Weighted rows and differences of triangular matrices

A function on the row degrees gives the diagonal scaling in a graded matrix model.
The weights can be Laurent monomials or powers of a coordinate. On a given degree gap,
the twisted difference of two triangular actions depends only on the two diagonal blocks
when the argument vanishes below that gap.
-/

public noncomputable section

namespace RingHom

open Matrix

variable {ι κ R S : Type*} [Semiring R] [Semiring S]

/-- Apply the coefficient homomorphism and multiply each row on the left by its weight. -/
def scaleRowsByWeight (f : R →+* S) (w : ℤ → S) (μ : ι → ℤ) (C : Matrix ι κ R) :
    Matrix ι κ S := Matrix.of fun i j ↦ w (μ i) * f (C i j)

@[simp] theorem scaleRowsByWeight_apply (f : R →+* S) (w : ℤ → S) (μ : ι → ℤ)
    (C : Matrix ι κ R) (i : ι) (j : κ) :
    scaleRowsByWeight f w μ C i j = w (μ i) * f (C i j) := (rfl)

theorem _root_.Matrix.BlockTriangular.scaleRowsByWeight {μ : ι → ℤ} {C : Matrix ι ι R}
    (h : C.BlockTriangular μ) (f : R →+* S) (w : ℤ → S) :
    (RingHom.scaleRowsByWeight f w μ C).BlockTriangular μ := fun _ _ hij ↦ by
  simp [h hij]

theorem scaleRowsByWeight_eq_diagonal_mul [Fintype ι] [DecidableEq ι]
    (f : R →+* S) (w : ℤ → S) (μ : ι → ℤ) (C : Matrix ι κ R) :
    scaleRowsByWeight f w μ C = diagonal (w ∘ μ) * C.map f := by
  ext i j
  simp [diagonal_mul]

theorem isUnit_scaleRowsByWeight [Fintype ι] [DecidableEq ι] (f : R →+* S)
    (w : ℤ → S) (μ : ι → ℤ) (C : GL ι R) (hw : ∀ i, IsUnit (w (μ i))) :
    IsUnit (scaleRowsByWeight f w μ C.val) := by
  rw [scaleRowsByWeight_eq_diagonal_mul]
  exact (TauCeti.isUnit_diagonal_iff.mpr (Pi.isUnit_iff.mpr hw)).mul
    (C.isUnit.map (RingHom.mapMatrix f))

theorem toSquareBlock_eq_smul_of_eq_scaleRowsByWeight (f : R →+* S) (w : ℤ → S)
    {μ : ι → ℤ} {C : Matrix ι ι R} {A : Matrix ι ι S} (m : ℤ)
    (h : ∀ i j, μ i = μ j → A i j = scaleRowsByWeight f w μ C i j) :
    A.toSquareBlock μ m = w m • (C.toSquareBlock μ m).map f := by
  ext i j
  change A i j = w m * f (C i j)
  rw [h _ _ (i.property.trans j.property.symm), scaleRowsByWeight_apply, i.property]

theorem map_scaleRowsByWeight {T : Type*} [Semiring T] (f : R →+* S) (g : S →+* T)
    (w : ℤ → S) (μ : ι → ℤ) (C : Matrix ι κ R) :
    (scaleRowsByWeight f w μ C).map g = scaleRowsByWeight (g.comp f) (g ∘ w) μ C := by
  ext i j
  simp

section BlockDiagonal

variable {L : Type*} [CommSemiring L]

/-- Multiplication on both sides by block diagonal matrices transports prescribed weighted
diagonal blocks. The two matrices need not be inverses. -/
theorem map_mul_mul_map_apply_eq_scaleRowsByWeight [Fintype ι] (f : R →+* L) (w : ℤ → L)
    {μ : ι → ℤ} {D E C : Matrix ι ι R} {A : Matrix ι ι L}
    (hD : ∀ i j, μ i ≠ μ j → D i j = 0) (hE : ∀ i j, μ i ≠ μ j → E i j = 0)
    (hA : ∀ i j, μ i = μ j → A i j = scaleRowsByWeight f w μ C i j)
    (i j : ι) (h : μ i = μ j) :
    (D.map f * A * E.map f) i j = scaleRowsByWeight f w μ (D * C * E) i j := by
  have hoff {B : Matrix ι ι R} (hb : ∀ i j, μ i ≠ μ j → B i j = 0)
      (a b : ι) (hne : μ a ≠ μ b) : B.map f a b = 0 := by
    rw [map_apply, hb a b hne, map_zero]
  have he := toSquareBlock_mul_mul_of_blockDiagonal (μ i) _ A _ (hoff hD) (hoff hE)
  have hc := toSquareBlock_mul_mul_of_blockDiagonal (μ i) D C E hD hE
  rw [toSquareBlock_eq_smul_of_eq_scaleRowsByWeight _ _ _ hA, Matrix.mul_smul, Matrix.smul_mul,
    map_toSquareBlock, map_toSquareBlock, ← Matrix.map_mul, ← Matrix.map_mul, ← hc] at he
  exact congrFun (congrFun he ⟨i, rfl⟩) ⟨j, h.symm⟩

end BlockDiagonal

end RingHom

namespace LinearMap

open Matrix

section Difference

variable {K L α β : Type*} [CommSemiring K] [Ring L] [Algebra K L]

/-- Twisted right multiplication minus left multiplication by the two weighted blocks. -/
def weightedBlockDiff [Fintype α] [Fintype β] (ρ : L →ₗ[K] L) (w : ℤ → L)
    (m n : ℤ) (A : Matrix α α K) (B : Matrix β β K) : Matrix α β L →ₗ[K] Matrix α β L :=
  (mulRightLinearMap α K (w n • B.map (algebraMap K L))).comp ρ.mapMatrix -
    mulLeftLinearMap β K (w m • A.map (algebraMap K L))

@[simp] theorem weightedBlockDiff_apply [Fintype α] [Fintype β] (ρ : L →ₗ[K] L) (w : ℤ → L)
    (m n : ℤ) (A : Matrix α α K) (B : Matrix β β K) (X : Matrix α β L) :
    weightedBlockDiff ρ w m n A B X =
      ρ.mapMatrix X * (w n • B.map (algebraMap K L)) -
        (w m • A.map (algebraMap K L)) * X := (rfl)


end Difference

end LinearMap

namespace Matrix

theorem toBlock_map_mul_sub_mul {ι κ L : Type*} [NonUnitalNonAssocSemiring L] [Sub L]
    [Fintype ι] [Fintype κ] (ρ : L → L) (hρ : ρ 0 = 0) {μ : ι → ℤ} {ν : κ → ℤ}
    (m n : ℤ) {A : Matrix ι ι L} {B : Matrix κ κ L} {D : Matrix κ ι L}
    (hA : A.BlockTriangular μ) (hB : B.BlockTriangular ν)
    (hD : ∀ i j, μ j - ν i < n - m → D i j = 0) :
    (D.map ρ * A - B * D).toBlock (fun i ↦ ν i = m) (fun j ↦ μ j = n) =
      (D.toBlock (fun i ↦ ν i = m) (fun j ↦ μ j = n)).map ρ * A.toSquareBlock μ n -
        B.toSquareBlock ν m * D.toBlock (fun i ↦ ν i = m) (fun j ↦ μ j = n) := by
  simp only [Matrix.toBlock_def, Matrix.submatrix_sub, Pi.sub_apply]
  simp only [← Matrix.toBlock_def]
  rw [hA.toBlock_map_mul_of_left_support ρ hρ m n hD,
    hB.toBlock_mul_of_right_support m n hD]

/-- Diagonal block projection commutes with multiplication on both sides by matrices
supported on the diagonal blocks. -/
theorem blockDiagonalPart_mul_mul_of_blockDiagonal {ι S α : Type*} [Fintype ι] [Semiring S]
    [DecidableEq α] {μ : ι → α} {D E : Matrix ι ι S} (A : Matrix ι ι S)
    (hD : ∀ i j, μ i ≠ μ j → D i j = 0) (hE : ∀ i j, μ i ≠ μ j → E i j = 0) :
    (D * A * E).blockDiagonalPart μ = D * A.blockDiagonalPart μ * E := by
  ext i j
  simp only [blockDiagonalPart_apply, Matrix.mul_apply]
  split_ifs with h
  · apply Finset.sum_congr rfl
    intro k _
    by_cases hkj : μ k = μ j
    · congr 1
      apply Finset.sum_congr rfl
      intro l _
      by_cases hil : μ i = μ l
      · rw [ite_eq_left (hil.symm.trans (h.trans hkj.symm))]
      · rw [hD i l hil, zero_mul, zero_mul]
    · rw [hE k j hkj, mul_zero, mul_zero]
  · symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : μ k = μ j
    · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun l _ ↦ ?_) _
      by_cases hil : μ i = μ l
      · rw [ite_eq_right (fun hlk ↦ h (hil.trans (hlk.trans hkj))), mul_zero]
      · rw [hD i l hil, zero_mul]
    · rw [hE k j hkj, mul_zero]

section Normalize

variable {K L β : Type*} [CommRing K] [Field L] [Algebra K L] [Fintype β] [DecidableEq β]

/-- Normalize a block by scaling and then removing its right factor. -/
noncomputable def normalizeBlock (α : Type*) (z : L) (hz : z ≠ 0) (B : GeneralLinearGroup β K) :
    Matrix α β L ≃ₗ[K] Matrix α β L :=
  ((LinearEquiv.smulOfNeZero L (Matrix α β L) z hz).restrictScalars K).trans
    ((B⁻¹.map (algebraMap K L)).mulRightMatrixLinearEquiv α K)

variable {α : Type*}

@[simp] theorem normalizeBlock_apply (z : L) (hz : z ≠ 0) (B : GeneralLinearGroup β K)
    (X : Matrix α β L) :
    normalizeBlock α z hz B X = z • X * B⁻¹.val.map (algebraMap K L) := by
  simp only [normalizeBlock, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.smulOfNeZero_apply, GeneralLinearGroup.mulRightMatrixLinearEquiv_apply,
    GeneralLinearGroup.val_map_apply]

end Normalize

variable {K L α β : Type*} [CommSemiring K] [Ring L] [Fintype β] [DecidableEq β]
/-- Subtracting before removing the right block cancels that block in the first term. -/
theorem sub_mul_map_inv (f : K →+* L) (B : GeneralLinearGroup β K) (X Y : Matrix α β L) :
    (X * B.val.map f - Y) * B⁻¹.val.map f = X - Y * B⁻¹.val.map f := by
  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.map_mul_map_eq_one _ f B.mul_inv, Matrix.mul_one]


end Matrix
