/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Weighted rows and differences of triangular matrices

A function on the row degrees gives the diagonal scaling in a graded matrix model.
The weights can be Laurent monomials or powers of a coordinate. On a given degree gap,
the twisted difference of two triangular actions depends only on the two diagonal blocks
when the argument vanishes below that gap.
-/

public noncomputable section

namespace Matrix

variable {ι R S : Type*} [Semiring R] [Semiring S]

/-- Apply the coefficient homomorphism and multiply each row on the left by its weight. -/
def scaleRowsByWeight (f : R →+* S) (w : ℤ → S) (μ : ι → ℤ) (C : Matrix ι ι R) :
    Matrix ι ι S := Matrix.of fun i j ↦ w (μ i) * f (C i j)

@[simp] theorem scaleRowsByWeight_apply (f : R →+* S) (w : ℤ → S) (μ : ι → ℤ)
    (C : Matrix ι ι R) (i j : ι) :
    scaleRowsByWeight f w μ C i j = w (μ i) * f (C i j) := (rfl)

theorem BlockTriangular.scaleRowsByWeight {μ : ι → ℤ} {C : Matrix ι ι R}
    (h : C.BlockTriangular μ) (f : R →+* S) (w : ℤ → S) :
    (Matrix.scaleRowsByWeight f w μ C).BlockTriangular μ := fun _ _ hij ↦ by
  simp [h hij]

theorem scaleRowsByWeight_eq_diagonal_mul [Fintype ι] [DecidableEq ι]
    (f : R →+* S) (w : ℤ → S) (μ : ι → ℤ) (C : Matrix ι ι R) :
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
    (w : ℤ → S) (μ : ι → ℤ) (C : Matrix ι ι R) :
    (scaleRowsByWeight f w μ C).map g = scaleRowsByWeight (g.comp f) (g ∘ w) μ C := by
  ext i j
  simp

section Difference

variable {K L α β : Type*} [CommRing K] [Ring L] [Algebra K L]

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


theorem toBlock_map_mul_sub_mul [Fintype ι] (ρ : L → L) (hρ : ρ 0 = 0) {μ : ι → ℤ}
    (m n : ℤ) {A B D : Matrix ι ι L} (hA : A.BlockTriangular μ) (hB : B.BlockTriangular μ)
    (hD : ∀ i j, μ j - μ i < n - m → D i j = 0) :
    (D.map ρ * A - B * D).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) =
      (D.toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n)).map ρ * A.toSquareBlock μ n -
        B.toSquareBlock μ m * D.toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) := by
  simp only [Matrix.toBlock_def, Matrix.submatrix_sub, Pi.sub_apply]
  simp only [← Matrix.toBlock_def]
  rw [hA.toBlock_map_mul_of_left_support ρ hρ m n hD,
    hB.toBlock_mul_of_right_support m n hD]

end Difference

end Matrix
