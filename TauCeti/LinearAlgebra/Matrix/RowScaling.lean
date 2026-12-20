/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Weighted rows and differences of triangular matrices

A function on the row degrees gives the diagonal scaling in a graded matrix model.
The weights can be Laurent monomials or powers of a coordinate. The weighted block difference
applies a linear map to the argument before the right matrix action and subtracts the left
matrix action.
-/

public noncomputable section

namespace RingHom

open Matrix

variable {ι κ δ R S : Type*} [Semiring R] [Semiring S]

/-- Apply the coefficient homomorphism and multiply each row on the left by its weight. -/
def scaleRowsByWeight (f : R →+* S) (w : δ → S) (μ : ι → δ) (C : Matrix ι κ R) :
    Matrix ι κ S := Matrix.of fun i j ↦ w (μ i) * f (C i j)

@[simp] theorem scaleRowsByWeight_apply (f : R →+* S) (w : δ → S) (μ : ι → δ)
    (C : Matrix ι κ R) (i : ι) (j : κ) :
    scaleRowsByWeight f w μ C i j = w (μ i) * f (C i j) := (rfl)

theorem _root_.Matrix.BlockTriangular.scaleRowsByWeight [LT δ] {μ : ι → δ} {C : Matrix ι ι R}
    (h : C.BlockTriangular μ) (f : R →+* S) (w : δ → S) :
    (RingHom.scaleRowsByWeight f w μ C).BlockTriangular μ := fun _ _ hij ↦ by
  simp [h hij]

theorem scaleRowsByWeight_eq_diagonal_mul [Fintype ι] [DecidableEq ι]
    (f : R →+* S) (w : δ → S) (μ : ι → δ) (C : Matrix ι κ R) :
    scaleRowsByWeight f w μ C = diagonal (w ∘ μ) * C.map f := by
  ext i j
  simp [diagonal_mul]

/-- Scaling an invertible matrix by unit row weights preserves invertibility. -/
theorem isUnit_scaleRowsByWeight [Fintype ι] [DecidableEq ι] (f : R →+* S)
    (w : δ → S) (μ : ι → δ) (C : GL ι R) (hw : ∀ i, IsUnit (w (μ i))) :
    IsUnit (scaleRowsByWeight f w μ C.val) := by
  rw [scaleRowsByWeight_eq_diagonal_mul]
  exact (TauCeti.isUnit_diagonal_iff.mpr (Pi.isUnit_iff.mpr hw)).mul
    (C.isUnit.map (RingHom.mapMatrix f))

/-- On equal-degree entries the weighted model scales the mapped diagonal block by `w m`. -/
theorem toSquareBlock_eq_smul_of_eq_scaleRowsByWeight (f : R →+* S) (w : δ → S)
    {μ : ι → δ} {C : Matrix ι ι R} {A : Matrix ι ι S} (m : δ)
    (h : ∀ i j, μ i = μ j → A i j = scaleRowsByWeight f w μ C i j) :
    A.toSquareBlock μ m = w m • (C.toSquareBlock μ m).map f := by
  ext i j
  simp only [Matrix.toSquareBlock_def, Matrix.toBlock_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul]
  rw [h _ _ (i.property.trans j.property.symm), scaleRowsByWeight_apply, i.property]

theorem map_scaleRowsByWeight {T : Type*} [Semiring T] (g : S →+* T) (f : R →+* S)
    (w : δ → S) (μ : ι → δ) (C : Matrix ι κ R) :
    (scaleRowsByWeight f w μ C).map g = scaleRowsByWeight (g.comp f) (g ∘ w) μ C := by
  ext i j
  simp

section BlockDiagonal

variable {L : Type*} [CommSemiring L]

/-- Multiplication on both sides by block diagonal matrices transports prescribed weighted
diagonal blocks. The two matrices need not be inverses. -/
theorem map_mul_mul_map_apply_eq_scaleRowsByWeight [Fintype ι] (f : R →+* L) (w : δ → L)
    {μ : ι → δ} {D E C : Matrix ι ι R} {A : Matrix ι ι L}
    (hD : ∀ i j, μ i ≠ μ j → D i j = 0) (hE : ∀ i j, μ i ≠ μ j → E i j = 0)
    (hA : ∀ i j, μ i = μ j → A i j = scaleRowsByWeight f w μ C i j)
    (i j : ι) (h : μ i = μ j) :
    (D.map f * A * E.map f) i j = scaleRowsByWeight f w μ (D * C * E) i j := by
  classical
  have hoff {B : Matrix ι ι R} (hb : ∀ i j, μ i ≠ μ j → B i j = 0)
      (a b : ι) (hne : μ a ≠ μ b) : B.map f a b = 0 := by
    rw [map_apply, hb a b hne, map_zero]
  refine apply_eq_of_toSquareBlock_eq (fun a ↦ ?_) h
  have he := toSquareBlock_mul_mul_of_blockDiagonal a _ A _ (hoff hD) (hoff hE)
  have hc := toSquareBlock_mul_mul_of_blockDiagonal a D C E hD hE
  rw [toSquareBlock_eq_smul_of_eq_scaleRowsByWeight _ _ _ hA, Matrix.mul_smul, Matrix.smul_mul,
    map_toSquareBlock, map_toSquareBlock, ← Matrix.map_mul, ← Matrix.map_mul, ← hc] at he
  rw [toSquareBlock_eq_smul_of_eq_scaleRowsByWeight _ _ _
    (fun _ _ _ ↦ rfl)]
  exact he

end BlockDiagonal

end RingHom

namespace LinearMap

open Matrix

section Difference

variable {K L α β δ : Type*} [CommSemiring K] [Ring L] [Algebra K L]

/-- Twisted right multiplication minus left multiplication by the two weighted blocks. -/
def weightedBlockDiff [Fintype α] [Fintype β] (ρ : L →ₗ[K] L) (w : δ → L)
    (m n : δ) (A : Matrix α α K) (B : Matrix β β K) : Matrix α β L →ₗ[K] Matrix α β L :=
  (mulRightLinearMap α K (w n • B.map (algebraMap K L))).comp ρ.mapMatrix -
    mulLeftLinearMap β K (w m • A.map (algebraMap K L))

@[simp] theorem weightedBlockDiff_apply [Fintype α] [Fintype β] (ρ : L →ₗ[K] L) (w : δ → L)
    (m n : δ) (A : Matrix α α K) (B : Matrix β β K) (X : Matrix α β L) :
    weightedBlockDiff ρ w m n A B X =
      ρ.mapMatrix X * (w n • B.map (algebraMap K L)) -
        (w m • A.map (algebraMap K L)) * X := (rfl)


end Difference

end LinearMap
