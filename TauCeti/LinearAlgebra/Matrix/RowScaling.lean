/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Row scaling by weights

A function on the row grades gives a diagonal scaling, applied after mapping the entries of
the matrix along a ring homomorphism.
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

theorem map_scaleRowsByWeight {T : Type*} [Semiring T] (g : S →+* T) (f : R →+* S)
    (w : δ → S) (μ : ι → δ) (C : Matrix ι κ R) :
    (scaleRowsByWeight f w μ C).map g = scaleRowsByWeight (g.comp f) (g ∘ w) μ C := by
  ext i j
  simp

end RingHom
