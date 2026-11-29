/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Basic
public import TauCeti.NumberTheory.Height.LatticeOverPairs.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Covolume of a family in a twisted lattice

The coordinates of the distinguished lift give a matrix with one column for each member
of a family. Its Gram matrix in the lattice's rational metric recovers the inner products
of the lifts. A bound on each conjugated squared length gives a logarithmic squared
covolume bound; a covolume bound also controls the field conjugates of the original Gram
determinant, without requiring the field automorphism to commute with complex conjugation.

The bounds are those of `New.TwistedLattice.CovolumeLe` in
[`New/Reduction/Lattices/TwistedLattice.lean`][short-proof]. Here the covolume predicate and
its determinant inequalities are supplied by `Matrix.CovolumeLE` and its API.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Reduction/Lattices/TwistedLattice.lean
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.TwistedLattice

variable {T C V : Type*} [One T] [Fintype C] [AddCommMonoid V] [Module ℂ V]
variable {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
variable (L : TwistedLattice S C V) {ι κ : Type*}

/-- The matrix whose columns are the coordinates of the distinguished lifts of a family. -/
def liftMatrix (v : ι → V) : Matrix C ι ℂ := of fun a i ↦ L.coord (L.lift 1 (v i)) a

/-- The entries of the lift matrix are the distinguished lift coordinates. -/
@[simp] theorem liftMatrix_apply (v : ι → V) (a : C) (i : ι) :
    L.liftMatrix v a i = L.coord (L.lift 1 (v i)) a := (rfl)

/-- A column of the lift matrix is the coordinate vector of the corresponding lift. -/
@[simp] theorem liftMatrix_col (v : ι → V) (i : ι) :
    (L.liftMatrix v).col i = L.coord (L.lift 1 (v i)) := (rfl)

/-- Adjoining a family concatenates the columns of the two lift matrices. -/
@[simp] theorem liftMatrix_sumElim (v : ι → V) (w : κ → V) :
    L.liftMatrix (Sum.elim v w) = fromCols (L.liftMatrix v) (L.liftMatrix w) := by
  ext a i
  cases i <;> simp

/-- The Gram matrix of the distinguished lifts in the rational coordinate metric. -/
theorem gram_lift_eq (v : ι → V) :
    Matrix.gram ℂ (L.lift 1 ∘ v) =
      (L.liftMatrix v)ᴴ * L.gram.map (algebraMap ℚ ℂ) * L.liftMatrix v := by
  ext i j
  simp only [gram_apply, Function.comp_apply, L.inner_eq_dotProduct,
    conjTranspose_mul_mul_apply, liftMatrix_col]

/-- The norm of a diagonal entry of the conjugated coordinate Gram matrix is the
conjugated squared length of the corresponding vector. -/
theorem norm_map_liftMatrix_gram_diag (v : ι → V) (σ : ℂ ≃+* ℂ) (i : ι) :
    ‖(((L.liftMatrix v).map σ)ᴴ * L.gram.map (algebraMap ℚ ℂ) *
      (L.liftMatrix v).map σ) i i‖ = L.normSqAt σ (v i) := by
  let x : C → ℂ := fun a ↦ σ (L.coord (L.lift 1 (v i)) a)
  have hx : ((L.liftMatrix v).map σ).col i = x := by
    simp only [Matrix.col_map, liftMatrix_col, Function.comp_def, x]
  rw [conjTranspose_mul_mul_apply, hx, L.normSqAt_def]
  simpa only [x, Complex.ofReal_re] using congrArg Complex.re
    (Complex.norm_of_nonneg' (L.posDef_gram.posSemidef.dotProduct_mulVec_nonneg x))

/-- Individual squared-length bounds give a covolume bound with the sum of the budgets. -/
theorem covolumeLE_liftMatrix [Fintype ι] [DecidableEq ι] {v : ι → V} {b : ι → ℝ}
    (h : ∀ (σ : ℂ ≃+* ℂ) i, L.normSqAt σ (v i) ≤ Real.exp (b i)) :
    (L.liftMatrix v).CovolumeLE L.gram (∑ i, b i) := by
  apply covolumeLE_sum_of_forall_norm_diag_le L.posDef_gram.posSemidef
  intro σ i
  rw [L.norm_map_liftMatrix_gram_diag]
  exact h σ i

/-- Adjoin a family with bounded conjugated squared lengths, paying the sum of its
individual budgets in the logarithmic squared covolume. -/
theorem covolumeLE_liftMatrix_sumElim [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : ι → V} {w : κ → V} {c : ℝ} {b : κ → ℝ} (hv : (L.liftMatrix v).CovolumeLE L.gram c)
    (hw : ∀ (σ : ℂ ≃+* ℂ) i, L.normSqAt σ (w i) ≤ Real.exp (b i)) :
    (L.liftMatrix (Sum.elim v w)).CovolumeLE L.gram (c + ∑ i, b i) := by
  rw [L.liftMatrix_sumElim]
  exact hv.fromCols (L.covolumeLE_liftMatrix hw) L.posDef_gram.posSemidef

/-- A covolume bound controls every field conjugate of the Gram determinant of the
original distinguished lifts. -/
theorem norm_map_det_gram_lift_le [Fintype ι] [DecidableEq ι] {v : ι → V} {c : ℝ}
    (h : (L.liftMatrix v).CovolumeLE L.gram c) (σ : ℂ ≃+* ℂ) :
    ‖σ (Matrix.gram ℂ (L.lift 1 ∘ v)).det‖ ≤ Real.exp c := by
  rw [L.gram_lift_eq]
  exact h.norm_map_det_conjTranspose_mul_mul_le L.posDef_gram.posSemidef σ

end TauCeti.TwistedLattice
