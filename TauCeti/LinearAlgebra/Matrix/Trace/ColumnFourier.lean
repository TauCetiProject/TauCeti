/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Fourier.FiniteAbelian.ModuleDual
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Partial Fourier transform in a block of matrix columns

This transform fixes the first block of columns and sums over the second against the trace
pairing. A source change acts on the retained columns, while a target change acts
contragrediently on the Fourier rows. Nonzero transformed values retain left-invertibility
of the fixed block if the original datum is supported on left-invertible matrices.

At a diagonal corner of two theta-lift paths, the moving columns are those of the added line.
This is the column transform in `New.Data.Corner.IsTurn.exists_isPathDatum`,
in `grh/src/New/Determinant/AuxiliaryForms/Turns.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open Matrix

namespace AddChar

variable {R S b a t : Type*} [CommSemiring S]
  [Fintype R] [Fintype b] [Fintype t] [DecidableEq b] [DecidableEq t]

section CommSemiring

variable [CommSemiring R]

/-- The unnormalized Fourier transform in the second block of columns of a matrix datum,
leaving the first block `x` fixed. The dual variable `z` pairs with the second block `v`
by `trace (z * v)`. -/
def columnFourier (ψ : AddChar R S) (f : Matrix b (a ⊕ t) R → S)
    (x : Matrix b a R) (z : Matrix t b R) : S :=
  ψ.fourierTransform (fun v ↦ f (fromCols x v))
    ((traceLinearMap t R R).comp (mulLeftLinearMap t R z))

/-- The column transform is the finite Fourier transform of the datum on completions of `x`,
evaluated at the trace functional associated to `z`. -/
theorem columnFourier_def (ψ : AddChar R S) (f : Matrix b (a ⊕ t) R → S)
    (x : Matrix b a R) (z : Matrix t b R) :
    ψ.columnFourier f x z = ψ.fourierTransform (fun v ↦ f (fromCols x v))
      ((traceLinearMap t R R).comp (mulLeftLinearMap t R z)) := (rfl)

/-- The partial Fourier transform is the sum over completions of the fixed block of columns. -/
theorem columnFourier_apply (ψ : AddChar R S) (f : Matrix b (a ⊕ t) R → S)
    (x : Matrix b a R) (z : Matrix t b R) :
    ψ.columnFourier f x z = ∑ v : Matrix b t R, f (fromCols x v) * ψ (z * v).trace := by
  simp only [columnFourier_def, fourierTransform_apply, LinearMap.comp_apply, traceLinearMap_apply,
    mulLeftLinearMap_apply]

/-- The partial Fourier transform of the zero datum is zero. -/
@[simp]
theorem columnFourier_zero (ψ : AddChar R S) (x : Matrix b a R) (z : Matrix t b R) :
    ψ.columnFourier 0 x z = 0 := by
  simp [columnFourier_apply]

/-- The partial Fourier transform preserves addition of data. -/
@[simp]
theorem columnFourier_add (ψ : AddChar R S) (f g : Matrix b (a ⊕ t) R → S)
    (x : Matrix b a R) (z : Matrix t b R) :
    ψ.columnFourier (f + g) x z = ψ.columnFourier f x z + ψ.columnFourier g x z := by
  simp only [columnFourier, Pi.add_apply, ← Pi.add_def, map_add]

/-- The partial Fourier transform commutes with scalar multiplication of data. -/
@[simp]
theorem columnFourier_smul (ψ : AddChar R S) (c : S) (f : Matrix b (a ⊕ t) R → S)
    (x : Matrix b a R) (z : Matrix t b R) :
    ψ.columnFourier (c • f) x z = c • ψ.columnFourier f x z := by
  simp only [columnFourier, Pi.smul_apply, ← Pi.smul_def, map_smul]

/-- A nonzero transformed value has a completion at which the original datum is nonzero. -/
theorem exists_ne_zero_of_columnFourier_ne_zero (ψ : AddChar R S)
    {f : Matrix b (a ⊕ t) R → S} {x : Matrix b a R} {z : Matrix t b R}
    (h : ψ.columnFourier f x z ≠ 0) : ∃ v : Matrix b t R, f (fromCols x v) ≠ 0 := by
  rw [columnFourier_apply] at h
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, left_ne_zero_of_mul hv⟩

/-- Left-invertible support of the input datum implies left-invertibility of the retained
columns wherever the partial transform is nonzero. -/
theorem exists_mul_eq_one_of_columnFourier_ne_zero [DecidableEq a]
    (ψ : AddChar R S) {f : Matrix b (a ⊕ t) R → S} {x : Matrix b a R} {z : Matrix t b R}
    (hs : ∀ v, f (fromCols x v) ≠ 0 → ∃ L : Matrix (a ⊕ t) b R, L * fromCols x v = 1)
    (h : ψ.columnFourier f x z ≠ 0) : ∃ L : Matrix a b R, L * x = 1 := by
  obtain ⟨v, hv⟩ := ψ.exists_ne_zero_of_columnFourier_ne_zero h
  obtain ⟨L, hL⟩ := hs _ hv
  have hblock := submatrix_mul_submatrix_eq_one (e := Sum.inl) Sum.inl_injective hL
  -- The `Sum.inl` submatrices are definitionally `toRows₁` and `toCols₁`;
  -- express them as blocks to use the projection lemma for `fromCols`.
  change L.toRows₁ * (fromCols x v).toCols₁ = 1 at hblock
  rw [Matrix.toCols₁_fromCols] at hblock
  exact ⟨L.toRows₁, hblock⟩

/-- The partial Fourier transform transports a matrix covariance law through the added columns.
The target basis change `u` acts on the Fourier rows by right multiplication; the source
matrix `k` acts only on the retained columns. The scalar in the original law is unchanged. -/
theorem mul_columnFourier_eq_of_mul_fromBlocks [Fintype a]
    (ψ : AddChar R S) (u : (Matrix b b R)ˣ) (k : Matrix a a R) {c : S}
    {f g : Matrix b (a ⊕ t) R → S}
    (x : Matrix b a R) (z : Matrix t b R)
    (h : ∀ v, c * g ((↑u⁻¹ : Matrix b b R) * fromCols x v * fromBlocks k 0 0 1) =
      f (fromCols x v)) :
    c * ψ.columnFourier g ((↑u⁻¹ : Matrix b b R) * x * k) (z * (u : Matrix b b R)) =
      ψ.columnFourier f x z := by
  let e : Matrix b t R ≃ Matrix b t R :=
    ⟨fun v ↦ (↑u⁻¹ : Matrix b b R) * v, fun v ↦ (u : Matrix b b R) * v,
      fun v ↦ by simp only [← Matrix.mul_assoc, u.mul_inv, Matrix.one_mul],
      fun v ↦ by simp only [← Matrix.mul_assoc, u.inv_mul, Matrix.one_mul]⟩
  simp only [columnFourier_apply, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun v ↦ ?_
  have he : e v = (↑u⁻¹ : Matrix b b R) * v := (rfl)
  have hpairing : ((z * (u : Matrix b b R)) * ((↑u⁻¹ : Matrix b b R) * v)).trace =
      (z * v).trace := by
    rw [Matrix.mul_assoc z, ← Matrix.mul_assoc (u : Matrix b b R), u.mul_inv, Matrix.one_mul]
  rw [he, hpairing, ← mul_assoc, ← h v]
  simp only [mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one,
    add_zero, zero_add]

end CommSemiring

end AddChar
