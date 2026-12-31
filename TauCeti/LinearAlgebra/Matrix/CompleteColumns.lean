/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Completed columns

Let `ι : r ↪ m` be an embedding of index types and `R` a commutative ring. For an `m × r` matrix
`u`, the **completed columns** `Matrix.completeColumns ι u` form the `m × m` matrix whose columns at
the range of `ι` are those of `u` and whose other columns are standard basis vectors. Its
determinant is that of the block `u.submatrix ι id`, and it is block triangular for a labelling
whose block `true` is the range of `ι`.

## Main definitions

* `Matrix.completeColumns`: the completed columns of `u`.

## Main results

* `Matrix.det_completeColumns`: `det (completeColumns ι u) = det (u.submatrix ι id)`.
* `Matrix.blockTriangular_completeColumns`: completed columns are block triangular.

## Attribution

Adapted from `New.completeColumns` in `src/New/OneLift/FalseLifts/BottomOfTower.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] {m r : Type*} [DecidableEq m] (ι : r ↪ m)

/-- The `m × m` matrix whose columns at the range of `ι` are those of `u` and whose other columns
are those of the identity. -/
noncomputable def completeColumns (u : Matrix m r R) : Matrix m m R :=
  Matrix.of fun i j ↦ Function.extend ι (u i) (fun j ↦ (1 : Matrix m m R) i j) j

/-- The columns of `completeColumns ι u` at the range of `ι` are those of `u`. -/
@[simp]
theorem completeColumns_apply_embedding (u : Matrix m r R) (i : m) (a : r) :
    completeColumns ι u i (ι a) = u i a := by
  simp [completeColumns, ι.injective.extend_apply]

/-- The columns of `completeColumns ι u` outside the range of `ι` are those of the identity. -/
theorem completeColumns_apply_of_notMem (u : Matrix m r R) (i : m) {j : m}
    (hj : j ∉ Set.range ι) : completeColumns ι u i j = (1 : Matrix m m R) i j := by
  simp [completeColumns, Function.extend_apply' _ _ _ (by simpa using hj)]

/-- Keeping the columns at the range of `ι` of the completed columns of `u` gives `u`. -/
theorem completeColumns_mul_submatrix_one [Fintype m] (u : Matrix m r R) :
    completeColumns ι u * (1 : Matrix m m R).submatrix id ι = u := by
  ext i a
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Completing the columns of the identity on the range of `ι` gives the identity. -/
@[simp]
theorem completeColumns_submatrix_one :
    completeColumns ι ((1 : Matrix m m R).submatrix id ι) = 1 := by
  ext i j
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨a, rfl⟩ := hj
    rw [completeColumns_apply_embedding, submatrix_apply, id]
  · rw [completeColumns_apply_of_notMem ι _ i hj]

/-- Completed columns are carried to completed columns by ring homomorphisms. -/
theorem map_completeColumns {S : Type*} [CommRing S] (f : R →+* S) (u : Matrix m r R) :
    (completeColumns ι u).map f = completeColumns ι (u.map f) := by
  ext i j
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨a, rfl⟩ := hj
    rw [Matrix.map_apply, completeColumns_apply_embedding, completeColumns_apply_embedding,
      Matrix.map_apply]
  · rw [Matrix.map_apply, completeColumns_apply_of_notMem ι _ i hj,
      completeColumns_apply_of_notMem ι _ i hj, Matrix.one_apply, Matrix.one_apply, apply_ite f,
      map_one, map_zero]

/-- The determinant of the completed columns of `u` is that of the block `u.submatrix ι id`. -/
theorem det_completeColumns [Fintype m] [Fintype r] [DecidableEq r] (u : Matrix m r R) :
    (completeColumns ι u).det = (u.submatrix ι id).det := by
  rw [det_eq_det_submatrix_of_col_eq_one _ ι fun _ hk i ↦ completeColumns_apply_of_notMem ι u i hk]
  congr 1
  ext a b
  exact completeColumns_apply_embedding ι u (ι a) b

/-- Completed columns are block triangular for a labelling whose block `true` is the range of
`ι`. -/
theorem blockTriangular_completeColumns (u : Matrix m r R) {b : m → Bool}
    (hb : ∀ i, b i = true ↔ i ∈ Set.range ι) : (completeColumns ι u).BlockTriangular b := by
  intro i j hij
  obtain ⟨hj, hi⟩ := Bool.lt_iff.1 hij
  have hj' : j ∉ Set.range ι := fun h ↦ by simp [(hb j).2 h] at hj
  rw [completeColumns_apply_of_notMem ι u i hj', Matrix.one_apply_ne]
  rintro rfl
  exact hj' ((hb i).1 hi)

end Matrix
