/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.CoordTensor.Basic

/-!
# Flattenings of coordinate tensors

For a finite set of parties `S`, the matrix `t.flattening S` has one row for each tuple of
indices on `S` and one column for each tuple on the remaining parties. Its rank over a
semiring is `t.flatRank S`.

`TauCeti.CoordTensor.submatrix_flattening` describes the square submatrix selected by a
family of full index tuples. Each tuple selects a row on `S` and a column off `S`.
-/

public section

namespace TauCeti.CoordTensor

variable {F ι : Type*}

/-- The flattening of `t` at `S` has a row for each tuple of indices on `S` and a column
for each tuple on the remaining parties. -/
def flattening (t : CoordTensor F ι) (S : Finset ι) [DecidablePred (· ∈ S)] :
    Matrix (∀ p : {p // p ∈ S}, Fin (t.dim p)) (∀ p : {p // p ∉ S}, Fin (t.dim p)) F :=
  Matrix.of fun x y =>
    t.coeff ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun p => Fin (t.dim p))).symm (x, y))

/-- The entry in row `x` and column `y` is the coordinate at the combined index. -/
@[simp]
theorem flattening_apply (t : CoordTensor F ι) (S : Finset ι) [DecidablePred (· ∈ S)]
    (x : ∀ p : {p // p ∈ S}, Fin (t.dim p)) (y : ∀ p : {p // p ∉ S}, Fin (t.dim p)) :
    t.flattening S x y =
      t.coeff ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun p => Fin (t.dim p))).symm (x, y)) := by
  rw [flattening, Matrix.of_apply]

/-- Restricting the rows and columns to the two parts of each tuple in `x` gives the
matrix whose `(i, j)` entry takes its indices from `x i` on `S` and from `x j` elsewhere. -/
theorem submatrix_flattening {κ : Type*} (t : CoordTensor F ι) (S : Finset ι)
    [DecidablePred (· ∈ S)] (x : κ → ∀ p, Fin (t.dim p)) :
    (t.flattening S).submatrix (fun i p => x i p) (fun j p => x j p) =
      Matrix.of fun i j => t.coeff fun p => if p ∈ S then x i p else x j p := by
  ext i j
  rw [Matrix.submatrix_apply, flattening_apply, Matrix.of_apply]
  apply congrArg t.coeff
  funext p
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_ite]

/-- The flattening rank of `t` at `S` is the matrix rank across the cut given by `S`. -/
noncomputable def flatRank [Semiring F] (t : CoordTensor F ι) (S : Finset ι)
    [DecidablePred (· ∈ S)] : ℕ :=
  (t.flattening S).rank

/-- Express the flattening rank as the rank of the flattening matrix. -/
theorem flatRank_def [Semiring F] (t : CoordTensor F ι) (S : Finset ι)
    [DecidablePred (· ∈ S)] :
    t.flatRank S = (t.flattening S).rank :=
  (rfl)

end TauCeti.CoordTensor
