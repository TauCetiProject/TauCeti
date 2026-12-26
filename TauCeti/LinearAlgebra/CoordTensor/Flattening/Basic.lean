/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.CoordTensor.Basic
import TauCeti.LinearAlgebra.Matrix.Rank.ERank

/-!
# Flattenings of coordinate tensors

For a finite set of parties `S`, the matrix `t.flattening S` has one row for each tuple of
indices on `S` and one column for each tuple on the remaining parties. Its rank over a
semiring is `t.flatRank S`.

`TauCeti.CoordTensor.submatrix_flattening` describes the square submatrix selected by a
family of full index tuples. Each tuple selects a row on `S` and a column off `S`.

Over a domain with the strong rank condition, the flattening rank vanishes exactly at tensors with
zero coordinates (`TauCeti.CoordTensor.flatRank_eq_zero_iff`). When every party lies in `S`, or none
does, the flattening has a single column or a single row, so the flattening rank is at most `1`
(`TauCeti.CoordTensor.flatRank_le_one_of_forall_mem`,
`TauCeti.CoordTensor.flatRank_le_one_of_forall_notMem`).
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

/-- The flattening of `t` at `S` is zero exactly when all the coordinates of `t` vanish. -/
@[simp]
theorem flattening_eq_zero_iff [Zero F] {t : CoordTensor F ι} {S : Finset ι}
    [DecidablePred (· ∈ S)] : t.flattening S = 0 ↔ t.coeff = 0 := by
  constructor
  · intro h
    funext x
    have hx := congrFun (congrFun h
      (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun p => Fin (t.dim p)) x).1)
      (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun p => Fin (t.dim p)) x).2
    rwa [flattening_apply, Prod.mk.eta, Equiv.symm_apply_apply] at hx
  · intro h
    ext x y
    rw [flattening_apply, h, Pi.zero_apply, Matrix.zero_apply]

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

/-- Over a domain with the strong rank condition, such as a commutative domain or a field, the
flattening rank of `t` at `S` is `0` exactly when all the coordinates of `t` vanish. -/
@[simp]
theorem flatRank_eq_zero_iff [Ring F] [IsDomain F] [StrongRankCondition F]
    {t : CoordTensor F ι} {S : Finset ι} [DecidablePred (· ∈ S)] :
    t.flatRank S = 0 ↔ t.coeff = 0 := by
  -- The flattening has finitely many rows, as `S` is finite, so its rank in `ℕ∞` is finite.
  rw [flatRank_def, Matrix.rank_eq_zero_iff_of_eRank_ne_top
    (Matrix.eRank_ne_top_of_finite_height _), flattening_eq_zero_iff]

/-- When every party lies in `S`, the flattening of `t` at `S` has a single column, so its rank is
at most `1`. -/
theorem flatRank_le_one_of_forall_mem [Semiring F] [StrongRankCondition F]
    (t : CoordTensor F ι) {S : Finset ι} [DecidablePred (· ∈ S)] (h : ∀ p, p ∈ S) :
    t.flatRank S ≤ 1 := by
  have : IsEmpty {p // p ∉ S} := ⟨fun p => p.property (h p)⟩
  rw [flatRank_def]
  exact (Matrix.rank_le_card_width _).trans_eq Fintype.card_unique

/-- When no party lies in `S`, the flattening of `t` at `S` has a single row, so its rank is at
most `1`. -/
theorem flatRank_le_one_of_forall_notMem [Semiring F] [StrongRankCondition F]
    (t : CoordTensor F ι) {S : Finset ι} [DecidablePred (· ∈ S)] (h : ∀ p, p ∉ S) :
    t.flatRank S ≤ 1 := by
  have : IsEmpty {p // p ∈ S} := ⟨fun p => h p p.property⟩
  rw [flatRank_def]
  exact (Matrix.rank_le_card_height _).trans_eq Fintype.card_unique

end TauCeti.CoordTensor
