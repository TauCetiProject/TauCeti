/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.TotallyPos

import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Fekete

/-!
# Totally positive Vandermonde and Gaussian matrices

A Vandermonde matrix `(x i ^ j)` with positive, strictly increasing nodes is totally positive: by
Fekete's criterion only the minors on consecutive rows and columns matter, and up to positive
factors these are again Vandermonde determinants.

Scaling the rows and columns of the Vandermonde matrix with nodes `q ^ (-2 i)` gives the Gaussian
matrix `(q ^ (i - j)²)`, which is therefore totally positive for `0 < q < 1`. As `q` tends to `0`
these matrices tend to the identity. Multiplying a totally nonnegative matrix by them on both sides
therefore approximates it, and makes all minors of a given order positive as soon as the matrix has
one nonzero minor of that order.

## Main results

* `Matrix.isTotallyPos_vandermonde`: a Vandermonde matrix with positive, strictly increasing nodes
  is totally positive.
* `Matrix.isTotallyPos_pow_natAbs_sub_sq`: the matrix `(q ^ (i - j)²)` is totally positive for
  `0 < q < 1`.

## References

* A. Pinkus, *Totally Positive Matrices*, Cambridge Tracts in Mathematics 181, Cambridge
  University Press, 2010.
-/

public section

namespace Matrix

/-- A Vandermonde matrix with positive, strictly increasing nodes is totally positive. -/
theorem isTotallyPos_vandermonde {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} {x : Fin n → R} (hx : StrictMono x) (hpos : ∀ i, 0 < x i) :
    (vandermonde x).IsTotallyPos := by
  refine isTotallyPos_iff.2 fun m rows cols hrows hcols ↦ ?_
  refine (forall_minor_pos_iff_forall_solidMinor_pos _ m).2 (fun k _ i₀ j₀ hi hj ↦ ?_)
    le_rfl hrows hcols
  -- A solid minor is a Vandermonde determinant with its rows scaled.
  let f : Fin k → Fin n := fun r ↦ Fin.castLE hi (Fin.natAdd i₀ r)
  have hf : StrictMono f := (Fin.strictMono_castLE hi).comp (Fin.strictMono_natAdd i₀)
  have h : (vandermonde x).submatrix f (fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r)) =
      diagonal (fun i ↦ x (f i) ^ j₀) * vandermonde (x ∘ f) := by
    ext i j
    simp [vandermonde_apply, pow_add]
  rw [h, det_mul, det_diagonal, det_vandermonde]
  exact mul_pos (Finset.prod_pos fun i _ ↦ pow_pos (hpos _) _)
    (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hij ↦
      sub_pos.2 (hx (hf (Finset.mem_Ioi.1 hij))))

/-- The Gaussian matrix `(q ^ (i - j)²)` is totally positive for `0 < q < 1`. -/
theorem isTotallyPos_pow_natAbs_sub_sq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) {q : K} (hq : 0 < q) (hq1 : q < 1) :
    (of fun i j : Fin n ↦ q ^ ((i : ℤ) - j).natAbs ^ 2).IsTotallyPos := by
  have hV : (vandermonde fun i : Fin n ↦ q⁻¹ ^ (2 * (i : ℕ))).IsTotallyPos :=
    isTotallyPos_vandermonde
      (fun i j hij ↦ pow_lt_pow_right₀ ((one_lt_inv₀ hq).2 hq1) (by simpa using hij))
      fun i ↦ pow_pos (inv_pos.2 hq) _
  convert (hV.diagonal_mul (d := fun i ↦ q ^ (i : ℕ) ^ 2) fun i ↦ pow_pos hq _).mul_diagonal
    (d := fun j ↦ q ^ (j : ℕ) ^ 2) fun j ↦ pow_pos hq _ using 1
  ext i j
  have hexp : ((i : ℤ) - j).natAbs ^ 2 + 2 * (i : ℕ) * j = (i : ℕ) ^ 2 + (j : ℕ) ^ 2 := by
    zify
    linear_combination sq_abs ((i : ℤ) - j)
  have h : q ^ ((i : ℤ) - j).natAbs ^ 2 * q ^ (2 * (i : ℕ) * j) =
      q ^ (i : ℕ) ^ 2 * q ^ (j : ℕ) ^ 2 := by
    rw [← pow_add, hexp, pow_add]
  simp only [mul_diagonal, diagonal_mul, vandermonde_apply, of_apply, ← pow_mul, inv_pow]
  field_simp
  linear_combination h

end Matrix
