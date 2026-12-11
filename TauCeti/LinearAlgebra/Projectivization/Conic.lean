/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.FinThree
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The conic matrix of vectors of `R³`

For vectors `u i` of `R³` over a commutative semiring `R`, the conic matrix has row `i` equal to
the six quadratic monomials `x², y², z², xy, xz, yz` at `u i`. A coefficient vector `c` is in
its kernel exactly when the quadratic form `QuadraticMap.ternary c` vanishes at each `u i`.
Over an integral domain, six vectors lie on the zero set of a nonzero quadratic form exactly when
the determinant of their conic matrix is zero. The form can be degenerate, for example the
product of two linear forms, whose zero set is a union of two lines.

## Main definitions

* `TauCeti.conicMatrix`: the matrix of the six quadratic monomials at a family of vectors.

## Main statements

* `TauCeti.conicMatrix_mulVec_apply`: entry `i` of `conicMatrix u *ᵥ c` is `ternary c (u i)`.
* `TauCeti.conicMatrix_smul`: a rescaling of the vectors by `a i` multiplies the conic matrix on
  the left by the diagonal matrix of the `a i ^ 2`.
* `TauCeti.exists_quadraticForm_ne_zero_iff_det_conicMatrix_eq_zero`: six vectors lie on the
  zero set of a nonzero quadratic form exactly when the determinant of their conic matrix is
  zero.
-/

public section

open Matrix

namespace TauCeti

section CommSemiring

variable {R ι : Type*} [CommSemiring R]

/-- The conic matrix of vectors `u i` of `R³`: row `i` lists the six quadratic monomials
`x², y², z², xy, xz, yz` at `u i`. -/
def conicMatrix (u : ι → Fin 3 → R) : Matrix ι (Fin 6) R :=
  of fun i => ![u i 0 ^ 2, u i 1 ^ 2, u i 2 ^ 2, u i 0 * u i 1, u i 0 * u i 2, u i 1 * u i 2]

@[simp]
theorem conicMatrix_apply (u : ι → Fin 3 → R) (i : ι) (k : Fin 6) :
    conicMatrix u i k =
      ![u i 0 ^ 2, u i 1 ^ 2, u i 2 ^ 2, u i 0 * u i 1, u i 0 * u i 2, u i 1 * u i 2] k := by
  rw [conicMatrix, of_apply]

/-- Entry `i` of `conicMatrix u *ᵥ c` is the quadratic form with coefficient vector `c` at
`u i`. -/
@[simp]
theorem conicMatrix_mulVec_apply (u : ι → Fin 3 → R) (c : Fin 6 → R) (i : ι) :
    (conicMatrix u *ᵥ c) i = QuadraticMap.ternary c (u i) := by
  rw [mulVec, conicMatrix, QuadraticMap.ternary_apply]
  simp only [of_apply, cons_dotProduct, dotProduct_of_isEmpty, vecHead, vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, add_zero]
  ring

/-- A rescaling of each vector `u i` by `a i` multiplies the conic matrix on the left by the
diagonal matrix of the squares `a i ^ 2`. -/
theorem conicMatrix_smul [Fintype ι] [DecidableEq ι] (a : ι → R) (u : ι → Fin 3 → R) :
    conicMatrix (fun i => a i • u i) = diagonal (fun i => a i ^ 2) * conicMatrix u := by
  ext i k
  rw [diagonal_mul, conicMatrix_apply, conicMatrix_apply]
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cons_val_zero,
      cons_val_one, cons_val, Pi.smul_apply, smul_eq_mul] <;>
    ring

end CommSemiring

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Six vectors of `R³` lie on the zero set of a nonzero quadratic form exactly when the
determinant of their conic matrix is zero. -/
theorem exists_quadraticForm_ne_zero_iff_det_conicMatrix_eq_zero (u : Fin 6 → Fin 3 → R) :
    (∃ Q : QuadraticForm R (Fin 3 → R), Q ≠ 0 ∧ ∀ i, Q (u i) = 0) ↔
      det (conicMatrix u) = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨Q, hQ, hu⟩
    refine ⟨QuadraticMap.coeffsFinThree Q, fun hc => hQ ?_, funext fun i => ?_⟩
    · rw [← QuadraticMap.ternary_coeffsFinThree Q, hc, QuadraticMap.ternary_zero]
    · rw [conicMatrix_mulVec_apply, QuadraticMap.ternary_coeffsFinThree, hu, Pi.zero_apply]
  · rintro ⟨c, hc, hMc⟩
    refine ⟨QuadraticMap.ternary c, fun h0 => hc (QuadraticMap.ternary_injective ?_), fun i => ?_⟩
    · rw [h0, QuadraticMap.ternary_zero]
    · rw [← conicMatrix_mulVec_apply u c i, hMc, Pi.zero_apply]

end TauCeti
