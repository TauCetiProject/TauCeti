/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.Analysis.ODE.RungeKutta.StabilityFunction
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# The numerator and denominator of the stability function

The stability function `R` of a Butcher tableau `(A, b, c)` with `s` stages is a rational function:
`R = P / Q` with the polynomials

  `P = det (1 - X A + X 𝟙 bᵀ)`, `Q = det (1 - X A)`

over `ℂ`, where `𝟙` is the vector with all entries `1`. Both have degree at most `s` and value `1`
at `0`. The quotient `P z / Q z` is the value of `TauCeti.ButcherTableau.stabilityFunction` at
every `z` with `Q z ≠ 0`; at a zero of `Q` that function is `1` by convention, while the quotient
is `0` in Lean. For an explicit tableau `Q = 1`, so `R = P` is a polynomial.

With `charpolyRev M = det (1 - X M)`, the polynomials are `P = charpolyRev (A - 𝟙 bᵀ)` and
`Q = charpolyRev A`.

## Main definitions

* `TauCeti.ButcherTableau.stabNum`: the numerator `P`.
* `TauCeti.ButcherTableau.stabDen`: the denominator `Q`.

## Main results

* `TauCeti.ButcherTableau.stabNum_eq_det`, `TauCeti.ButcherTableau.stabDen_eq_det`: the two
  determinants of polynomial matrices.
* `TauCeti.ButcherTableau.eval_stabNum`, `TauCeti.ButcherTableau.eval_stabDen`: the values as
  determinants of complex matrices, and `TauCeti.ButcherTableau.eval_zero_stabNum`,
  `TauCeti.ButcherTableau.eval_zero_stabDen`: both are `1` at `0`.
* `TauCeti.ButcherTableau.natDegree_stabNum_le`, `TauCeti.ButcherTableau.natDegree_stabDen_le`:
  the degrees are at most `s`.
* `TauCeti.ButcherTableau.stabilityFunction_eq_eval_stabNum_div_eval_stabDen`: `R z = P z / Q z`
  where `Q z ≠ 0`.
* `TauCeti.ButcherTableau.stabDen_eq_one_of_isExplicit`,
  `TauCeti.ButcherTableau.stabilityFunction_eq_eval_stabNum_of_isExplicit`: for an explicit
  tableau, `Q = 1` and `R z = P z` for every `z`.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II*, 2nd ed., Springer, 1996,
  Proposition IV.3.2, p. 41.
-/

public section

open Matrix Polynomial

namespace TauCeti.ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The **numerator of the stability function**, the polynomial `det (1 - X A + X 𝟙 bᵀ)` over `ℂ`,
defined as `det (1 - X M)` for the matrix `M = A - 𝟙 bᵀ`. -/
noncomputable def stabNum : ℂ[X] :=
  (T.A.map ((↑) : ℝ → ℂ) - vecMulVec 1 fun j ↦ (T.b j : ℂ)).charpolyRev

/-- The **denominator of the stability function**, the polynomial `det (1 - X A)` over `ℂ`. -/
noncomputable def stabDen : ℂ[X] :=
  (T.A.map ((↑) : ℝ → ℂ)).charpolyRev

/-- Unfolding `stabNum`. -/
theorem stabNum_def :
    T.stabNum = (T.A.map ((↑) : ℝ → ℂ) - vecMulVec 1 fun j ↦ (T.b j : ℂ)).charpolyRev :=
  (rfl)

/-- Unfolding `stabDen`. -/
theorem stabDen_def : T.stabDen = (T.A.map ((↑) : ℝ → ℂ)).charpolyRev :=
  (rfl)

/-- The numerator of the stability function is the determinant `det (1 - X A + X 𝟙 bᵀ)` of a
matrix of polynomials. -/
theorem stabNum_eq_det :
    T.stabNum = (1 - (X : ℂ[X]) • T.A.map (fun a ↦ C (a : ℂ)) +
      (X : ℂ[X]) • vecMulVec (fun _ ↦ 1) fun j ↦ C (T.b j : ℂ)).det := by
  rw [stabNum_def, charpolyRev]
  congr 1
  ext1 i j
  simp [vecMulVec_apply, mul_sub, sub_add]

/-- The denominator of the stability function is the determinant `det (1 - X A)` of a matrix of
polynomials. -/
theorem stabDen_eq_det :
    T.stabDen = (1 - (X : ℂ[X]) • T.A.map fun a ↦ C (a : ℂ)).det := by
  rw [stabDen_def, charpolyRev, Matrix.map_map, Function.comp_def]

/-- The value of the numerator of the stability function at `z` is `det (1 - z A + z 𝟙 bᵀ)`. -/
theorem eval_stabNum (z : ℂ) :
    T.stabNum.eval z = (1 - z • T.A.map ((↑) : ℝ → ℂ) +
      vecMulVec (fun _ ↦ z) fun j ↦ (T.b j : ℂ)).det := by
  have h : (fun _ : Fin s ↦ z) = z • 1 := by ext; simp
  rw [stabNum_def, eval_charpolyRev_eq_det_one_sub_smul, h, smul_vecMulVec, smul_sub, sub_add]

/-- The value of the denominator of the stability function at `z` is `det (1 - z A)`. -/
theorem eval_stabDen (z : ℂ) : T.stabDen.eval z = (1 - z • T.A.map ((↑) : ℝ → ℂ)).det := by
  rw [stabDen_def, eval_charpolyRev_eq_det_one_sub_smul]

/-- The numerator of the stability function has value `1` at `0`. -/
@[simp]
theorem eval_zero_stabNum : T.stabNum.eval 0 = 1 := by
  rw [stabNum_def, eval_charpolyRev]

/-- The denominator of the stability function has value `1` at `0`. -/
@[simp]
theorem eval_zero_stabDen : T.stabDen.eval 0 = 1 := by
  rw [stabDen_def, eval_charpolyRev]

/-- The numerator of the stability function of a tableau with `s` stages has degree at most `s`. -/
theorem natDegree_stabNum_le : T.stabNum.natDegree ≤ s := by
  rw [stabNum_def]
  exact (natDegree_charpolyRev_le _).trans_eq (Fintype.card_fin s)

/-- The denominator of the stability function of a tableau with `s` stages has degree at most
`s`. -/
theorem natDegree_stabDen_le : T.stabDen.natDegree ≤ s := by
  rw [stabDen_def]
  exact (natDegree_charpolyRev_le _).trans_eq (Fintype.card_fin s)

variable {T}

/-- **The stability function is a quotient of two polynomials of degree at most `s`**:
`R z = P z / Q z` for `P = stabNum` and `Q = stabDen`, at every `z` with `Q z ≠ 0`. -/
theorem stabilityFunction_eq_eval_stabNum_div_eval_stabDen {z : ℂ} (hz : T.stabDen.eval z ≠ 0) :
    T.stabilityFunction z = T.stabNum.eval z / T.stabDen.eval z := by
  rw [eval_stabDen] at hz
  rw [eval_stabNum, eval_stabDen, stabilityFunction_eq_det_div hz]

/-- For an explicit tableau the denominator of the stability function is the constant `1`. -/
theorem stabDen_eq_one_of_isExplicit (hT : T.IsExplicit) : T.stabDen = 1 :=
  Polynomial.funext fun z ↦ by
    rw [eval_stabDen, det_one_sub_smul_eq_one_of_isExplicit hT, eval_one]

/-- The stability function of an explicit tableau is the polynomial `stabNum`. -/
theorem stabilityFunction_eq_eval_stabNum_of_isExplicit (hT : T.IsExplicit) (z : ℂ) :
    T.stabilityFunction z = T.stabNum.eval z := by
  have hQ : T.stabDen.eval z = 1 := by rw [stabDen_eq_one_of_isExplicit hT, eval_one]
  rw [stabilityFunction_eq_eval_stabNum_div_eval_stabDen (hQ ▸ one_ne_zero), hQ, div_one]

end TauCeti.ButcherTableau
