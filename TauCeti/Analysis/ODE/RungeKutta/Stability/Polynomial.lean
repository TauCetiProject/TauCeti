/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.Analysis.ODE.RungeKutta.Stability.Function
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# The numerator and denominator of the stability function

The stability function `R` of a Butcher tableau `(A, b, c)` with `s` stages satisfies
`R z = P z / Q z` wherever `Q z ≠ 0`, with the polynomials

  `P = det (1 - X A + X 𝟙 bᵀ)`, `Q = det (1 - X A)`

over `ℂ`, where `𝟙` is the vector with all entries `1`. Both have degree at most `s` and value `1`
at `0`. At a zero of `Q`, `TauCeti.ButcherTableau.stabilityFunction` is `1` by convention,
while the quotient is `0` in Lean. For an explicit tableau `Q = 1`, so `R = P` is a polynomial.

With `charpolyRev M = det (1 - X M)`, the polynomials are `P = charpolyRev (A - 𝟙 bᵀ)` and
`Q = charpolyRev A`.

## Main definitions

* `TauCeti.ButcherTableau.realStabNum`: the numerator over `ℝ` before extending coefficients.
* `TauCeti.ButcherTableau.stabNum`: the numerator `P`.
* `TauCeti.ButcherTableau.stabDen`: the denominator `Q`.

## Main results

* `TauCeti.ButcherTableau.stabNum_eq_map_realStabNum`,
  `TauCeti.ButcherTableau.stabDen_eq_map_charpolyRev`: both polynomials are images of polynomials
  over `ℝ`, and `TauCeti.ButcherTableau.stabNum_eq_charpolyRev`: the numerator as a reversed
  characteristic polynomial over `ℂ`.
* `TauCeti.ButcherTableau.stabNum_eq_det`, `TauCeti.ButcherTableau.stabDen_eq_det`: the two
  determinants of polynomial matrices.
* `TauCeti.ButcherTableau.eval_stabNum`, `TauCeti.ButcherTableau.eval_stabDen`: the values as
  determinants of complex matrices, and `TauCeti.ButcherTableau.eval_zero_stabNum`,
  `TauCeti.ButcherTableau.eval_zero_stabDen`: both are `1` at `0`, as is the numerator over `ℝ`
  (`TauCeti.ButcherTableau.eval_zero_realStabNum`).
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

/-- The **numerator of the stability function over `ℝ`**, the polynomial `det (1 - X A + X 𝟙 bᵀ)`,
written as the reversed characteristic polynomial of `A - 𝟙 bᵀ`. Its image over `ℂ` is
`stabNum`. -/
noncomputable def realStabNum : ℝ[X] := (T.A - vecMulVec 1 T.b).charpolyRev

/-- The real numerator as a reversed characteristic polynomial. -/
theorem realStabNum_def : T.realStabNum = (T.A - vecMulVec 1 T.b).charpolyRev :=
  (rfl)

/-- The numerator over `ℝ` has value `1` at `0`. -/
@[simp]
theorem eval_zero_realStabNum : T.realStabNum.eval 0 = 1 := by
  rw [realStabNum_def, eval_charpolyRev]

/-- The **numerator of the stability function**, the polynomial `det (1 - X A + X 𝟙 bᵀ)` over `ℂ`,
obtained by extending the coefficients of `realStabNum`. -/
noncomputable def stabNum : ℂ[X] :=
  T.realStabNum.map Complex.ofRealHom

/-- The **denominator of the stability function**, the polynomial `det (1 - X A)` over `ℂ`. -/
noncomputable def stabDen : ℂ[X] :=
  (T.A.map ((↑) : ℝ → ℂ)).charpolyRev

/-- The complex numerator is the image of the real numerator. -/
theorem stabNum_eq_map_realStabNum : T.stabNum = T.realStabNum.map Complex.ofRealHom :=
  (rfl)

/-- The numerator as a reversed characteristic polynomial over `ℂ`. -/
theorem stabNum_eq_charpolyRev :
    T.stabNum = (T.A.map ((↑) : ℝ → ℂ) - vecMulVec 1 fun j ↦ (T.b j : ℂ)).charpolyRev := by
  rw [stabNum_eq_map_realStabNum, realStabNum_def, ← charpolyRev_map, map_sub_vecMulVec_one,
    funext Complex.ofRealHom_eq_coe, Function.comp_def]

/-- Unfolding `stabDen`. -/
theorem stabDen_def : T.stabDen = (T.A.map ((↑) : ℝ → ℂ)).charpolyRev :=
  (rfl)

/-- The denominator is the image over `ℂ` of the reversed characteristic polynomial of `A`, the
denominator over `ℝ`. -/
theorem stabDen_eq_map_charpolyRev : T.stabDen = T.A.charpolyRev.map Complex.ofRealHom := by
  rw [stabDen_def, ← charpolyRev_map, funext Complex.ofRealHom_eq_coe]

/-- The numerator of the stability function is the determinant `det (1 - X A + X 𝟙 bᵀ)` of a
matrix of polynomials. -/
theorem stabNum_eq_det :
    T.stabNum = (1 - (X : ℂ[X]) • T.A.map (fun a ↦ C (a : ℂ)) +
      (X : ℂ[X]) • vecMulVec (fun _ ↦ 1) fun j ↦ C (T.b j : ℂ)).det := by
  rw [stabNum_eq_charpolyRev, charpolyRev, map_sub_vecMulVec_one, Matrix.map_map, smul_sub, sub_add]
  simp only [Function.comp_def, Pi.one_def]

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
  rw [stabNum_eq_charpolyRev, eval_charpolyRev_eq_det_one_sub_smul, h, smul_vecMulVec,
    smul_sub, sub_add]

/-- The value of the denominator of the stability function at `z` is `det (1 - z A)`. -/
theorem eval_stabDen (z : ℂ) : T.stabDen.eval z = (1 - z • T.A.map ((↑) : ℝ → ℂ)).det := by
  rw [stabDen_def, eval_charpolyRev_eq_det_one_sub_smul]

/-- The numerator of the stability function has value `1` at `0`. -/
@[simp]
theorem eval_zero_stabNum : T.stabNum.eval 0 = 1 := by
  rw [stabNum_eq_charpolyRev, eval_charpolyRev]

/-- The denominator of the stability function has value `1` at `0`. -/
@[simp]
theorem eval_zero_stabDen : T.stabDen.eval 0 = 1 := by
  rw [stabDen_def, eval_charpolyRev]

/-- The numerator of the stability function of a tableau with `s` stages has degree at most `s`. -/
theorem natDegree_stabNum_le : T.stabNum.natDegree ≤ s := by
  rw [stabNum_eq_charpolyRev]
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

/-- At a root of the denominator, the stability function takes the value `1`. -/
theorem stabilityFunction_of_eval_stabDen_eq_zero {z : ℂ} (hz : T.stabDen.eval z = 0) :
    T.stabilityFunction z = 1 := by
  rw [eval_stabDen] at hz
  exact T.stabilityFunction_of_det_eq_zero hz

/-- A nilpotent stage matrix gives the constant denominator `1`. -/
theorem stabDen_eq_one_of_isNilpotent (hA : IsNilpotent T.A) : T.stabDen = 1 := by
  have hM : IsNilpotent (T.A.map ((↑) : ℝ → ℂ)) := hA.map Complex.ofRealHom.mapMatrix
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp (isUnit_charpolyRev_of_isNilpotent hM)
  have hc1 : c = 1 := by simpa using congrArg (eval 0) hc
  rw [stabDen_def, ← hc, hc1, map_one]

/-- With constant denominator `1`, the stability function is the polynomial `stabNum`. -/
theorem stabilityFunction_eq_eval_stabNum_of_stabDen_eq_one (h : T.stabDen = 1) (z : ℂ) :
    T.stabilityFunction z = T.stabNum.eval z := by
  have hQ : T.stabDen.eval z = 1 := by rw [h, eval_one]
  rw [stabilityFunction_eq_eval_stabNum_div_eval_stabDen (hQ ▸ one_ne_zero), hQ, div_one]

/-- For an explicit tableau the denominator of the stability function is the constant `1`. -/
@[simp]
theorem stabDen_eq_one_of_isExplicit (hT : T.IsExplicit) : T.stabDen = 1 :=
  stabDen_eq_one_of_isNilpotent ⟨s, hT.pow_eq_zero⟩

/-- The stability function of an explicit tableau is the polynomial `stabNum`. -/
theorem stabilityFunction_eq_eval_stabNum_of_isExplicit (hT : T.IsExplicit) (z : ℂ) :
    T.stabilityFunction z = T.stabNum.eval z :=
  stabilityFunction_eq_eval_stabNum_of_stabDen_eq_one (stabDen_eq_one_of_isExplicit hT) z

end TauCeti.ButcherTableau
