/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Units
public import TauCeti.NumberTheory.NahmSeries.FormalSeries.Basic
import Mathlib.Tactic.FinCases

/-!
# The formal Nahm series over `ℚ(q)` and its first coefficients for `A = 3`

The `q`-difference system of the formal Nahm series holds over the rational function field `ℚ(q)`
for every symmetric integral matrix. The remaining examples evaluate exponents and coefficients:

* for `A = -1` the exponent at `n = 2` is `-3`, so negative powers of `q` occur;
* for `A = !![0, 1; 0, 0]` and `n = (1, 1)` the numerator of the exponent is `1`, so the exponent
  identity fails without symmetry;
* for `A = 3` and `q = 2` the coefficients of `1`, `t` and `t ^ 2` are `1`, `8` and `512 / 3`.

## Main results

* `TauCeti.Examples.formalNahmSeries_ratFunc_qDifference`: the `q`-difference system over `ℚ(q)`.
* `TauCeti.Examples.coeff_one_formalNahmSeries_three`,
  `TauCeti.Examples.coeff_two_formalNahmSeries_three`: the coefficients for `A = 3`, `q = 2`.
-/

public section

open Matrix MvPowerSeries

namespace TauCeti.Examples

/-- The `q`-difference system of the formal Nahm series over the rational function field `ℚ(q)`. -/
theorem formalNahmSeries_ratFunc_qDifference {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : (RatFunc ℚ)ˣ} (hq : (q : RatFunc ℚ) = RatFunc.X)
    (j : ι) :
    formalNahmSeries A q - torusScale q (Pi.single j 1) (formalNahmSeries A q) =
      C (((-q) ^ A j j : (RatFunc ℚ)ˣ) : RatFunc ℚ) * X j *
        torusScale q (A.col j) (formalNahmSeries A q) :=
  formalNahmSeries_qDifference hA (fun n ↦ hq ▸ RatFunc.isUnit_one_sub_X_pow_succ n) j

/-- For `A = -1` the exponent at `n = 2` is `-3`. -/
theorem formalExponent_neg_one_two : formalExponent !![(-1 : ℤ)] ![2] = -3 := by
  rw [formalExponent_def]
  decide

/-- For the nonsymmetric matrix `!![0, 1; 0, 0]` the numerator of the exponent at `(1, 1)` is `1`,
which is not twice the exponent. -/
theorem formalExponent_zero_one_zero_zero_one_one :
    ![1, 1] ⬝ᵥ !![(0 : ℤ), 1; 0, 0] *ᵥ ![1, 1] + !![(0 : ℤ), 1; 0, 0].diag ⬝ᵥ ![1, 1] = 1 ∧
      formalExponent !![(0 : ℤ), 1; 0, 0] ![1, 1] = 0 := by
  rw [formalExponent_def]
  decide

/-- For `A = 3` and `q = 2` the coefficient of `t` is `8`. -/
theorem coeff_one_formalNahmSeries_three {q : ℚˣ} (hq : (q : ℚ) = 2) :
    coeff (Finsupp.single 0 1) (formalNahmSeries !![(3 : ℤ)] q) = 8 := by
  have hn : (fun i : Fin 1 ↦ ((Finsupp.single 0 1 : Fin 1 →₀ ℕ) i : ℤ)) = ![1] := by
    ext i; fin_cases i; simp
  have he : formalExponent !![(3 : ℤ)] ![1] = 3 := by rw [formalExponent_def]; decide
  have hd : !![(3 : ℤ)].diag ⬝ᵥ ![1] = 3 := by decide
  rw [coeff_formalNahmSeries, hn, he, hd]
  norm_num [qPochhammer_def, hq, Finset.prod_range_succ, Units.val_zpow_eq_zpow_val]

/-- For `A = 3` and `q = 2` the coefficient of `t ^ 2` is `512 / 3`. -/
theorem coeff_two_formalNahmSeries_three {q : ℚˣ} (hq : (q : ℚ) = 2) :
    coeff (Finsupp.single 0 2) (formalNahmSeries !![(3 : ℤ)] q) = 512 / 3 := by
  have hn : (fun i : Fin 1 ↦ ((Finsupp.single 0 2 : Fin 1 →₀ ℕ) i : ℤ)) = ![2] := by
    ext i; fin_cases i; simp
  have he : formalExponent !![(3 : ℤ)] ![2] = 9 := by rw [formalExponent_def]; decide
  have hd : !![(3 : ℤ)].diag ⬝ᵥ ![2] = 6 := by decide
  rw [coeff_formalNahmSeries, hn, he, hd]
  norm_num [qPochhammer_def, hq, Finset.prod_range_succ, Units.val_zpow_eq_zpow_val]

end TauCeti.Examples
