/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.FormalSeries.Residue
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Residue potentials of small matrices

The residue potential `V_A` of a `1 × 1` matrix `a` is a power series in one variable `t`. It starts
`V_3 = t + 5 t ^ 2 / 4 + ⋯` for `a = 3` and `V_{-1} = t - 3 t ^ 2 / 4 + ⋯` for `a = -1`.

For `A = !![2, 1; 1, 1]` the coefficient of `t₀ t₁` is `-1`. It would be `0` if the off-diagonal
entries were ignored.

At the primitive second root of unity `-1` the coefficient of `t ^ 2` in the logarithm of the formal
Nahm series has the residue `-1/4` for `a = 3` and `1/4` for `a = 0`.

## Main results

* `TauCeti.Examples.coeff_nahmResiduePotential_three`,
  `TauCeti.Examples.coeff_nahmResiduePotential_neg_one`: the first two coefficients for `a = 3` and
  `a = -1`.
* `TauCeti.Examples.coeff_nahmResiduePotential_two_one_one_one`: the mixed coefficient.
* `TauCeti.Examples.coeff_neg_one_coeff_logOf_formalNahmSeries_three`,
  `TauCeti.Examples.coeff_neg_one_coeff_logOf_formalNahmSeries_zero`: the residues at `q = -1`.
-/

public section

open Matrix MvPowerSeries
open scoped LaurentSeries

namespace TauCeti.Examples

private theorem isSymm_of_unit (a : ℤ) : (of fun _ _ : Unit ↦ a).IsSymm :=
  IsSymm.ext fun _ _ ↦ rfl

/-- `V_3 = t + 5 t ^ 2 / 4 + ⋯`. -/
theorem coeff_nahmResiduePotential_three :
    coeff (Finsupp.single () 1) (nahmResiduePotential ℚ (of fun _ _ : Unit ↦ (3 : ℤ))) = 1 ∧
      coeff (Finsupp.single () 2) (nahmResiduePotential ℚ (of fun _ _ : Unit ↦ (3 : ℤ))) =
        5 / 4 := by
  rw [coeff_single_nahmResiduePotential,
    coeff_single_two_nahmResiduePotential,
    nahmSign_eq_neg_one_of_odd (by simp [Int.odd_iff])]
  norm_num

/-- `V_{-1} = t - 3 t ^ 2 / 4 + ⋯`: the matrix need not be nonnegative. -/
theorem coeff_nahmResiduePotential_neg_one :
    coeff (Finsupp.single () 1) (nahmResiduePotential ℚ (of fun _ _ : Unit ↦ (-1 : ℤ))) = 1 ∧
      coeff (Finsupp.single () 2) (nahmResiduePotential ℚ (of fun _ _ : Unit ↦ (-1 : ℤ))) =
        -3 / 4 := by
  rw [coeff_single_nahmResiduePotential,
    coeff_single_two_nahmResiduePotential,
    nahmSign_eq_neg_one_of_odd (by simp)]
  norm_num

/-- For `A = !![2, 1; 1, 1]` the coefficient of `t₀ t₁` in the residue potential is `-1`. -/
theorem coeff_nahmResiduePotential_two_one_one_one :
    coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (nahmResiduePotential ℚ !![(2 : ℤ), 1; 1, 1]) = -1 := by
  have hA : !![(2 : ℤ), 1; 1, 1].IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [coeff_single_add_single_nahmResiduePotential hA (by decide)]
  simp [nahmSign_apply]

/-- For `a = 3` the coefficient of `t ^ 2` in `log F(t, -1 + x)` has the residue `-1/4`. -/
theorem coeff_neg_one_coeff_logOf_formalNahmSeries_three {q : ℚ⸨X⸩ˣ}
    (hq : (q : ℚ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C (-1) + PowerSeries.X)) :
    (coeff (Finsupp.single () 2)
      (logOf (formalNahmSeries (of fun _ _ : Unit ↦ (3 : ℤ)) q))).coeff (-1) = -1 / 4 := by
  have hexp : (Finsupp.single () 2 : Unit →₀ ℕ) = 2 • Finsupp.single () 1 := by simp
  rw [coeff_neg_one_coeff_logOf_formalNahmSeries (isSymm_of_unit 3) two_ne_zero
    ((IsPrimitiveRoot.neg_one 0 (by norm_num)).isRoot_cyclotomic two_pos) hq, hexp,
    coeff_expand_smul, coeff_nahmResiduePotential_three.1]
  norm_num

/-- For `a = 0` the coefficient of `t ^ 2` in `log F(t, -1 + x)` has the residue `1/4`. -/
theorem coeff_neg_one_coeff_logOf_formalNahmSeries_zero {q : ℚ⸨X⸩ˣ}
    (hq : (q : ℚ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C (-1) + PowerSeries.X)) :
    (coeff (Finsupp.single () 2)
      (logOf (formalNahmSeries (0 : Matrix Unit Unit ℤ) q))).coeff (-1) = 1 / 4 := by
  have hexp : (Finsupp.single () 2 : Unit →₀ ℕ) = 2 • Finsupp.single () 1 := by simp
  rw [coeff_neg_one_coeff_logOf_formalNahmSeries isSymm_zero two_ne_zero
    ((IsPrimitiveRoot.neg_one 0 (by norm_num)).isRoot_cyclotomic two_pos) hq, hexp,
    coeff_expand_smul, coeff_single_nahmResiduePotential, nahmSign_eq_one_of_even (by simp)]
  norm_num

end TauCeti.Examples
