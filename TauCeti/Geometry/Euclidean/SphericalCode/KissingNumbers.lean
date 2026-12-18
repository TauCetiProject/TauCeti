/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.SphericalCode.LinearProgramming
import Mathlib.Data.List.GetD
import TauCeti.Geometry.Euclidean.SphericalCode.MinimalVectors
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.MinimalVectors
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Roots

/-!
# Kissing numbers in dimensions eight and twenty-four

Levenshtein and, independently, Odlyzko and Sloane determined the kissing numbers
in these dimensions. The linear programming polynomials are those of Henry Cohn,
*Packing, coding, and ground states*, Lecture 4, §4. The matching configurations come
from the minimal vectors of the E₈ and Leech lattices.
-/

public section

open Finset Polynomial

namespace TauCeti

open IntegralLattice

private theorem isGreatest_card_kissingConfiguration_of_zonalPolynomial
    {n d N : ℕ} {c : ℕ → ℝ} {g : ℝ → ℝ}
    (hex : ∃ S : Finset (EuclideanSpace ℝ (Fin n)), IsSphericalCode S (1 / 2) ∧ S.card = N)
    (hf : ∀ t, ∑ k ∈ range (d + 1), c k * (zonalPolynomial n k).eval t =
      (t + 1) * (g t) ^ 2 * (t - 1 / 2))
    (hc : ∀ k, 0 < k → k ≤ d → 0 ≤ c k) (hc0 : 0 < c 0)
    (hN : (g 1) ^ 2 / c 0 ≤ N) :
    IsGreatest {k : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
      IsKissingConfiguration S ∧ S.card = k} N := by
  simp_rw [exists_isKissingConfiguration_card_iff]
  refine ⟨hex, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  have hle := (hS.card_le_of_zonalPolynomial_factorization le_rfl hf hc hc0).trans hN
  exact_mod_cast hle

/-- The zonal coefficients of the linear programming polynomial
`(t + 1) (t + 1 / 2) ^ 2 t ^ 2 (t - 1 / 2)` in dimension eight. They vanish above degree six. -/
noncomputable def zonalCoeffEight (k : ℕ) : ℝ :=
  [3 / 320, 3 / 40, 15 / 64, 39 / 80, 399 / 640, 9 / 16, 33 / 128].getD k 0

/-- The zonal coefficients in dimension eight as an explicit list. -/
theorem zonalCoeffEight_def (k : ℕ) : zonalCoeffEight k =
    [3 / 320, 3 / 40, 15 / 64, 39 / 80, 399 / 640, 9 / 16, 33 / 128].getD k 0 := by
  rw [zonalCoeffEight]

/-- The constant zonal coefficient in dimension eight. -/
@[simp]
theorem zonalCoeffEight_zero : zonalCoeffEight 0 = 3 / 320 := by simp [zonalCoeffEight_def]

/-- The zonal coefficients in dimension eight are positive up to degree six. -/
theorem zonalCoeffEight_pos {k : ℕ} (hk : k ≤ 6) : 0 < zonalCoeffEight k := by
  interval_cases k <;> norm_num [zonalCoeffEight_def, List.getD]

/-- The zonal coefficients in dimension eight vanish above degree six. -/
@[simp]
theorem zonalCoeffEight_eq_zero_of_lt {k : ℕ} (hk : 6 < k) : zonalCoeffEight k = 0 := by
  rw [zonalCoeffEight_def, List.getD_eq_default]
  simpa using Nat.succ_le_of_lt hk

/-- The zonal expansion of the linear programming polynomial in dimension eight. -/
theorem sum_zonalCoeffEight_mul_eval_zonalPolynomial (t : ℝ) :
    ∑ k ∈ range (6 + 1), zonalCoeffEight k * (zonalPolynomial 8 k).eval t =
      (t + 1) * ((t + 1 / 2) * t) ^ 2 * (t - 1 / 2) := by
  norm_num [zonalCoeffEight_def, List.getD, zonalPolynomial_def, eval_finsetSum,
    sum_range_succ, ascPochhammer_succ_eval, Nat.factorial_succ]
  ring

/-- The kissing number in dimension eight is `240`: a kissing configuration
of that size exists, and none is larger. -/
theorem isGreatest_card_kissingConfiguration_eight :
    IsGreatest {k : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin 8)),
      IsKissingConfiguration S ∧ S.card = k} 240 := by
  refine isGreatest_card_kissingConfiguration_of_zonalPolynomial ?_
    sum_zonalCoeffEight_mul_eval_zonalPolynomial ?_ ?_ ?_
  · rw [← kissingNumber_typeE₈RootLattice]
    exact typeE₈RootLattice.exists_isSphericalCode_card_eq_kissingNumber
      isPosDef_typeE₈RootLattice (by simp)
  · exact fun k _ hk ↦ (zonalCoeffEight_pos hk).le
  · exact zonalCoeffEight_pos (Nat.zero_le _)
  · norm_num

/-- The zonal coefficients of the linear programming polynomial
`(t + 1) (t + 1 / 2) ^ 2 (t + 1 / 4) ^ 2 t ^ 2 (t - 1 / 4) ^ 2 (t - 1 / 2)` in dimension
twenty-four. They vanish above degree ten. -/
noncomputable def zonalCoeffTwentyFour (k : ℕ) : ℝ :=
  [15 / 1490944, 45 / 186368, 3795 / 1949696, 10005 / 905216, 3983025 / 101384192,
    56235 / 487424, 2040905 / 8716288, 270135 / 661504, 16675 / 34816, 150075 / 330752,
    310155 / 1323008].getD k 0

/-- The zonal coefficients in dimension twenty-four as an explicit list. -/
theorem zonalCoeffTwentyFour_def (k : ℕ) : zonalCoeffTwentyFour k =
    [15 / 1490944, 45 / 186368, 3795 / 1949696, 10005 / 905216, 3983025 / 101384192,
      56235 / 487424, 2040905 / 8716288, 270135 / 661504, 16675 / 34816, 150075 / 330752,
      310155 / 1323008].getD k 0 := by
  rw [zonalCoeffTwentyFour]

/-- The constant zonal coefficient in dimension twenty-four. -/
@[simp]
theorem zonalCoeffTwentyFour_zero : zonalCoeffTwentyFour 0 = 15 / 1490944 := by
  simp [zonalCoeffTwentyFour_def]

/-- The zonal coefficients in dimension twenty-four are positive up to degree ten. -/
theorem zonalCoeffTwentyFour_pos {k : ℕ} (hk : k ≤ 10) : 0 < zonalCoeffTwentyFour k := by
  interval_cases k <;> norm_num [zonalCoeffTwentyFour_def, List.getD]

/-- The zonal coefficients in dimension twenty-four vanish above degree ten. -/
@[simp]
theorem zonalCoeffTwentyFour_eq_zero_of_lt {k : ℕ} (hk : 10 < k) : zonalCoeffTwentyFour k = 0 := by
  rw [zonalCoeffTwentyFour_def, List.getD_eq_default]
  simpa using Nat.succ_le_of_lt hk

/-- The zonal expansion of the linear programming polynomial in dimension twenty-four. -/
theorem sum_zonalCoeffTwentyFour_mul_eval_zonalPolynomial (t : ℝ) :
    ∑ k ∈ range (10 + 1), zonalCoeffTwentyFour k * (zonalPolynomial 24 k).eval t =
      (t + 1) * ((t + 1 / 2) * (t + 1 / 4) * t * (t - 1 / 4)) ^ 2 * (t - 1 / 2) := by
  norm_num [zonalCoeffTwentyFour_def, List.getD, zonalPolynomial_def, eval_finsetSum,
    sum_range_succ, ascPochhammer_succ_eval, Nat.factorial_succ]
  ring

/-- The kissing number in dimension twenty-four is `196560`: a kissing configuration
of that size exists, and none is larger. -/
theorem isGreatest_card_kissingConfiguration_twentyFour :
    IsGreatest {k : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin 24)),
      IsKissingConfiguration S ∧ S.card = k} 196560 := by
  refine isGreatest_card_kissingConfiguration_of_zonalPolynomial ?_
    sum_zonalCoeffTwentyFour_mul_eval_zonalPolynomial ?_ ?_ ?_
  · rw [← kissingNumber_leechLattice]
    exact leechLattice.exists_isSphericalCode_card_eq_kissingNumber isPosDef_leechLattice (by simp)
  · exact fun k _ hk ↦ (zonalCoeffTwentyFour_pos hk).le
  · exact zonalCoeffTwentyFour_pos (Nat.zero_le _)
  · norm_num

end TauCeti
