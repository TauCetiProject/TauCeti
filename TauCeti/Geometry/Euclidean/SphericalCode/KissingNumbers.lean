/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.SphericalCode.LinearProgramming
import Mathlib.Data.List.GetD
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Geometry.Euclidean.SphericalCode.MinimalVectors
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.MinimalVectors
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Roots

/-!
# Kissing numbers in dimensions eight and twenty-four

Levenshtein and, independently, Odlyzko and Sloane determined the kissing numbers
in these dimensions. The linear programming polynomials are those of Henry Cohn,
*Packing, coding, and ground states*, Lecture 4, §4. The matching configurations come
from the minimal vectors of the E₈ and Leech lattices.

For any 240-point spherical code in ℝ⁸ with bound `1 / 2`,
`IsSphericalCode.inner_of_card_eq_240` determines the inner products of distinct
points and their multiplicities at each point; in particular the code is antipodal
(`IsSphericalCode.neg_mem_of_card_eq_240`). We use the equality case
(`IsSphericalCode.eval_eq_zero_of_zonalPolynomial_factorization_of_card_eq`) of the linear
programming bound of Delsarte, Goethals and Seidel, *Spherical codes and designs* (1977).

For any 196560-point spherical code in ℝ²⁴ with bound `1 / 2`,
`IsSphericalCode.inner_of_card_eq_196560` gives the six inner products of distinct
points and their multiplicities at each point, and such a code is antipodal as well
(`IsSphericalCode.neg_mem_of_card_eq_196560`).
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

open scoped InnerProductSpace in
-- Group the zonal sums at x by inner product, including the diagonal value 1.
private theorem sum_card_filter_mul_eval_zonalPolynomial {n d m N : ℕ} {c : ℕ → ℝ}
    {C : Finset (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} {T : Finset ℝ}
    (hunit : ∀ y ∈ C, ‖y‖ = 1) (hx : x ∈ C) (hcard : C.card = N)
    (hT : ∀ y ∈ C, x ≠ y → ⟪x, y⟫_ℝ ∈ T)
    (hsum : ∀ k, 1 ≤ k → k ≤ d → 0 < c k → ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 →
      ∑ y ∈ C, (zonalPolynomial n k).eval ⟪z, y⟫_ℝ = 0)
    (hm : m ≤ d) (hc : ∀ k, 1 ≤ k → k ≤ m → 0 < c k) :
    ∀ k ≤ m, ∑ t ∈ insert 1 T, (#{y ∈ C | ⟪x, y⟫_ℝ = t} : ℝ) *
      (zonalPolynomial n k).eval t = if k = 0 then (N : ℝ) else 0 := by
  have hmap (y) (hy : y ∈ C) : ⟪x, y⟫_ℝ ∈ insert 1 T := by
    by_cases hxy : x = y
    · subst y
      simp [hunit x hx]
    · exact mem_insert_of_mem (hT y hy hxy)
  intro k hk
  simp_rw [← nsmul_eq_mul, sum_card_filter_nsmul_eq_sum_comp hmap]
  rcases k.eq_zero_or_pos with rfl | hk₀
  · simp [hcard]
  · rw [ite_eq_right hk₀.ne']
    exact hsum k hk₀ (hk.trans hm) (hc k hk₀ hk) x (hunit x hx)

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

-- Group the diagonal with the four possible off-diagonal values. Degree four
-- gives a fifth equation, so we can solve for all multiplicities at once.
private theorem multiplicities_of_sum_zonalPolynomial_eight {a : ℝ → ℕ}
    (h : ∀ k ≤ 4, ∑ t ∈ ({1, -1, -1 / 2, 0, 1 / 2} : Finset ℝ),
      (a t : ℝ) * (zonalPolynomial 8 k).eval t = if k = 0 then 240 else 0) :
    a (-1) = 1 ∧ a (-1 / 2) = 56 ∧ a 0 = 126 ∧ a (1 / 2) = 56 := by
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  norm_num [zonalPolynomial_def, sum_range_succ, ascPochhammer_succ_eval] at h₀ h₁ h₂ h₃ h₄
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Nat.cast_injective (R := ℝ) <;>
    norm_num only <;> linarith only [h₀, h₁, h₂, h₃, h₄]

open scoped InnerProductSpace in
/-- In a 240-point spherical code in ℝ⁸ with bound `1 / 2`, the inner products between
distinct points are `-1`, `-1 / 2`, `0` and `1 / 2`. At each point their respective
multiplicities are `1`, `56`, `126` and `56`. -/
theorem IsSphericalCode.inner_of_card_eq_240 {C : Finset (EuclideanSpace ℝ (Fin 8))}
    (hC : IsSphericalCode C (1 / 2)) (hcard : C.card = 240) :
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ⟪x, y⟫_ℝ = -1 ∨ ⟪x, y⟫_ℝ = -1 / 2 ∨ ⟪x, y⟫_ℝ = 0 ∨ ⟪x, y⟫_ℝ = 1 / 2) ∧
      ∀ x ∈ C, (C.filter fun y ↦ ⟪x, y⟫_ℝ = -1).card = 1 ∧
        (C.filter fun y ↦ ⟪x, y⟫_ℝ = -1 / 2).card = 56 ∧
        (C.filter fun y ↦ ⟪x, y⟫_ℝ = 0).card = 126 ∧
        (C.filter fun y ↦ ⟪x, y⟫_ℝ = 1 / 2).card = 56 := by
  obtain ⟨hroot, hsum⟩ := hC.eval_eq_zero_of_zonalPolynomial_factorization_of_card_eq le_rfl
    sum_zonalCoeffEight_mul_eval_zonalPolynomial (fun _ _ hk ↦ (zonalCoeffEight_pos hk).le)
    (by norm_num [hcard])
  simp only [mul_eq_zero, sq_eq_zero_iff, add_eq_zero_iff_eq_neg, sub_eq_zero,
    ← neg_div, or_assoc] at hroot
  refine ⟨hroot, ?_⟩
  intro x hx
  apply multiplicities_of_sum_zonalPolynomial_eight
    (a := fun t ↦ (C.filter fun y ↦ ⟪x, y⟫_ℝ = t).card)
  refine sum_card_filter_mul_eval_zonalPolynomial (fun _ ↦ hC.norm_eq_one) hx hcard ?_ hsum
    (by decide) (fun _ _ hk ↦ zonalCoeffEight_pos (by omega))
  intro y hy hxy
  simpa only [mem_insert, mem_singleton] using hroot x hx y hy hxy

open scoped InnerProductSpace in
/-- A 240-point spherical code in ℝ⁸ with bound `1 / 2` is antipodal: with every point `x`
it contains `-x`. -/
theorem IsSphericalCode.neg_mem_of_card_eq_240 {C : Finset (EuclideanSpace ℝ (Fin 8))}
    (hC : IsSphericalCode C (1 / 2)) (hcard : C.card = 240) {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ C) : -x ∈ C := by
  have h : (C.filter fun y ↦ ⟪x, y⟫_ℝ = -1).card = 1 := ((hC.inner_of_card_eq_240 hcard).2 x hx).1
  obtain ⟨y, hy⟩ := card_pos.mp (h ▸ one_pos)
  exact (hC.neg_mem_iff_exists_inner_eq_neg_one (hC.norm_eq_one hx)).mpr ⟨y, mem_filter.mp hy⟩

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

-- The diagonal has multiplicity one. The first six moments then determine
-- the six off-diagonal multiplicities.
private theorem multiplicities_of_sum_zonalPolynomial_twentyFour {a : ℝ → ℕ}
    (hdiag : a 1 = 1)
    (h : ∀ k ≤ 5, ∑ t ∈ ({1, -1, -1 / 2, -1 / 4, 0, 1 / 4, 1 / 2} : Finset ℝ),
      (a t : ℝ) * (zonalPolynomial 24 k).eval t = if k = 0 then 196560 else 0) :
    a (-1) = 1 ∧ a (-1 / 2) = 4600 ∧ a (-1 / 4) = 47104 ∧ a 0 = 93150 ∧
      a (1 / 4) = 47104 ∧ a (1 / 2) = 4600 := by
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  have h₅ := h 5 (by decide)
  norm_num [hdiag, zonalPolynomial_def, sum_range_succ, ascPochhammer_succ_eval]
    at h₀ h₁ h₂ h₃ h₄ h₅
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Nat.cast_injective (R := ℝ) <;>
    norm_num only <;> linarith only [h₀, h₁, h₂, h₃, h₄, h₅]

open scoped InnerProductSpace in
/-- In a 196560-point spherical code in ℝ²⁴ with bound `1 / 2`, the inner products between
distinct points are `-1`, `-1 / 2`, `-1 / 4`, `0`, `1 / 4` and `1 / 2`. At each point their
respective multiplicities are `1`, `4600`, `47104`, `93150`, `47104` and `4600`. -/
theorem IsSphericalCode.inner_of_card_eq_196560 {C : Finset (EuclideanSpace ℝ (Fin 24))}
    (hC : IsSphericalCode C (1 / 2)) (hcard : C.card = 196560) :
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ⟪x, y⟫_ℝ = -1 ∨ ⟪x, y⟫_ℝ = -1 / 2 ∨ ⟪x, y⟫_ℝ = -1 / 4 ∨ ⟪x, y⟫_ℝ = 0 ∨
        ⟪x, y⟫_ℝ = 1 / 4 ∨ ⟪x, y⟫_ℝ = 1 / 2) ∧
      ∀ x ∈ C, (C.filter fun y ↦ ⟪x, y⟫_ℝ = -1).card = 1 ∧
        (C.filter fun y ↦ ⟪x, y⟫_ℝ = -1 / 2).card = 4600 ∧
        (C.filter fun y ↦ ⟪x, y⟫_ℝ = -1 / 4).card = 47104 ∧
        (C.filter fun y ↦ ⟪x, y⟫_ℝ = 0).card = 93150 ∧
        (C.filter fun y ↦ ⟪x, y⟫_ℝ = 1 / 4).card = 47104 ∧
        (C.filter fun y ↦ ⟪x, y⟫_ℝ = 1 / 2).card = 4600 := by
  obtain ⟨hroot, hsum⟩ := hC.eval_eq_zero_of_zonalPolynomial_factorization_of_card_eq le_rfl
    sum_zonalCoeffTwentyFour_mul_eval_zonalPolynomial
    (fun _ _ hk ↦ (zonalCoeffTwentyFour_pos hk).le) (by norm_num [hcard])
  simp only [mul_eq_zero, sq_eq_zero_iff, add_eq_zero_iff_eq_neg, sub_eq_zero,
    ← neg_div, or_assoc] at hroot
  refine ⟨hroot, ?_⟩
  intro x hx
  apply multiplicities_of_sum_zonalPolynomial_twentyFour
    (a := fun t ↦ (C.filter fun y ↦ ⟪x, y⟫_ℝ = t).card)
  · refine card_eq_one_iff_existsUnique.mpr ⟨x, by simp [hx, hC.norm_eq_one hx], ?_⟩
    intro y hy
    obtain ⟨hyC, hxy⟩ := mem_filter.mp hy
    exact ((inner_eq_one_iff_of_norm_eq_one (hC.norm_eq_one hx) (hC.norm_eq_one hyC)).mp hxy).symm
  · refine sum_card_filter_mul_eval_zonalPolynomial (fun _ ↦ hC.norm_eq_one) hx hcard ?_ hsum
      (by decide) (fun _ _ hk ↦ zonalCoeffTwentyFour_pos (by omega))
    intro y hy hxy
    simpa only [mem_insert, mem_singleton] using hroot x hx y hy hxy

open scoped InnerProductSpace in
/-- A 196560-point spherical code in ℝ²⁴ with bound `1 / 2` is antipodal: with every point `x`
it contains `-x`. -/
theorem IsSphericalCode.neg_mem_of_card_eq_196560 {C : Finset (EuclideanSpace ℝ (Fin 24))}
    (hC : IsSphericalCode C (1 / 2)) (hcard : C.card = 196560) {x : EuclideanSpace ℝ (Fin 24)}
    (hx : x ∈ C) : -x ∈ C := by
  have h : (C.filter fun y ↦ ⟪x, y⟫_ℝ = -1).card = 1 :=
    ((hC.inner_of_card_eq_196560 hcard).2 x hx).1
  obtain ⟨y, hy⟩ := card_pos.mp (h ▸ one_pos)
  exact (hC.neg_mem_iff_exists_inner_eq_neg_one (hC.norm_eq_one hx)).mpr ⟨y, mem_filter.mp hy⟩

end TauCeti
