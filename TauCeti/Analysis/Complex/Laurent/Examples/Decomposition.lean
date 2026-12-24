/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Laurent.IsolatedSingularity
import TauCeti.Analysis.SpecialFunctions.Exp.Laurent

/-!
# Checks for Laurent decompositions and isolated singularities

* The function `1 / (z (z - 1))` has different Laurent coefficients about `0` on the annuli
  `0 < |z| < 1` and `1 < |z| < ∞`: the coefficients depend on the annulus, not only on the
  function and the center.
* The function `z⁻³ + z` has a pole of order `3` at `0`, although only one of its negative-degree
  coefficients is nonzero: the meromorphic order `-3` is the least degree with a nonzero
  coefficient, and the order of the pole is its negative, not a count of coefficients.
* The function `exp (1 / z)` is not meromorphic at `0`, since all its negative-degree coefficients
  are nonzero.
-/

public section

open Complex Set Metric
open scoped ENNReal Nat

namespace TauCeti

/-- On `0 < |z| < 1`, the coefficients of `1 / (z (z - 1))` are `-1` in degrees at least `-1` and
`0` in lower degrees. -/
example {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (n : ℤ) :
    circleLaurentCoeff (fun z ↦ (z * (z - 1))⁻¹) 0 ρ n = if -1 ≤ n then -1 else 0 := by
  have h : HasLaurentSeriesOnAnnulus (fun z : ℂ ↦ (z * (z - 1))⁻¹)
      (fun n ↦ if -1 ≤ n then -1 else 0) 0 0 1 := by
    have hg : HasLaurentSeriesOnAnnulus ((fun z : ℂ ↦ -(1 - z)⁻¹) + 0)
        (fun n ↦ if 0 ≤ n then -1 else 0) 0 0 1 := by
      refine hasLaurentSeriesOnAnnulus_of_hasSum_of_hasSum le_rfl (by simp) (fun w hw ↦ ?_)
        fun w _ ↦ ?_
      · have hw1 : ‖w‖ < 1 := by simpa [← ENNReal.ofReal_one, eball_ofReal] using hw.1
        simpa using (hasSum_geometric_of_norm_lt_one hw1).neg
      · convert hasSum_zero with k
        rw [ite_eq_right (by omega), smul_zero]
    have hg' := (hg.sub_zpow_smul_series (-1)).congr (g := fun z : ℂ ↦ (z * (z - 1))⁻¹)
      fun z _ ↦ by simp only [sub_zero, zpow_neg_one, Pi.add_apply, Pi.zero_apply, add_zero,
        smul_eq_mul, mul_inv, ← inv_neg, neg_sub]
    simpa only [sub_neg_eq_add, ← neg_le_iff_add_nonneg] using hg'
  exact h.circleLaurentCoeff_eq hρ (by simpa using hρ1) n

/-- On `1 < |z|`, the coefficients of `1 / (z (z - 1))` are `1` in degrees at most `-2` and `0` in
higher degrees. -/
example {ρ : ℝ} (hρ : 1 < ρ) (n : ℤ) :
    circleLaurentCoeff (fun z ↦ (z * (z - 1))⁻¹) 0 ρ n = if n ≤ -2 then 1 else 0 := by
  have h : HasLaurentSeriesOnAnnulus (0 + fun z : ℂ ↦ (z * (z - 1))⁻¹)
      (fun n ↦ if n ≤ -2 then 1 else 0) 0 1 ⊤ := by
    refine hasLaurentSeriesOnAnnulus_of_hasSum_of_hasSum zero_le_one ENNReal.ofReal_lt_top
      (fun w _ ↦ ?_) fun w hw ↦ ?_
    · convert hasSum_zero with k
      rw [ite_eq_right (by omega), smul_zero]
    · have hw1 : 1 < ‖w‖ := by simpa using hw.2
      have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw1)
      have hw2 : w - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [h] at hw1
      -- The term of degree `-1` vanishes; the others form a geometric series in `w⁻¹`.
      rw [← hasSum_nat_add_iff' 1]
      convert (hasSum_geometric_of_norm_lt_one (ξ := w⁻¹)
        (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw1)).mul_left (w⁻¹ ^ 2) using 1
      · ext k
        rw [ite_eq_left (by push_cast; omega), sub_zero, smul_eq_mul, mul_one, ← pow_add, inv_pow,
          ← zpow_natCast, ← zpow_neg]
        congr 1
        push_cast
        ring
      · rw [Finset.sum_range_one, ite_eq_right (by omega), smul_zero, sub_zero]
        field_simp
  simpa only [zero_add] using h.circleLaurentCoeff_eq hρ ENNReal.ofReal_lt_top n

/-- The function `z⁻³ + z` has a pole of order `3` at `0`. -/
example : meromorphicOrderAt (fun z : ℂ ↦ z ^ (-3 : ℤ) + z) 0 = (-3 : ℤ) := by
  have h := (HasLaurentSeriesOnAnnulus.sub_zpow_smul (1 : ℂ) 0 (-3) le_rfl
    (by simp : ENNReal.ofReal 0 < ⊤)).add
      (HasLaurentSeriesOnAnnulus.sub_zpow_smul (1 : ℂ) 0 1 le_rfl (by simp))
  have h' := (h.meromorphicAt_and_meromorphicOrderAt_eq_iff (m := -3)).2
    ⟨by norm_num, fun n hn ↦ by rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]⟩
  simpa using h'.2

/-- The function `exp (1 / z)` has an essential singularity at `0`. -/
example : ¬ MeromorphicAt (fun z : ℂ ↦ exp (1 / z)) 0 := by
  have h := hasLaurentSeriesOnAnnulus_expLaurentCoeff 0 1
  simp only [zero_mul, zero_add] at h
  rw [h.meromorphicAt_iff_finite]
  have hne : {k : ℕ | expLaurentCoeff 0 1 (-((k : ℤ) + 1)) ≠ 0} = univ := by
    refine eq_univ_of_forall fun k ↦ ?_
    rw [mem_ofPred_eq, expLaurentCoeff_neg, expLaurentCoeff_def, tsum_eq_single 0]
    · simp [Nat.factorial_ne_zero, show (-1 + -(k : ℤ)).toNat = 0 by omega]
    · intro s hs
      simp [hs]
  rw [hne]
  exact infinite_univ

end TauCeti
