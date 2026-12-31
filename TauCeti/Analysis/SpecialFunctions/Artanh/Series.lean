/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.RingTheory.PowerSeries.Kaluza
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# The power series of `artanh x` and of `x / artanh x`

The power series of `artanh x` at the origin is `∑ x ^ (2 i + 1) / (2 i + 1)`. As a power series in
`x ^ 2`, `artanh x / x = ∑ (x ^ 2) ^ i / (2 i + 1)` has positive strictly log-convex coefficients,
so by Kaluza's lemma the even power series of `x / artanh x` has the constant coefficient `1`, and
its other even coefficients are negative: `x / artanh x = 1 - x ^ 2 / 3 - 4 x ^ 4 / 45 - ⋯`.
Both series are defined over every field, the signs hold over every linearly ordered field.

## Main definitions

* `TauCeti.artanhSeries`: the power series of `artanh x`.
* `TauCeti.divArtanhSeries`: the power series of `x / artanh x`.

## Main results

* `TauCeti.isBigO_artanh_sub_eval_trunc`: the truncations of `artanhSeries` are the Taylor
  polynomials of `artanh` at the origin.
* `TauCeti.artanhSeries_mul_divArtanhSeries`: the product of the two series is `X`.
* `TauCeti.coeff_divArtanhSeries_neg`: the even coefficients of `divArtanhSeries`, except the
  constant one, are negative.
-/

public section

open Asymptotics Finset Topology
open scoped Polynomial PowerSeries

namespace TauCeti

variable (K : Type*) [Field K]

/-- The power series of `artanh` at the origin, `∑ X ^ (2 i + 1) / (2 i + 1)`. -/
noncomputable def artanhSeries : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Odd n then (n : K)⁻¹ else 0

/-- The coefficient of `X ^ n` in the power series of `artanh` is `1 / n` for odd `n`, and `0` for
even `n`. -/
@[simp]
theorem coeff_artanhSeries (n : ℕ) :
    PowerSeries.coeff n (artanhSeries K) = if Odd n then (n : K)⁻¹ else 0 :=
  PowerSeries.coeff_mk _ _

/-- The power series of `artanh` has no constant term. -/
@[simp]
theorem constantCoeff_artanhSeries : PowerSeries.constantCoeff (artanhSeries K) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_artanhSeries]
  simp

-- The power series of `artanh x / x` in the variable `x ^ 2`.
private noncomputable def artanhDivSeries : K⟦X⟧ :=
  PowerSeries.mk fun i ↦ (2 * i + 1 : K)⁻¹

private theorem artanhSeries_eq :
    artanhSeries K = PowerSeries.X * PowerSeries.expand 2 two_ne_zero (artanhDivSeries K) := by
  ext n
  rw [coeff_artanhSeries]
  rcases n with _ | n
  · simp
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand]
  by_cases hn : 2 ∣ n
  · obtain ⟨i, rfl⟩ := hn
    simp [artanhDivSeries]
  · rw [ite_eq_right hn, ite_eq_right (by grind)]

private theorem artanhDivSeries_mul_inv : artanhDivSeries K * (artanhDivSeries K)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [artanhDivSeries])

/-- The power series of `x / artanh x` at the origin. -/
noncomputable def divArtanhSeries : K⟦X⟧ :=
  PowerSeries.expand 2 two_ne_zero (artanhDivSeries K)⁻¹

/-- The constant coefficient of the power series of `x / artanh x` is `1`. -/
@[simp]
theorem constantCoeff_divArtanhSeries :
    PowerSeries.constantCoeff (divArtanhSeries K) = 1 := by
  simp [divArtanhSeries, artanhDivSeries]

/-- The series `divArtanhSeries` is the quotient of `X` by the power series of `artanh`. -/
@[simp]
theorem artanhSeries_mul_divArtanhSeries :
    artanhSeries K * divArtanhSeries K = PowerSeries.X := by
  rw [artanhSeries_eq, divArtanhSeries, mul_assoc, ← map_mul, artanhDivSeries_mul_inv, map_one,
    mul_one]

variable {K} in
/-- The odd coefficients of the power series of `x / artanh x` vanish. -/
@[simp]
theorem coeff_divArtanhSeries_of_odd {n : ℕ} (hn : Odd n) :
    PowerSeries.coeff n (divArtanhSeries K) = 0 := by
  rw [divArtanhSeries, PowerSeries.coeff_expand, ite_eq_right (by grind)]

variable {K} in
/-- The even coefficients of the power series of `x / artanh x`, except the constant one, are
negative, over every linearly ordered field. -/
theorem coeff_divArtanhSeries_neg [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (hn : Even n) (hn₀ : n ≠ 0) :
    PowerSeries.coeff n (divArtanhSeries K) < 0 := by
  rw [divArtanhSeries, PowerSeries.coeff_expand, ite_eq_left hn.two_dvd]
  refine PowerSeries.coeff_neg_of_mul_eq_one_of_sq_lt (fun j ↦ ?_) (fun j ↦ ?_)
    (artanhDivSeries_mul_inv K) (by grind)
  · simp only [artanhDivSeries, PowerSeries.coeff_mk]
    positivity
  · simp only [artanhDivSeries, PowerSeries.coeff_mk]
    push_cast
    rw [inv_pow, ← mul_inv]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)

/-- The truncations of `artanhSeries` are the Taylor polynomials of `artanh` at the origin. -/
theorem isBigO_artanh_sub_eval_trunc (N : ℕ) :
    (fun x : ℝ ↦ Real.artanh x - (PowerSeries.trunc N (artanhSeries ℝ)).eval x) =O[𝓝 0]
      fun x ↦ x ^ N := by
  set P : ℝ[X] := ∑ i ∈ range N, Polynomial.C (2 * i + 1 : ℝ)⁻¹ * Polynomial.X ^ (2 * i + 1) with hP
  have hcoeff : PowerSeries.trunc N (P : ℝ⟦X⟧) = PowerSeries.trunc N (artanhSeries ℝ) := by
    refine PowerSeries.trunc_eq_trunc_iff.2 fun n hn ↦ ?_
    rw [Polynomial.coeff_coe, coeff_artanhSeries, hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hodd
    · obtain ⟨i, rfl⟩ := hodd
      rw [Finset.sum_eq_single i (fun l _ hl ↦ ite_eq_right (by lia))
        (fun hi ↦ absurd (mem_range.2 (by lia)) hi)]
      simp
    · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by grind)
  have hpow : (fun x : ℝ ↦ x ^ (2 * N + 1)) =O[𝓝 0] fun x ↦ x ^ N :=
    (isLittleO_pow_pow (by lia : N < 2 * N + 1)).isBigO
  refine (((Real.isBigO_artanh_sub_sum_range N).trans hpow).add
    (Polynomial.isBigO_eval_sub_eval_trunc_coe (𝕜 := ℝ) (w := id) Filter.tendsto_id N P)).congr_left
      fun x ↦ ?_
  simp only [hcoeff, id]
  rw [hP, Polynomial.eval_finsetSum]
  simp [div_eq_inv_mul]

end TauCeti
