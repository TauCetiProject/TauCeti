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

/-!
# The power series of `artanh x` and of `x / artanh x`

The power series of `artanh x` at the origin is `∑ x ^ (2 i + 1) / (2 i + 1)`. As a power series in
`x ^ 2`, `artanh x / x = ∑ (x ^ 2) ^ i / (2 i + 1)` has positive strictly log-convex coefficients,
so by Kaluza's lemma the even power series of `x / artanh x` has the constant coefficient `1`, and
its other even coefficients are negative: `x / artanh x = 1 - x ^ 2 / 3 - 4 x ^ 4 / 45 - ⋯`.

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

/-- The power series of `artanh` at the origin, `∑ X ^ (2 i + 1) / (2 i + 1)`. -/
noncomputable def artanhSeries : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Odd n then (n : ℝ)⁻¹ else 0

/-- The coefficient of `X ^ n` in the power series of `artanh` is `1 / n` for odd `n`, and `0` for
even `n`. -/
theorem coeff_artanhSeries (n : ℕ) :
    PowerSeries.coeff n artanhSeries = if Odd n then (n : ℝ)⁻¹ else 0 :=
  PowerSeries.coeff_mk _ _

-- The power series of `artanh x / x` in the variable `x ^ 2`.
private noncomputable def artanhDivSeries : ℝ⟦X⟧ :=
  PowerSeries.mk fun i ↦ (2 * i + 1 : ℝ)⁻¹

private theorem artanhSeries_eq :
    artanhSeries = PowerSeries.X * PowerSeries.expand 2 two_ne_zero artanhDivSeries := by
  ext n
  rw [coeff_artanhSeries]
  rcases n with _ | n
  · simp
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand]
  by_cases hn : 2 ∣ n
  · obtain ⟨i, rfl⟩ := hn
    simp [artanhDivSeries]
  · rw [ite_eq_right hn, ite_eq_right (by grind)]

private theorem artanhDivSeries_mul_inv : artanhDivSeries * artanhDivSeries⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [artanhDivSeries])

/-- The power series of `x / artanh x` at the origin. -/
noncomputable def divArtanhSeries : ℝ⟦X⟧ :=
  PowerSeries.expand 2 two_ne_zero artanhDivSeries⁻¹

/-- The series `divArtanhSeries` is the quotient of `X` by the power series of `artanh`. -/
@[simp]
theorem artanhSeries_mul_divArtanhSeries : artanhSeries * divArtanhSeries = PowerSeries.X := by
  rw [artanhSeries_eq, divArtanhSeries, mul_assoc, ← map_mul, artanhDivSeries_mul_inv, map_one,
    mul_one]

/-- The odd coefficients of the power series of `x / artanh x` vanish. -/
theorem coeff_divArtanhSeries_of_odd {n : ℕ} (hn : Odd n) :
    PowerSeries.coeff n divArtanhSeries = 0 := by
  rw [divArtanhSeries, PowerSeries.coeff_expand, ite_eq_right (by grind)]

/-- The even coefficients of the power series of `x / artanh x`, except the constant one, are
negative. -/
theorem coeff_divArtanhSeries_neg {n : ℕ} (hn : Even n) (hn₀ : n ≠ 0) :
    PowerSeries.coeff n divArtanhSeries < 0 := by
  rw [divArtanhSeries, PowerSeries.coeff_expand, ite_eq_left hn.two_dvd]
  refine PowerSeries.coeff_neg_of_mul_eq_one_of_sq_lt (fun j ↦ ?_) (fun j ↦ ?_)
    artanhDivSeries_mul_inv (by grind)
  · simp only [artanhDivSeries, PowerSeries.coeff_mk]
    positivity
  · simp only [artanhDivSeries, PowerSeries.coeff_mk]
    push_cast
    rw [inv_pow, ← mul_inv]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)

/-- The truncations of `artanhSeries` are the Taylor polynomials of `artanh` at the origin. -/
theorem isBigO_artanh_sub_eval_trunc (N : ℕ) :
    (fun x : ℝ ↦ Real.artanh x - (PowerSeries.trunc N artanhSeries).eval x) =O[𝓝 0]
      fun x ↦ x ^ N := by
  set P : ℝ[X] := ∑ i ∈ range N, Polynomial.C (2 * i + 1 : ℝ)⁻¹ * Polynomial.X ^ (2 * i + 1) with hP
  have hcoeff : PowerSeries.trunc N (P : ℝ⟦X⟧) = PowerSeries.trunc N artanhSeries := by
    ext n
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rw [Polynomial.coeff_coe, coeff_artanhSeries, hP, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hodd
      · obtain ⟨i, rfl⟩ := hodd
        rw [Finset.sum_eq_single i (fun l _ hl ↦ ite_eq_right (by lia))
          (fun hi ↦ absurd (mem_range.2 (by lia)) hi)]
        simp
      · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by grind)
    · rfl
  have hpow : (fun x : ℝ ↦ x ^ (2 * N + 1)) =O[𝓝 0] fun x ↦ x ^ N := by
    have hone : (fun x : ℝ ↦ x ^ (N + 1)) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      ((continuous_pow (N + 1)).tendsto (0 : ℝ)).isBigO_one ℝ
    refine ((isBigO_refl (fun x : ℝ ↦ x ^ N) (𝓝 0)).mul hone).congr (fun x ↦ ?_)
      fun x ↦ mul_one _
    ring
  refine (((Real.isBigO_artanh_sub_sum_range N).trans hpow).add
    (Polynomial.isBigO_eval_sub_eval_trunc_coe (𝕜 := ℝ) (w := id) Filter.tendsto_id N P)).congr_left
      fun x ↦ ?_
  simp only [hcoeff, id]
  rw [hP, Polynomial.eval_finsetSum]
  simp [div_eq_inv_mul]

end TauCeti
