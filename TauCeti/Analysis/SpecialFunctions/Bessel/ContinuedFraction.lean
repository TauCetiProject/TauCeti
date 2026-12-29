/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.Pincherle
public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecificLimits.ConsecutiveRatio
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter

/-!
# The minimal solution of the Bessel recurrence and its continued fraction

For fixed `z ≠ 0`, the sequence `n ↦ J_{ν+n}(z)` solves the three-term recurrence
`J_{ν+n+1}(z) = (2(ν + n)/z) J_{ν+n}(z) - J_{ν+n-1}(z)` (DLMF 10.6.1), and
`J_{ν+n+1}(z) / J_{ν+n}(z) → 0`, since `J_μ(z) = (z/2)^μ ₀F₁(; μ + 1; -z²/4)` and
`Γ(μ + 1) ₀F₁(; μ + 1; w) → 1` along `μ = ν + n`. By the ratio criterion
`TauCeti.IsRecurrenceSolution.isMinimalSolution_of_tendsto_div` it is a minimal solution, and
Pincherle's theorem (`TauCeti.tendsto_convs_of_isMinimalSolution`) gives the continued fraction
(DLMF 10.10.1)

`J_ν(z) / J_{ν-1}(z) = 1/(2ν z⁻¹ - 1/(2(ν + 1) z⁻¹ - 1/(2(ν + 2) z⁻¹ - ⋯)))`

as the limit of the convergents of Mathlib's `GenContFract`, whenever `J_{ν-1}(z) ≠ 0`. The same
holds for the modified Bessel function `I_ν` with the recurrence DLMF 10.29.1 and all partial
numerators `+1` (DLMF 10.33.1). At `z = 0` the partial denominators are the junk value `0`, every
convergent is `0`, and the hypothesis `J_{ν-1}(0) ≠ 0` forces `ν = 1`, where the quotient is
`J_1(0) / J_0(0) = 0`; so no hypothesis `z ≠ 0` is needed for the continued fractions.

## Main results

* `Complex.tendsto_besselJ_add_natCast_add_one_div`,
  `Complex.tendsto_besselI_add_natCast_add_one_div`: `J_{ν+n+1}(z) / J_{ν+n}(z) → 0` and
  `I_{ν+n+1}(z) / I_{ν+n}(z) → 0`.
* `Complex.eventually_besselJ_add_natCast_ne_zero`,
  `Complex.eventually_besselI_add_natCast_ne_zero`: for `z ≠ 0`, `J_{ν+n}(z)` and `I_{ν+n}(z)`
  are eventually nonzero.
* `Complex.isMinimalSolution_besselJ`, `Complex.isMinimalSolution_besselI`: for `z ≠ 0`,
  `n ↦ J_{ν+n}(z)` and `n ↦ I_{ν+n}(z)` are minimal solutions of their recurrences.
* `Complex.tendsto_convs_besselJ` (DLMF 10.10.1), `Complex.tendsto_convs_besselI`
  (DLMF 10.33.1): the continued fractions for `J_ν(z) / J_{ν-1}(z)` and `I_ν(z) / I_{ν-1}(z)`.

## References

* NIST Digital Library of Mathematical Functions, 10.6.1, 10.10.1, 10.29.1, 10.33.1,
  <https://dlmf.nist.gov/10.10>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, Chapter XVII, Miscellaneous Example 12, p. 380.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §13.3, Example 1, p. 338.

The large-order behaviour of `₀F₁` follows `tendsto_Gamma_mul_regularized0F1` and
`tendsto_order_mul_besselJ_ratio` of B. Braams, `lean-DLMF`, files `DLMF/Bessel/LargeOrder.lean`
and `DLMF/Bessel/OrderMinimality.lean` (<https://github.com/bjbraams/lean-DLMF>), there for real
or integer orders.
-/

public section

open Filter TauCeti
open scoped Topology

namespace Complex

/-! ### Large order -/

/-- The common shape `(z/2)^μ ₀F₁(; μ + 1; w)` of `J_μ` and `I_μ`: along `μ = ν + n` the ratio of
consecutive values tends to `0`, for every `z` and `w`. -/
private theorem tendsto_half_cpow_mul_regularizedHGFun_div (ν z w : ℂ) :
    Tendsto (fun n : ℕ => (z / 2) ^ (ν + n + 1) * regularizedHGFun 0 {ν + n + 1 + 1} w /
      ((z / 2) ^ (ν + n) * regularizedHGFun 0 {ν + n + 1} w)) atTop (𝓝 0) := by
  have hc (n : ℕ) : ν + n + 1 = ν + 1 + n := by ring
  rcases eq_or_ne z 0 with rfl | hz
  · -- `0 ^ (ν + n + 1) = 0` as soon as `ν + n + 1 ≠ 0`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((tendsto_const_add_cobounded (ν + 1)).comp
      tendsto_natCast_atTop_cobounded).eventually_ne_cobounded 0] with n hn
    rw [Function.comp_apply, ← hc] at hn
    simp [zero_div, zero_cpow hn]
  · have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
    have h := (tendsto_regularizedHGFun_zero_singleton_add_natCast_add_one_div (ν + 1) w).const_mul
      (z / 2)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [cpow_add _ _ hz2, cpow_one, hc]
    rcases eq_or_ne (regularizedHGFun 0 {ν + 1 + n} w) 0 with h0 | h0
    · simp [h0]
    · field_simp [cpow_ne_zero_iff_of_exponent_ne_zero, hz2]

/-- For fixed `z`, `J_{ν+n+1}(z) / J_{ν+n}(z) → 0` as the natural number `n` tends to infinity. -/
theorem tendsto_besselJ_add_natCast_add_one_div (ν z : ℂ) :
    Tendsto (fun n : ℕ => besselJ (ν + n + 1) z / besselJ (ν + n) z) atTop (𝓝 0) :=
  (tendsto_half_cpow_mul_regularizedHGFun_div ν z (-(z / 2) ^ 2)).congr fun n => by
    simp only [besselJ_def]

/-- For fixed `z`, `I_{ν+n+1}(z) / I_{ν+n}(z) → 0` as the natural number `n` tends to infinity. -/
theorem tendsto_besselI_add_natCast_add_one_div (ν z : ℂ) :
    Tendsto (fun n : ℕ => besselI (ν + n + 1) z / besselI (ν + n) z) atTop (𝓝 0) :=
  (tendsto_half_cpow_mul_regularizedHGFun_div ν z _).congr fun n => by
    rw [besselI_def, besselI_def]

/-- For `z ≠ 0`, `(z/2)^(ν + n) ₀F₁(; ν + n + 1; w)` is eventually nonzero. -/
private theorem eventually_half_cpow_mul_regularizedHGFun_ne_zero (ν w : ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    ∀ᶠ n : ℕ in atTop, (z / 2) ^ (ν + n) * regularizedHGFun 0 {ν + n + 1} w ≠ 0 := by
  filter_upwards [eventually_regularizedHGFun_zero_singleton_add_natCast_ne_zero (ν + 1) w]
    with n hn
  refine mul_ne_zero (by simp [cpow_eq_zero_iff, hz]) ?_
  rwa [add_right_comm]

/-- For `z ≠ 0`, `J_{ν+n}(z) ≠ 0` for all large natural numbers `n`. -/
theorem eventually_besselJ_add_natCast_ne_zero (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∀ᶠ n : ℕ in atTop, besselJ (ν + n) z ≠ 0 :=
  (eventually_half_cpow_mul_regularizedHGFun_ne_zero ν (-(z / 2) ^ 2) hz).mono fun n hn => by
    simpa only [besselJ_def] using hn

/-- For `z ≠ 0`, `I_{ν+n}(z) ≠ 0` for all large natural numbers `n`. -/
theorem eventually_besselI_add_natCast_ne_zero (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∀ᶠ n : ℕ in atTop, besselI (ν + n) z ≠ 0 :=
  (eventually_half_cpow_mul_regularizedHGFun_ne_zero ν _ hz).mono fun n hn => by
    rwa [besselI_def]

-- Both Bessel functions vanish at `0` for nonzero orders, so there the two-step ratio is
-- eventually `0`.
private theorem tendsto_bessel_zero_add_natCast_add_two_div {B : ℂ → ℂ}
    (hB : ∀ μ, B μ = if μ = 0 then 1 else 0) (ν : ℂ) :
    Tendsto (fun n : ℕ => B (ν + (n + 2 : ℕ)) / B (ν + n)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-ν.re))] with n hn
  have hne : ν + ((n : ℂ) + 2) ≠ 0 := fun h => by
    have hre := congrArg re h
    simp only [add_re, natCast_re, re_ofNat, zero_re] at hre
    linarith
  simp [hB, hne]

private theorem tendsto_besselJ_add_natCast_add_two_div (ν z : ℂ) :
    Tendsto (fun n : ℕ => besselJ (ν + (n + 2 : ℕ)) z / besselJ (ν + n) z) atTop (𝓝 0) := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact tendsto_bessel_zero_add_natCast_add_two_div besselJ_zero ν
  have h := Filter.Tendsto.apply_add_div_apply (u := fun n : ℕ => besselJ (ν + n) z)
    (by simpa only [Nat.cast_add_one, add_assoc] using
      tendsto_besselJ_add_natCast_add_one_div ν z)
    (eventually_besselJ_add_natCast_ne_zero ν hz) 2
  simpa only [zero_pow two_ne_zero] using h

private theorem tendsto_besselI_add_natCast_add_two_div (ν z : ℂ) :
    Tendsto (fun n : ℕ => besselI (ν + (n + 2 : ℕ)) z / besselI (ν + n) z) atTop (𝓝 0) := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact tendsto_bessel_zero_add_natCast_add_two_div besselI_zero ν
  have h := Filter.Tendsto.apply_add_div_apply (u := fun n : ℕ => besselI (ν + n) z)
    (by simpa only [Nat.cast_add_one, add_assoc] using
      tendsto_besselI_add_natCast_add_one_div ν z)
    (eventually_besselI_add_natCast_ne_zero ν hz) 2
  simpa only [zero_pow two_ne_zero] using h

/-! ### Minimal solutions -/

/-- The recurrence DLMF 10.6.1 solved for `J_{μ+1}(z)`, for `z ≠ 0`. -/
private theorem besselJ_add_one_eq (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJ (μ + 1) z = 2 * μ / z * besselJ μ z - besselJ (μ - 1) z := by
  rw [div_mul_eq_mul_div, eq_sub_iff_add_eq, eq_div_iff hz]
  linear_combination -two_mul_self_mul_besselJ μ z

/-- The recurrence DLMF 10.29.1 solved for `I_{μ+1}(z)`, for `z ≠ 0`. -/
private theorem besselI_add_one_eq (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselI (μ + 1) z = besselI (μ - 1) z - 2 * μ / z * besselI μ z := by
  rw [div_mul_eq_mul_div, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hz]
  linear_combination two_mul_self_mul_besselI μ z

private theorem isRecurrenceSolution_besselJ (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    IsRecurrenceSolution (fun _ => -1) (fun n => 2 * (ν + n) / z)
    (fun n => besselJ (ν + n) z) := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  rw [Nat.cast_pred hn, ← add_sub_assoc, Nat.cast_add_one, ← add_assoc, besselJ_add_one_eq _ hz]
  ring

/-- For `z ≠ 0`, `n ↦ J_{ν+n}(z)` is a minimal solution of the recurrence
`y(n + 1) = (2(ν + n)/z) y(n) - y(n - 1)` (DLMF 10.6.1). -/
theorem isMinimalSolution_besselJ (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    IsMinimalSolution (fun _ => -1) (fun n => 2 * (ν + n) / z) (fun n => besselJ (ν + n) z) := by
  refine (isRecurrenceSolution_besselJ ν hz).isMinimalSolution_of_tendsto_div
    (fun _ _ => by norm_num)
    (eventually_besselJ_add_natCast_ne_zero ν hz) ?_
  have h := (tendsto_besselJ_add_natCast_add_two_div ν z).neg
  rw [neg_zero] at h
  exact h.congr fun n => by rw [neg_one_mul, div_neg]

private theorem isRecurrenceSolution_besselI (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    IsRecurrenceSolution (fun _ => 1) (fun n => -(2 * (ν + n) / z))
    (fun n => besselI (ν + n) z) := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  rw [Nat.cast_pred hn, ← add_sub_assoc, Nat.cast_add_one, ← add_assoc, besselI_add_one_eq _ hz]
  ring

/-- For `z ≠ 0`, `n ↦ I_{ν+n}(z)` is a minimal solution of the recurrence
`y(n + 1) = -(2(ν + n)/z) y(n) + y(n - 1)` (DLMF 10.29.1). -/
theorem isMinimalSolution_besselI (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    IsMinimalSolution (fun _ => 1) (fun n => -(2 * (ν + n) / z))
      (fun n => besselI (ν + n) z) := by
  refine (isRecurrenceSolution_besselI ν hz).isMinimalSolution_of_tendsto_div
    (fun _ _ => one_ne_zero)
    (eventually_besselI_add_natCast_ne_zero ν hz) ?_
  simpa only [one_mul] using tendsto_besselI_add_natCast_add_two_div ν z

/-! ### The continued fractions -/

-- Reindex the zero-based stream in the DLMF statements to the one-based `contFrac` API.
private theorem bessel_contFrac_eq (a : ℕ → ℂ) (ν z : ℂ) :
    GenContFract.mk (0 : ℂ) (Stream'.Seq.ofStream fun n : ℕ =>
      (⟨a (n + 1), 2 * (ν + n) / z⟩ : GenContFract.Pair ℂ)) =
        contFrac a (fun m => 2 * (ν - 1 + m) / z) := by
  rw [contFrac_def]
  congr
  funext n
  simp only [Nat.cast_add_one]
  ring_nf

-- Both Bessel functions have the same values at zero, where both sides are `0`.
private theorem tendsto_convs_bessel_zero {B : ℂ → ℂ} (hB : ∀ μ, B μ = if μ = 0 then 1 else 0)
    (ν : ℂ) (a : ℕ → ℂ) :
    Tendsto (contFrac a (fun m => 2 * (ν - 1 + m) / (0 : ℂ))).convs atTop
      (𝓝 (B ν / B (ν - 1))) := by
  have hR : B ν / B (ν - 1) = 0 := by
    rcases eq_or_ne ν 1 with rfl | hν
    · simp [hB]
    · simp [hB, sub_eq_zero, hν]
  simp only [div_zero, hR]
  exact tendsto_const_nhds.congr fun n =>
    (contFrac_convs_eq_zero_of_partDen_eq_zero (fun _ _ => rfl) n).symm

/-- DLMF 10.10.1, `J_ν(z)/J_{ν−1}(z) = 1/(2ν z⁻¹ − 1/(2(ν + 1) z⁻¹ − ⋯))`, as the limit of the
convergents, whenever `J_{ν−1}(z) ≠ 0`. At `z = 0` the partial denominators are the junk value
`0`, the hypothesis forces `ν = 1`, and both sides are `0`. -/
theorem tendsto_convs_besselJ {ν z : ℂ} (h : besselJ (ν - 1) z ≠ 0) :
    Tendsto (GenContFract.mk (0 : ℂ) (Stream'.Seq.ofStream fun n : ℕ =>
        (⟨if n = 0 then 1 else -1, 2 * (ν + n) / z⟩ : GenContFract.Pair ℂ))).convs atTop
      (𝓝 (besselJ ν z / besselJ (ν - 1) z)) := by
  have hcf : GenContFract.mk (0 : ℂ) (Stream'.Seq.ofStream fun n : ℕ =>
      (⟨if n = 0 then 1 else -1, 2 * (ν + n) / z⟩ : GenContFract.Pair ℂ)) =
        contFrac (fun m => if m = 1 then 1 else -1) (fun m => 2 * (ν - 1 + m) / z) := by
    simpa only [Nat.add_eq_right] using
      bessel_contFrac_eq (fun m => if m = 1 then 1 else -1) ν z
  rw [hcf]
  rcases eq_or_ne z 0 with rfl | hz
  · exact tendsto_convs_bessel_zero besselJ_zero ν _
  -- the minimal solution `f(0) = -J_{ν-1}(z)`, `f(n) = J_{ν-1+n}(z)` for `n ≥ 1`
  set g : ℕ → ℂ := fun n => besselJ (ν - 1 + n) z with hg
  set f : ℕ → ℂ := fun n => if n = 0 then -g 0 else g n with hfdef
  have hf : IsRecurrenceSolution (fun m => if m = 1 then 1 else -1)
      (fun m => 2 * (ν - 1 + m) / z) f := isRecurrenceSolution_iff.2 fun n hn => by
    have hlast : (if n = 1 then 1 else -1) * f (n - 1) = -g (n - 1) := by
      rcases eq_or_ne n 1 with rfl | hn1
      · simp [hfdef]
      · simp [hfdef, hn1, show n - 1 ≠ 0 by omega]
    rw [hlast]
    simpa [hfdef, hg, show n ≠ 0 by omega] using
      (isRecurrenceSolution_besselJ (ν - 1) hz).eq hn
  have hne : ∀ᶠ n : ℕ in atTop, g n ≠ 0 := eventually_besselJ_add_natCast_ne_zero (ν - 1) hz
  have hratio := (tendsto_besselJ_add_natCast_add_two_div (ν - 1) z).neg
  rw [neg_zero] at hratio
  have hmin := hf.isMinimalSolution_of_tendsto_div (fun _ _ => by split_ifs <;> norm_num)
    (by filter_upwards [hne, eventually_ne_atTop 0] with n hn hn0; simpa [hfdef, hn0] using hn)
    (hratio.congr' (by
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [hfdef, hg, hn, div_neg]))
  simpa [hfdef, hg, div_neg] using (tendsto_convs_of_isMinimalSolution hmin (by simpa [hfdef, hg]
    using h)).2

/-- DLMF 10.33.1, `I_ν(z)/I_{ν−1}(z) = 1/(2ν z⁻¹ + 1/(2(ν + 1) z⁻¹ + ⋯))`, as the limit of the
convergents, whenever `I_{ν−1}(z) ≠ 0`. At `z = 0` the partial denominators are the junk value
`0`, the hypothesis forces `ν = 1`, and both sides are `0`. -/
theorem tendsto_convs_besselI {ν z : ℂ} (h : besselI (ν - 1) z ≠ 0) :
    Tendsto (GenContFract.mk (0 : ℂ) (Stream'.Seq.ofStream fun n : ℕ =>
        (⟨1, 2 * (ν + n) / z⟩ : GenContFract.Pair ℂ))).convs atTop
      (𝓝 (besselI ν z / besselI (ν - 1) z)) := by
  rw [bessel_contFrac_eq (fun _ => 1) ν z]
  rcases eq_or_ne z 0 with rfl | hz
  · exact tendsto_convs_bessel_zero besselI_zero ν _
  -- the minimal solution `f(n) = (-1)ⁿ I_{ν-1+n}(z)`
  set g : ℕ → ℂ := fun n => besselI (ν - 1 + n) z with hg
  set f : ℕ → ℂ := fun n => (-1) ^ n * g n with hfdef
  have hf : IsRecurrenceSolution (fun _ => 1) (fun m => 2 * (ν - 1 + m) / z) f :=
    isRecurrenceSolution_iff.2 fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hrec := (isRecurrenceSolution_besselI (ν - 1) hz).eq (Nat.le_add_left 1 k)
      simp only [add_tsub_cancel_right] at hrec
      simp only [hfdef, hg, add_tsub_cancel_right, hrec, pow_succ]
      ring
  have hne : ∀ᶠ n : ℕ in atTop, g n ≠ 0 := eventually_besselI_add_natCast_ne_zero (ν - 1) hz
  have hratio := tendsto_besselI_add_natCast_add_two_div (ν - 1) z
  have hmin := hf.isMinimalSolution_of_tendsto_div (fun _ _ => one_ne_zero)
    (hne.mono fun n hn => mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hn)
    (hratio.congr fun n => by
      simp only [hfdef, hg, one_mul, pow_add, neg_one_sq, mul_one]
      rw [mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))])
  simpa [hfdef, hg, neg_div] using (tendsto_convs_of_isMinimalSolution hmin (by simpa [hfdef, hg]
    using h)).2

end Complex
