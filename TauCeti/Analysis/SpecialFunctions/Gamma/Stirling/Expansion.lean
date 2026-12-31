/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Four-term Stirling expansion of the Gamma function

The four-term Poincaré-type expansion of `z^{1/2 - z} e^z Γ(z)` as `z → ∞` in a sector
`|arg z| ≤ π - δ`, with remainder `O(z^{-4})` (DLMF 5.11.3–5.11.4), comes from Stirling's series for
`log Γ` by applying the exponential series. Its restriction to the positive axis is the expansion of
the real function `a^{1/2 - a} e^a Γ(a)` as `a → +∞`. Inverting the truncated asymptotic series
yields the companion four-term expansion of `(a^{1/2 - a} e^a Γ(a))⁻¹` with remainder `O(a^{-4})`.

## Main results

* `Complex.isBigO_mul_Gamma_sub_stirling`: four-term Stirling expansion
  `z^{1/2 - z} e^z Γ(z) = √(2π) (1 + 1/(12 z) + 1/(288 z²) - 139/(51840 z³)) + O(z^{-4})`
  as `z → ∞` in `|arg z| ≤ π - δ` (DLMF 5.11.3–5.11.4).
* `TauCeti.isBigO_mul_Gamma_sub_stirling`: four-term Stirling expansion
  `a^{1/2 - a} e^a Γ(a) = √(2π) (1 + 1/(12 a) + 1/(288 a²) - 139/(51840 a³)) + O(a^{-4})`
  as `a → +∞` (DLMF 5.11.3–5.11.4).
* `TauCeti.isBigO_inv_mul_Gamma_sub_stirling`: four-term reciprocal Stirling expansion
  `(a^{1/2 - a} e^a Γ(a))⁻¹ = (√(2π))⁻¹ (1 - 1/(12 a) + 1/(288 a²) + 139/(51840 a³)) + O(a^{-4})`
  as `a → +∞`.
* `TauCeti.isBigO_mul_Gamma_sub_sqrt_two_pi` and `TauCeti.isBigO_inv_mul_Gamma_sub_inv_sqrt_two_pi`:
  the leading terms `a^{1/2 - a} e^a Γ(a) = √(2π) + O(a⁻¹)` and
  `(a^{1/2 - a} e^a Γ(a))⁻¹ = (√(2π))⁻¹ + O(a⁻¹)`.

## References

* *NIST Digital Library of Mathematical Functions*, [§5.11(i)](https://dlmf.nist.gov/5.11.i),
  Eqs. 5.11.3–5.11.4.
-/

public section

noncomputable section

open Asymptotics Filter
open scoped Topology

namespace TauCeti

/-- The exponential series applied to the first two terms of Stirling's series for `log Γ`, in the
variable `u = z⁻¹`. -/
private theorem isBigO_cexp_sub_stirling_poly {l : Filter ℂ} {u r : ℂ → ℂ}
    (hu : Tendsto u l (𝓝 0))
    (hr : (fun z => r z - (u z / 12 - u z ^ 3 / 360)) =O[l] fun z => u z ^ 5) :
    (fun z => Complex.exp (r z) - (1 + u z / 12 + u z ^ 2 / 288 - 139 * u z ^ 3 / 51840))
      =O[l] fun z => u z ^ 4 := by
  have h5 {m : ℕ} (hm : m < 5) : (fun z => u z ^ 5) =O[l] fun z => u z ^ m :=
    (isLittleO_pow_pow hm).isBigO.comp_tendsto hu
  have h51 : (fun z => u z ^ 5) =O[l] u := by simpa only [pow_one] using h5 (m := 1) (by decide)
  have hp1 : (fun z => u z / 12 - u z ^ 3 / 360) =O[l] u :=
    (hu.isBigO_mul_add_mul_sq_add_mul_cube (1 / 12) 0 (-1 / 360)).congr_left fun z => by ring
  have hr1 : r =O[l] u := ((hr.trans h51).add hp1).congr_left fun z => sub_add_cancel _ _
  have hr0 : Tendsto r l (𝓝 0) := hr1.trans_tendsto hu
  -- the exponential series to fourth order
  have h1 : (fun z => Complex.exp (r z) - (1 + r z + r z ^ 2 / 2 + r z ^ 3 / 6))
      =O[l] fun z => u z ^ 4 := by
    refine (((Complex.exp_sub_sum_range_isBigO_pow 4).comp_tendsto hr0).congr_left
      fun z => ?_).trans (hr1.pow 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  -- the cubic at `r` against the cubic at its two leading terms
  have hd : HasStrictDerivAt (fun x : ℂ => 1 + x + x ^ 2 / 2 + x ^ 3 / 6) _ 0 :=
    ContDiff.hasStrictDerivAt (n := 1) (by fun_prop) one_ne_zero
  have h2 := (hd.hasStrictFDerivAt.isBigO_sub.comp_tendsto
    (hr0.prodMk_nhds (hp1.trans_tendsto hu))).trans (hr.trans (h5 (m := 4) (by decide)))
  -- the cubic at the two leading terms
  have h3 := Polynomial.isBigO_eval_pow_of_coeff_eq_zero (N := 4)
    (1 + (.C (1 / 12) * .X - .C (1 / 360) * .X ^ 3) +
      .C (1 / 2) * (.C (1 / 12) * .X - .C (1 / 360) * .X ^ 3) ^ 2 +
      .C (1 / 6) * (.C (1 / 12) * .X - .C (1 / 360) * .X ^ 3) ^ 3 -
      (1 + .C (1 / 12) * .X + .C (1 / 288) * .X ^ 2 - .C (139 / 51840) * .X ^ 3)) hu
    fun k hk => by
      interval_cases k <;> norm_num [pow_succ, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ,
        Polynomial.coeff_one, Polynomial.coeff_X]
  refine ((h1.add h2).add h3).congr_left fun z => ?_
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  ring

/-- **Stirling's expansion in a sector** (DLMF 5.11.3–5.11.4): as `z → ∞` in `|arg z| ≤ π - δ`,
`z^{1/2 - z} e^z Γ(z) = √(2π) (1 + 1/(12 z) + 1/(288 z²) - 139/(51840 z³)) + O(z^{-4})`, with the
principal power. -/
theorem _root_.Complex.isBigO_mul_Gamma_sub_stirling {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ => z ^ (1 / 2 - z) * Complex.exp z * Complex.Gamma z -
      Real.sqrt (2 * Real.pi) *
        (1 + 1 / (12 * z) + 1 / (288 * z ^ 2) - 139 / (51840 * z ^ 3)))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | |z.arg| ≤ Real.pi - δ}] fun z => (z ^ 4)⁻¹ := by
  set l := Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ Real.pi - δ}
  have hu : Tendsto (fun z : ℂ => z⁻¹) l (𝓝 0) := tendsto_inv₀_cobounded.mono_left inf_le_left
  have hne : ∀ᶠ z : ℂ in l, z ≠ 0 := mem_inf_of_left (Bornology.eventually_ne_cobounded 0)
  have hsec : ∀ᶠ z : ℂ in l, |z.arg| ≤ Real.pi - δ := mem_inf_of_right (mem_principal_self _)
  have hr : (fun z => stirlingRemainder z - (z⁻¹ / 12 - z⁻¹ ^ 3 / 360)) =O[l]
      fun z => z⁻¹ ^ 5 := by
    refine .of_bound (1 / 1260 / Real.sin (δ / 2) ^ 6) ?_
    filter_upwards [hne, hsec] with z hz hzδ
    have h := (norm_stirlingSeriesRemainder_lt_of_abs_arg_le (n := 3) (by norm_num) hδ hzδ hz).le
    have hs : stirlingSeriesRemainder 3 z = stirlingRemainder z - (z⁻¹ / 12 - z⁻¹ ^ 3 / 360) := by
      rw [stirlingSeriesRemainder_succ, stirlingSeriesRemainder_succ, stirlingSeriesRemainder_one,
        stirlingTerm_one, stirlingTerm_two]
      field_simp
      ring
    rw [hs, stirlingTerm_three] at h
    refine h.trans_eq ?_
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_inv, norm_one, Complex.norm_ofNat]
    field_simp
  refine ((isBigO_cexp_sub_stirling_poly hu hr).const_mul_left
    (Real.sqrt (2 * Real.pi) : ℂ)).congr' ?_ (.of_forall fun z => inv_pow z 4)
  filter_upwards [hne, hsec] with z hz hzδ
  have hΓ := Gamma_eq_sqrt_two_pi_mul_exp (Complex.mem_slitPlane_of_abs_arg_le hδ hzδ hz)
  have hcancel : z ^ (1 / 2 - z) * Complex.exp z * Complex.exp ((z - 1 / 2) * Complex.log z - z +
      stirlingRemainder z) = Complex.exp (stirlingRemainder z) := by
    rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  rw [hΓ, ← hcancel]
  field_simp

/-- **DLMF 5.11.3–5.11.4**: four-term Stirling asymptotic expansion of `a^{1/2 - a} e^a Γ(a)` as
`a → +∞`, with remainder `O(a^{-4})`. -/
theorem isBigO_mul_Gamma_sub_stirling :
    (fun a : ℝ => a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a -
      Real.sqrt (2 * Real.pi) * (1 + 1 / (12 * a) + 1 / (288 * a ^ 2) - 139 / (51840 * a ^ 3)))
      =O[atTop] fun a : ℝ => a ^ (-4 : ℝ) := by
  -- the positive axis lies in the sector `|arg z| ≤ π / 2`
  have ht := Complex.tendsto_ofReal_atTop_cobounded_sector (half_le_self Real.pi_nonneg)
  refine Asymptotics.IsBigO.of_norm_norm ((((Complex.isBigO_mul_Gamma_sub_stirling
    Real.pi_div_two_pos).comp_tendsto ht).norm_norm).congr' ?_ ?_)
  · filter_upwards [eventually_gt_atTop 0] with a ha
    rw [← Complex.norm_real]
    push_cast [Complex.ofReal_cpow ha.le]
    rw [Function.comp_apply, Complex.Gamma_ofReal]
  · filter_upwards [eventually_gt_atTop 0] with a ha
    rw [Function.comp_apply, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.norm_real,
      Real.rpow_neg ha.le]
    norm_cast

private theorem eventually_one_le_stirling :
    ∀ᶠ a : ℝ in atTop, 1 ≤ a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a := by
  obtain ⟨C, hC⟩ := isBigO_mul_Gamma_sub_stirling.bound
  filter_upwards [eventually_ge_atTop (max 2 (2 * |C| + 1)), hC] with a ha hCa
  have ha2 : 2 ≤ a := le_trans (le_max_left _ _) ha
  have haC : 2 * |C| + 1 ≤ a := le_trans (le_max_right _ _) ha
  have hA : 3 / 4 ≤ 1 + 1 / (12 * a) + 1 / (288 * a ^ 2) - 139 / (51840 * a ^ 3) := by
    have h1 : 0 ≤ 1 / (12 * a) := by positivity
    have h2 : 0 ≤ 1 / (288 * a ^ 2) := by positivity
    have h3 : 139 / (51840 * a ^ 3) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg a]
    linarith
  have hpi : 2 ≤ Real.sqrt (2 * Real.pi) :=
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have ha4 : a ^ (-4 : ℝ) ≤ (2 * |C| + 1)⁻¹ :=
    calc a ^ (-4 : ℝ) ≤ a ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = a⁻¹ := Real.rpow_neg_one a
      _ ≤ (2 * |C| + 1)⁻¹ := inv_anti₀ (by positivity) haC
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hCa
  have herr : |a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a - Real.sqrt (2 * Real.pi) *
      (1 + 1 / (12 * a) + 1 / (288 * a ^ 2) - 139 / (51840 * a ^ 3))| ≤ 1 / 2 :=
    calc _ ≤ C * a ^ (-4 : ℝ) := hCa
      _ ≤ |C| * (2 * |C| + 1)⁻¹ := mul_le_mul (le_abs_self C) ha4 (by positivity) (abs_nonneg C)
      _ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith [abs_nonneg C]
  nlinarith [(abs_le.mp herr).1]

private theorem isBigO_inv_stirling_one :
    (fun a : ℝ => (a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a)⁻¹)
      =O[atTop] fun _ : ℝ => (1 : ℝ) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_one_le_stirling] with a ha
  rw [Real.norm_of_nonneg (by positivity), norm_one, one_mul]
  exact inv_le_one_of_one_le₀ ha

/-- Four-term reciprocal Stirling asymptotic expansion of `(a^{1/2 - a} e^a Γ(a))⁻¹` as `a → +∞`,
with remainder `O(a^{-4})`, obtained by inverting `TauCeti.isBigO_mul_Gamma_sub_stirling`. -/
theorem isBigO_inv_mul_Gamma_sub_stirling :
    (fun a : ℝ => (a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a)⁻¹ -
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (1 - 1 / (12 * a) + 1 / (288 * a ^ 2) + 139 / (51840 * a ^ 3)))
      =O[atTop] fun a : ℝ => a ^ (-4 : ℝ) := by
  let S : ℝ → ℝ := fun a => a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a
  let A : ℝ → ℝ := fun a => 1 + 1 / (12 * a) + 1 / (288 * a ^ 2) - 139 / (51840 * a ^ 3)
  let B : ℝ → ℝ := fun a => 1 - 1 / (12 * a) + 1 / (288 * a ^ 2) + 139 / (51840 * a ^ 3)
  have hB_bdd : B =O[atTop] fun _ : ℝ => (1 : ℝ) :=
    ((((by fun_prop :
        Continuous fun t : ℝ => 1 - t / 12 + t ^ 2 / 288 + 139 * t ^ 3 / 51840).tendsto 0).comp
        tendsto_inv_atTop_zero).congr fun a => by
      simp only [Function.comp_apply, B, div_eq_mul_inv, mul_inv, inv_pow]; ring).isBigO_one ℝ
  have hAB : (fun a : ℝ => 1 - A a * B a) =O[atTop] fun a : ℝ => a ^ (-4 : ℝ) := by
    have hq := (((by fun_prop :
        Continuous fun t : ℝ => -571 / 1244160 + 19321 * t ^ 2 / 2687385600).tendsto 0).comp
        tendsto_inv_atTop_zero).isBigO_one ℝ
    refine ((isBigO_refl (fun a : ℝ => a ^ (-4 : ℝ)) atTop).mul hq).congr' ?_
      (Eventually.of_forall fun _ => mul_one _)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have ha4 : a ^ (-4 : ℝ) = (a ^ 4)⁻¹ := by
      have hneg : (-4 : ℝ) = -((4 : ℕ) : ℝ) := by norm_num
      rw [hneg, Real.rpow_neg ha.le, Real.rpow_natCast]
    have : a ≠ 0 := ha.ne'
    rw [ha4]; dsimp only [Function.comp_apply, A, B]; field_simp; ring
  have h1 : (fun a : ℝ => -(Real.sqrt (2 * Real.pi))⁻¹ * ((S a)⁻¹ *
      ((S a - Real.sqrt (2 * Real.pi) * A a) * B a))) =O[atTop] fun a : ℝ => a ^ (-4 : ℝ) :=
    ((isBigO_inv_stirling_one.mul (isBigO_mul_Gamma_sub_stirling.mul hB_bdd)).const_mul_left
      _).congr_right fun _ => by ring
  have h2 : (fun a : ℝ => (S a)⁻¹ * (1 - A a * B a)) =O[atTop] fun a : ℝ => a ^ (-4 : ℝ) :=
    (isBigO_inv_stirling_one.mul hAB).congr_right fun _ => by ring
  refine (h1.add h2).congr' ?_ .rfl
  filter_upwards [eventually_one_le_stirling] with a ha
  have hS0 : a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a ≠ 0 := by linarith
  have hpi0 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp only [S, B]
  linear_combination
    -(Real.sqrt (2 * Real.pi))⁻¹ *
        (1 - 1 / (12 * a) + 1 / (288 * a ^ 2) + 139 / (51840 * a ^ 3)) * inv_mul_cancel₀ hS0 +
      (a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a)⁻¹ * A a *
        (1 - 1 / (12 * a) + 1 / (288 * a ^ 2) + 139 / (51840 * a ^ 3)) * inv_mul_cancel₀ hpi0

/-- Stirling's formula with its leading term: `a^{1/2 - a} e^a Γ(a) = √(2π) + O(a⁻¹)` as
`a → +∞`. -/
theorem isBigO_mul_Gamma_sub_sqrt_two_pi :
    (fun a : ℝ => a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a - Real.sqrt (2 * Real.pi))
      =O[atTop] fun a : ℝ => a⁻¹ :=
  ((isBigO_mul_Gamma_sub_stirling.trans ((isBigO_rpow_rpow_atTop_of_le (by norm_num)).congr_right
    Real.rpow_neg_one)).add ((tendsto_inv_atTop_zero.isBigO_mul_add_mul_sq_add_mul_cube
      (1 / 12) (1 / 288) (-139 / 51840)).const_mul_left (Real.sqrt (2 * Real.pi)))).congr_left
    fun a => by
    simp only [div_eq_mul_inv, mul_inv, inv_pow]
    ring

/-- The reciprocal of Stirling's formula with its leading term:
`(a^{1/2 - a} e^a Γ(a))⁻¹ = (√(2π))⁻¹ + O(a⁻¹)` as `a → +∞`. -/
theorem isBigO_inv_mul_Gamma_sub_inv_sqrt_two_pi :
    (fun a : ℝ => (a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a)⁻¹ - (Real.sqrt (2 * Real.pi))⁻¹)
      =O[atTop] fun a : ℝ => a⁻¹ :=
  ((isBigO_inv_mul_Gamma_sub_stirling.trans
    ((isBigO_rpow_rpow_atTop_of_le (by norm_num)).congr_right Real.rpow_neg_one)).add
    ((tendsto_inv_atTop_zero.isBigO_mul_add_mul_sq_add_mul_cube
      (-1 / 12) (1 / 288) (139 / 51840)).const_mul_left (Real.sqrt (2 * Real.pi))⁻¹)).congr_left
    fun a => by
    simp only [div_eq_mul_inv, mul_inv, inv_pow]
    ring

end TauCeti

end
