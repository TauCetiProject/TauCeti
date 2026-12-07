/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.LimitFormula
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SumIntegralComparisons
import TauCeti.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Bounds

/-!
# A cusp bound for the Epstein zeta function

For $1 < s ≤ 2$ and $1/2 ≤ ℑ z$, the Epstein zeta function satisfies
$(s - 1) Z(z,s) ≤ 6π + 36 + 4 (ℑ z)^2$. The estimate is uniform in the real part of $z$
and supplies the dominating function for Rankin–Selberg unfolding at the cusp.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms* (2002), Chapter 3.
* D. Bump, *Automorphic Forms and Representations* (1997), §1.6.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Real Complex

namespace UpperHalfPlane

private theorem one_add_sq_rpow_neg_le {s : ℝ} (hs : 1 ≤ s) (u : ℝ) :
    (1 + u ^ 2) ^ (-s) ≤ (1 + u ^ 2)⁻¹ :=
  rpow_neg_one (1 + u ^ 2) ▸
    rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg u)) (by linarith)

private theorem epsteinZeta_eq_row_sum (z : ℍ) {s : ℝ} (hs : 1 < s) :
    epsteinZeta z s =
      2 * z.im ^ s * (∑' n : ℕ, (n : ℝ) ^ (-(2 * s))) +
        2 * ∑' m : ℕ, ∑' n : ℤ,
          z.im ^ s * (((n : ℝ) + ((m + 1 : ℕ) : ℝ) * z.re) ^ 2 +
          (((m + 1 : ℕ) : ℝ) * z.im) ^ 2) ^ (-s) := by
  rw [epsteinZeta_def]
  simp_rw [im_div_norm_sq_rpow]
  rw [tsum_mul_left, tsum_norm_mul_add_rpow_eq_sum_rows z (by linarith : -2 * s < -2), mul_add]
  congr 1
  · rw [← Equiv.pnatEquivNat.symm.tsum_eq, ← TauCeti.tsum_nat_add_one_rpow (-(2 * s)),
      neg_mul, mul_left_comm, ← mul_assoc]
    simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe]
  · rw [mul_left_comm, ← Equiv.pnatEquivNat.symm.tsum_eq, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ congrArg _ ?_
    simpa only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Complex.ofReal_natCast,
      Complex.ofReal_intCast, neg_mul, mul_neg] using
      norm_real_mul_add_rpow z ((m + 1 : ℕ) : ℝ) n (-s)

private theorem abs_row_sub_approx_le (z : ℍ) {s : ℝ} (hs : 1 / 2 < s) (m : ℕ) :
    |(∑' n : ℤ, z.im ^ s * (((n : ℝ) + ((m + 1 : ℕ) : ℝ) * z.re) ^ 2 +
          (((m + 1 : ℕ) : ℝ) * z.im) ^ 2) ^ (-s)) -
        z.im ^ (1 - s) * (∫ u : ℝ, (1 + u ^ 2) ^ (-s)) * ((m + 1 : ℕ) : ℝ) ^ (-(2 * s - 1))| ≤
      2 * z.im ^ (-s) * ((m + 1 : ℕ) : ℝ) ^ (-(2 * s)) := by
  have hm' : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hb : 0 < ((m + 1 : ℕ) : ℝ) * z.im := mul_pos hm' z.im_pos
  have hterm := TauCeti.abs_tsum_int_add_sq_add_sq_rpow_neg_sub_integral_le
    (((m + 1 : ℕ) : ℝ) * z.re) hb hs
  rw [integral_add_right_eq_self (fun t : ℝ ↦ (t ^ 2 + _ ^ 2) ^ (-s)),
    TauCeti.integral_sq_add_sq_rpow hb.ne' hs, abs_of_pos hb,
    ← TauCeti.integral_one_add_sq_rpow hs] at hterm
  have hpow (c : ℝ) : z.im ^ s * (((m + 1 : ℕ) : ℝ) * z.im) ^ c =
      z.im ^ (s + c) * ((m + 1 : ℕ) : ℝ) ^ c := by
    rw [mul_rpow hm'.le z.im_pos.le, rpow_add z.im_pos]
    ring
  let I := ∫ u : ℝ, (1 + u ^ 2) ^ (-s)
  have hmain : z.im ^ (1 - s) * I * ((m + 1 : ℕ) : ℝ) ^ (-(2 * s - 1)) =
      z.im ^ s * ((((m + 1 : ℕ) : ℝ) * z.im) ^ (1 - 2 * s) * I) := by
    have h := hpow (1 - 2 * s)
    rw [show s + (1 - 2 * s) = 1 - s by ring] at h
    rw [show -(2 * s - 1) = 1 - 2 * s by ring]
    linear_combination -I * h
  rw [tsum_mul_left, hmain, ← mul_sub, abs_mul, abs_of_pos (rpow_pos_of_pos z.im_pos s)]
  refine (mul_le_mul_of_nonneg_left hterm (rpow_nonneg z.im_pos.le s)).trans_eq ?_
  have h := hpow (-(2 * s))
  rw [show s + -(2 * s) = -s by ring] at h
  simp only [neg_mul]
  linear_combination 2 * h

private theorem abs_epsteinZeta_sub_le (z : ℍ) {s : ℝ} (hs : 1 < s) :
    |epsteinZeta z s -
        2 * z.im ^ (1 - s) * (∫ u : ℝ, (1 + u ^ 2) ^ (-s)) *
          (∑' n : ℕ, (n : ℝ) ^ (-(2 * s - 1)))| ≤
      (2 * z.im ^ s + 4 * z.im ^ (-s)) * (∑' n : ℕ, (n : ℝ) ^ (-(2 * s))) := by
  set Z := (∑' n : ℕ, (n : ℝ) ^ (-(2 * s))) with hZ
  set Z' := (∑' n : ℕ, (n : ℝ) ^ (-(2 * s - 1))) with hZ'
  let I : ℝ := ∫ u : ℝ, (1 + u ^ 2) ^ (-s)
  let f : ℕ → ℝ := fun m ↦ ∑' n : ℤ, z.im ^ s *
    (((n : ℝ) + ((m + 1 : ℕ) : ℝ) * z.re) ^ 2 + (((m + 1 : ℕ) : ℝ) * z.im) ^ 2) ^ (-s)
  let g : ℕ → ℝ := fun m ↦ z.im ^ (1 - s) * I * ((m + 1 : ℕ) : ℝ) ^ (-(2 * s - 1))
  have hz1 : Summable fun m : ℕ ↦ (m : ℝ) ^ (-(2 * s - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hz2 : Summable fun m : ℕ ↦ (m : ℝ) ^ (-(2 * s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsum_g : Summable g := ((summable_nat_add_iff 1).mpr hz1).mul_left _
  have hsum_err : Summable fun m : ℕ ↦ 2 * z.im ^ (-s) * ((m + 1 : ℕ) : ℝ) ^ (-(2 * s)) :=
    ((summable_nat_add_iff 1).mpr hz2).mul_left _
  have hdiff_le := abs_row_sub_approx_le z (one_half_lt_one.trans hs)
  have hsum_diff : Summable fun m : ℕ ↦ f m - g m :=
    Summable.of_norm_bounded hsum_err fun m ↦ by simpa only [Real.norm_eq_abs] using hdiff_le m
  have hsum_f : Summable f := by simpa only [sub_add_cancel] using hsum_diff.add hsum_g
  have htsum_diff : |(∑' m : ℕ, f m) - ∑' m : ℕ, g m| ≤ 2 * z.im ^ (-s) * Z := by
    rw [← hsum_f.tsum_sub hsum_g, hZ, ← TauCeti.tsum_nat_add_one_rpow (-(2 * s)),
      ← tsum_mul_left]
    exact (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_diff.norm :
      |∑' m, (f m - g m)| ≤ ∑' m, |f m - g m|).trans
      (Summable.tsum_le_tsum hdiff_le hsum_diff.abs hsum_err)
  have htsum_g : ∑' m : ℕ, g m = z.im ^ (1 - s) * I * Z' := by
    rw [hZ', tsum_mul_left, TauCeti.tsum_nat_add_one_rpow (-(2 * s - 1))]
  rw [epsteinZeta_eq_row_sum z hs,
    show 2 * z.im ^ s * Z + 2 * (∑' m : ℕ, f m) - 2 * z.im ^ (1 - s) * I * Z' =
      2 * z.im ^ s * Z + 2 * ((∑' m : ℕ, f m) - ∑' m : ℕ, g m) by rw [htsum_g]; ring]
  calc |2 * z.im ^ s * Z + 2 * ((∑' m, f m) - ∑' m, g m)|
      ≤ |2 * z.im ^ s * Z| + |2 * ((∑' m, f m) - ∑' m, g m)| := abs_add_le _ _
    _ = 2 * z.im ^ s * Z + 2 * |(∑' m, f m) - ∑' m, g m| := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)),
          abs_mul, abs_of_pos two_pos]
    _ ≤ (2 * z.im ^ s + 4 * z.im ^ (-s)) * Z := by linarith

/-- **Uniform polynomial bound for `(s - 1) Z(z, s)`**: for `Im z ≥ 1 / 2` and `s ∈ (1, 2]`,
`(s - 1) Z(z, s) ≤ 6 π + 36 + 4 (Im z)²`. -/
theorem sub_one_mul_epsteinZeta_le (z : ℍ) (hz : 1 / 2 ≤ z.im) {s : ℝ}
    (hs1 : 1 < s) (hs2 : s ≤ 2) :
    (s - 1) * epsteinZeta z s ≤ 6 * π + 36 + 4 * z.im ^ 2 := by
  have hmain := (abs_le.mp (abs_epsteinZeta_sub_le z hs1)).2
  set Z := (∑' n : ℕ, (n : ℝ) ^ (-(2 * s)))
  set Z' := (∑' n : ℕ, (n : ℝ) ^ (-(2 * s - 1)))
  have hneg_pow {a b : ℝ} (ha : a ≤ 0) (hab : b ≤ a) : z.im ^ a ≤ (1 / 2 : ℝ) ^ b :=
    (rpow_le_rpow_of_nonpos (by norm_num) hz ha).trans
      (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hab)
  have hy_inv_s : z.im ^ (1 - s) ≤ 2 :=
    (hneg_pow (by linarith) (by linarith : -(1 : ℝ) ≤ 1 - s)).trans_eq (by norm_num)
  have hy_neg_s : z.im ^ (-s) ≤ 4 :=
    (hneg_pow (by linarith) (by linarith : -(2 : ℝ) ≤ -s)).trans_eq (by norm_num)
  have hy_s : z.im ^ s ≤ 1 + z.im ^ 2 := by
    rcases le_total z.im 1 with h | h
    · nlinarith [rpow_le_one z.im_pos.le h (by linarith : 0 ≤ s), sq_nonneg z.im]
    · have := rpow_le_rpow_of_exponent_le h hs2; rw [rpow_two] at this; linarith
  have hI : ∫ u : ℝ, (1 + u ^ 2) ^ (-s) ≤ π := integral_univ_inv_one_add_sq ▸
    integral_mono (TauCeti.integrable_one_add_sq_rpow (one_half_lt_one.trans hs1))
      integrable_inv_one_add_sq (one_add_sq_rpow_neg_le hs1.le)
  have hzeta1 : (2 * s - 2) * Z' ≤ 3 := by
    have hσ : 1 < 2 * s - 1 := by linarith
    have hb := (TauCeti.riemannZeta_re_lt_one_add_one_div_sub_one (zero_lt_one.trans hσ) hσ.ne').le
    rw [← (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hσ).tsum_eq, one_div,
      show (2 * s - 1) - 1 = 2 * s - 2 by ring] at hb
    have hpos : 0 < 2 * s - 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hb hpos.le).trans
      (by rw [mul_add, mul_one, mul_inv_cancel₀ hpos.ne']; linarith)
  have hterm1 : (s - 1) * (2 * z.im ^ (1 - s) * (∫ u : ℝ, (1 + u ^ 2) ^ (-s)) *
      Z') ≤ 6 * π := by
    rw [show (s - 1) * (2 * z.im ^ (1 - s) * (∫ u : ℝ, (1 + u ^ 2) ^ (-s)) * Z') =
        (z.im ^ (1 - s) * ∫ u : ℝ, (1 + u ^ 2) ^ (-s)) * ((2 * s - 2) * Z') by ring]
    exact (mul_le_mul (mul_le_mul hy_inv_s hI
      (integral_nonneg fun _ ↦ rpow_nonneg (by positivity) _) (by norm_num)) hzeta1
      (mul_nonneg (by linarith) (tsum_nonneg fun m ↦ rpow_nonneg (Nat.cast_nonneg m) _))
      (by positivity)).trans_eq (by ring)
  have hterm2 :
      (s - 1) * ((2 * z.im ^ s + 4 * z.im ^ (-s)) * Z) ≤ 36 + 4 * z.im ^ 2 := by
    have hinner : (2 * z.im ^ s + 4 * z.im ^ (-s)) * Z ≤
        (2 * (1 + z.im ^ 2) + 4 * 4) * 2 :=
      mul_le_mul (by linarith) (TauCeti.tsum_nat_rpow_neg_le_two (by linarith))
        (tsum_nonneg fun m ↦ rpow_nonneg (Nat.cast_nonneg m) _) (by positivity)
    exact (mul_le_mul (by linarith : s - 1 ≤ 1) hinner (mul_nonneg (by positivity)
      (tsum_nonneg fun m ↦ rpow_nonneg (Nat.cast_nonneg m) _)) zero_le_one).trans_eq (by ring)
  linarith [mul_le_mul_of_nonneg_left hmain (sub_pos.mpr hs1).le]

end UpperHalfPlane
