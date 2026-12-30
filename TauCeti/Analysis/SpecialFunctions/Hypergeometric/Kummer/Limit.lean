/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# A large-parameter limit of the Kummer function

For arbitrary fixed complex `a`, `c` and `z`, the ordinary Kummer function
`Γ(2k + c) 𝐌(k + a, 2k + c, z)` tends to `exp (z / 2)` as the natural number `k` tends to infinity.
The lower parameter eventually has positive real part, so no restriction on `a` and `c` is needed.
This asymptotic is used in minimal-solution arguments for the incomplete-gamma continued
fractions, see [DLMF, §8.9](https://dlmf.nist.gov/8.9), and for the Coulomb waves of large order,
see [DLMF, §33.5(iv)](https://dlmf.nist.gov/33.5.iv).

## Main results

* `Complex.tendsto_Gamma_mul_regularizedHGFun_nhds_exp_div_two`:
  `Γ(2k + c) 𝐌(k + a, 2k + c, z) → exp (z / 2)`.
-/

public section

open Filter
open scoped Nat Topology

namespace Complex

/-- Eventually `|a| ≤ k + Re c`; then `|k + a + n| ≤ Re (2k + c + n)` for all `n`. -/
private theorem eventually_norm_le_natCast_add_re (a c : ℂ) :
    ∀ᶠ k : ℕ in atTop, ‖a‖ ≤ (k : ℝ) + c.re := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (‖a‖ - c.re))]
    with k hk
  linarith

private theorem kummer_coeff_succ (a c : ℂ) (k n : ℕ) :
    Gamma (2 * k + c) * regularizedHGFunCoeff {(k : ℂ) + a} {2 * k + c} (n + 1) =
      (Gamma (2 * k + c) * regularizedHGFunCoeff {(k : ℂ) + a} {2 * k + c} n) *
        (((k : ℂ) + a + n) / (2 * k + c + n) / (n + 1)) := by
  rcases eq_or_ne (2 * (k : ℂ) + c) (-n) with hb | hb
  · simp [hb, Gamma_neg_nat_eq_zero]
  rw [regularizedHGFunCoeff_add_one
    (by simpa using hb)]
  simp only [Multiset.map_singleton, Multiset.prod_singleton]
  rw [div_mul_eq_div_div]
  ring

private theorem kummer_coeff_bound {a c : ℂ} {k : ℕ}
    (hk : ‖a‖ ≤ (k : ℝ) + c.re) (n : ℕ) :
    ‖Gamma (2 * k + c) * regularizedHGFunCoeff {(k : ℂ) + a} {2 * k + c} n‖ ≤
      1 / (n ! : ℝ) := by
  induction n with
  | zero => simpa [regularizedHGFunCoeff] using mul_inv_le_one
  | succ n ih =>
    have hratio : ‖((k : ℂ) + a + n) / (2 * k + c + n)‖ ≤ 1 := by
      rw [norm_div]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      calc ‖(k : ℂ) + a + n‖ ≤ (k : ℝ) + ‖a‖ + n := by
              simpa only [norm_natCast] using norm_add₃_le (a := (k : ℂ)) (b := a) (c := (n : ℂ))
        _ ≤ (2 * (k : ℂ) + c + n).re := by simp; linarith
        _ ≤ ‖2 * (k : ℂ) + c + n‖ := re_le_norm _
    rw [kummer_coeff_succ a c k n, norm_mul, norm_div]
    rw [← Nat.cast_add_one, norm_natCast]
    push_cast
    calc _ ≤ (1 / (n ! : ℝ)) * (1 / ((n : ℝ) + 1)) := by gcongr
      _ = 1 / ((n + 1)! : ℝ) := by
          simp [Nat.factorial_succ, div_eq_mul_inv, mul_comm]

private theorem tendsto_kummer_coeff (a c : ℂ) (n : ℕ) :
    Tendsto (fun k : ℕ => Gamma (2 * k + c) *
      regularizedHGFunCoeff {(k : ℂ) + a} {2 * k + c} n)
      atTop (𝓝 ((1 / 2 : ℂ) ^ n / n !)) := by
  induction n with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_norm_le_natCast_add_re 1 c] with k hk
    have hb : 0 < (2 * (k : ℂ) + c).re := by
      simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
      linarith [norm_one (α := ℂ), (k.cast_nonneg : (0 : ℝ) ≤ k)]
    simp [regularizedHGFunCoeff, Gamma_ne_zero_of_re_pos hb]
  | succ n ih =>
    have hratio : Tendsto (fun k : ℕ => ((k : ℂ) + a + n) / (2 * k + c + n))
        atTop (𝓝 (1 / 2 : ℂ)) := by
      simpa [add_comm, add_left_comm, add_assoc] using
        tendsto_add_mul_div_add_mul_atTop_nhds (a + n) (c + n) 1
          (d := (2 : ℂ)) (by norm_num)
    have hlim := ih.mul (hratio.div_const (n + 1 : ℂ))
    have heq : ((1 / 2 : ℂ) ^ n / n !) * ((1 / 2) / (n + 1)) =
        (1 / 2 : ℂ) ^ (n + 1) / (n + 1)! := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [heq] at hlim
    exact hlim.congr fun k => (kummer_coeff_succ a c k n).symm

/-- The ordinary Kummer function with upper parameter `k + a` and lower parameter `2k + c`
converges to `exp (z / 2)` as `k → ∞`, for all fixed complex numbers `a`, `c` and `z`. -/
theorem tendsto_Gamma_mul_regularizedHGFun_nhds_exp_div_two (a c z : ℂ) :
    Tendsto (fun k : ℕ => Gamma (2 * k + c) *
      regularizedHGFun {(k : ℂ) + a} {2 * k + c} z) atTop (𝓝 (exp (z / 2))) := by
  have hlim := tendsto_tsum_of_dominated_convergence
    (f := fun (k n : ℕ) => (Gamma (2 * k + c) *
      regularizedHGFunCoeff {(k : ℂ) + a} {2 * k + c} n) * z ^ n)
    (g := fun n => ((1 / 2 : ℂ) ^ n / n !) * z ^ n)
    (Real.summable_pow_div_factorial ‖z‖)
    (fun n => (tendsto_kummer_coeff a c n).mul_const (z ^ n)) ?_
  · have hsum : (∑' n : ℕ, ((1 / 2 : ℂ) ^ n / n !) * z ^ n) = exp (z / 2) := by
      rw [exp_eq_exp_ℂ]
      convert (NormedSpace.expSeries_div_hasSum_exp (z / 2)).tsum_eq using 1
      congr 1
      ext n
      simp only [div_eq_mul_inv]
      ring
    rw [hsum] at hlim
    convert hlim using 1
    ext k
    simpa only [mul_assoc] using ((hasSum_regularizedHGFun (a := {(k : ℂ) + a})
      (b := {2 * (k : ℂ) + c}) (by simp) z).mul_left (Gamma (2 * k + c))).tsum_eq.symm
  · filter_upwards [eventually_norm_le_natCast_add_re a c] with k hk n
    rw [norm_mul, norm_pow]
    calc _ ≤ (1 / (n ! : ℝ)) * ‖z‖ ^ n := by
          gcongr
          exact kummer_coeff_bound hk n
      _ = ‖z‖ ^ n / n ! := by ring

end Complex
