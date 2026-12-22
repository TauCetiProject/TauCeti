/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.NumberTheory.DirichletCharacter.PolyaVinogradov
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LogSeries
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.Periodic
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.GaussSum.Trigonometric
import TauCeti.NumberTheory.Harmonic.Remainder
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Pomerance's Pólya–Vinogradov inequality

For primitive nonprincipal characters the leading constant in the interval bound is
`2 / π²` for even characters and `1 / (2π)` for odd ones. We follow C. Pomerance,
*Remarks on the Pólya–Vinogradov inequality*, Integers 11 (2011), Theorem 1, §§3–4.
The sharper logarithmic series estimates in `Real.sum_abs_sub_sum_Icc_sin_mul_div_lt`
and `Real.sum_Icc_abs_cos_sub_cos_div_lt` allow a common cutoff `⌊√q log q⌋` from
level 11 on. The classical inequality handles the remaining levels without a table.

We convolve the character with a periodic sawtooth whose value at the jump is `π / 2`.
The difference at the endpoints is then exactly `π` times the half-open interval sum.
The two jumps together cost at most `π` in the Fourier approximation. The parity
cancellations use the trigonometric Gauss sum identities in `MulChar`.
-/

public section

open DiscreteConvolution Finset Real

namespace DirichletCharacter

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private noncomputable def angle (t : ZMod q) : ℝ := 2 * π * t.val / q

private noncomputable def potential (χ : DirichletCharacter ℂ q) (t : ZMod q) : ℂ :=
  addRingConvolution χ (fun u ↦ ↑((π - angle u) / 2)) t

private noncomputable def wave (χ : DirichletCharacter ℂ q) (t : ZMod q) (j : ℕ) : ℂ :=
  addRingConvolution χ (fun u ↦ ↑(sin (j * angle u))) t

private theorem potential_sub (hχ : χ ≠ 1) (t : ZMod q) :
    potential χ t - potential χ (t - 1) = π * χ t := by
  have hstep (u : ZMod q) :
      (π - angle u) / 2 - (π - angle (u - 1)) / 2 =
        (if u = 0 then π else 0) - π / q := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (ZMod.one_add_val_sub_one u)
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    unfold angle
    split_ifs with hu <;> simp [hu] at h ⊢ <;> field_simp <;> linarith
  simp only [potential, addRingConvolution_eq_tsum_neg_add, tsum_fintype, neg_add_eq_sub]
  rw [← sum_sub_distrib]
  simp_rw [sub_right_comm t 1, ← mul_sub, ← Complex.ofReal_sub, hstep, sub_eq_zero]
  simp only [Complex.ofReal_sub, apply_ite Complex.ofReal, Complex.ofReal_zero, mul_sub,
    mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul,
    MulChar.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]
  rw [mul_comm]

private theorem potential_sub_eq_intervalSum (hχ : χ ≠ 1) (M : ℤ) (N : ℕ) :
    potential χ (M + N) - potential χ M = π * χ.intervalSum M N := by
  simpa only [Int.cast_sub, Int.cast_one, Int.cast_add, Int.cast_natCast, potential_sub hχ,
    intervalSum_def, mul_sum] using
    (sum_Ioc_sub_sub_one (fun j : ℤ ↦ potential χ j) (show M ≤ M + N by omega)).symm

private theorem norm_potential_sub_sum_wave_lt (χ : DirichletCharacter ℂ q)
    (t : ZMod q) (n : ℕ) :
    ‖potential χ t - ∑ j ∈ Icc 1 n, wave χ t j / j‖ <
      π / 2 + 2 * q / π * log (4 * q / π) / (2 * n + 1) := by
  let r (a : ℕ) := (π - 2 * π * a / q) / 2 -
    ∑ j ∈ Icc 1 n, sin (j * (2 * π * a / q)) / j
  have heq : potential χ t - ∑ j ∈ Icc 1 n, wave χ t j / j =
      ∑ a : ZMod q, χ a * r (t - a).val := by
    simp only [potential, wave, addRingConvolution_eq_tsum_neg_add, tsum_fintype, neg_add_eq_sub,
      sum_div]
    rw [sum_comm (s := Icc 1 n)]
    simp [r, angle, Complex.ofReal_sum, mul_sub, mul_sum, sum_sub_distrib, mul_div_assoc]
  rw [heq]
  calc
    _ ≤ ∑ a : ZMod q, |r (t - a).val| := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)
    _ = ∑ a ∈ range q, |r a| := by
      rw [← ZMod.sum_val_eq_sum_range (fun a ↦ |r a|)]
      exact (Equiv.subLeft t).sum_comp (fun a ↦ |r a.val|)
    _ < _ := by
      rw [sum_range_eq_add_Ico _ (NeZero.pos q)]
      have hzero : |r 0| = π / 2 := by simp [r, (by positivity : 0 ≤ π / 2)]
      rw [hzero]
      exact add_lt_add_right (sum_abs_sub_sum_Icc_sin_mul_div_lt (NeZero.pos q) n) _

private theorem stdAddChar_mul_eq_exp_angle (j : ℕ) (u : ZMod q) :
    ZMod.stdAddChar ((j : ZMod q) * u) = Complex.exp (↑(j * angle u) * Complex.I) := by
  have h := ZMod.stdAddChar_mul_intCast u (j : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast, mul_comm u, Real.fourierChar_apply] at h
  rw [h, angle]
  congr 3
  ring

private theorem wave_eq (χ : DirichletCharacter ℂ q) (t : ZMod q) (j : ℕ) :
    wave χ t j =
      (sin (j * angle t) : ℂ) * (∑ a : ZMod q, χ a * (ZMod.stdAddChar ((j : ZMod q) * a)).re) -
      (cos (j * angle t) : ℂ) * (∑ a : ZMod q, χ a * (ZMod.stdAddChar ((j : ZMod q) * a)).im) := by
  simp only [wave, addRingConvolution_eq_tsum_neg_add, tsum_fintype, neg_add_eq_sub]
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← Complex.exp_ofReal_mul_I_im, ← stdAddChar_mul_eq_exp_angle, mul_sub, sub_eq_add_neg]
  simp only [AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, stdAddChar_mul_eq_exp_angle j t,
    Complex.mul_im, Complex.conj_im, Complex.conj_re, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re]
  push_cast
  ring

private theorem even_wave (he : χ.Even) (t : ZMod q) (j : ℕ) :
    wave χ t j = (sin (j * angle t) : ℂ) * gaussSum χ (ZMod.stdAddChar.mulShift j) := by
  let e := (ZMod.stdAddChar (N := q)).mulShift j
  have h := χ.gaussSum_eq_sum_mul_re_of_even e he.to_fun
  have hzero := χ.gaussSum_eq_sum_mul_re_add_I_mul_sum_mul_im e
  rw [← h, left_eq_add, mul_eq_zero, or_iff_right Complex.I_ne_zero] at hzero
  simp only [e, AddChar.mulShift_apply] at h hzero
  rw [wave_eq, h, hzero, mul_zero, sub_zero]

private theorem odd_wave (ho : χ.Odd) (t : ZMod q) (j : ℕ) :
    wave χ t j = (cos (j * angle t) : ℂ) *
      (Complex.I * gaussSum χ (ZMod.stdAddChar.mulShift j)) := by
  let e := (ZMod.stdAddChar (N := q)).mulShift j
  have h := χ.gaussSum_eq_I_mul_sum_mul_im_of_odd e ho.to_fun
  have hzero := χ.gaussSum_eq_sum_mul_re_add_I_mul_sum_mul_im e
  rw [← h, right_eq_add] at hzero
  simp only [e, AddChar.mulShift_apply] at h hzero
  simp [wave_eq, h, hzero, ← mul_assoc Complex.I]

private theorem pi_mul_norm_intervalSum_lt (hχ : χ ≠ 1) (M : ℤ) (N n : ℕ) :
    π * ‖χ.intervalSum M N‖ <
      (∑ j ∈ Icc 1 n, ‖wave χ (M + N) j - wave χ M j‖ / j) +
        π + 4 * q / π * log (4 * q / π) / (2 * n + 1) := by
  let F (t : ZMod q) := ∑ j ∈ Icc 1 n, wave χ t j / j
  let R (t : ZMod q) := potential χ t - F t
  let b := (M : ZMod q) + N
  have hmain : ‖F b - F M‖ ≤ ∑ j ∈ Icc 1 n, ‖wave χ b j - wave χ M j‖ / j := by
    unfold F
    rw [← sum_sub_distrib]
    simp_rw [← sub_div]
    simpa only [norm_div, Complex.norm_natCast] using
      norm_sum_le (Icc 1 n) (fun j ↦ (wave χ b j - wave χ M j) / j)
  have h : π * ‖χ.intervalSum M N‖ ≤ ‖F b - F M‖ + (‖R b‖ + ‖R M‖) := by
    have heq : (π : ℂ) * χ.intervalSum M N = (F b - F M) + (R b - R M) := by
      rw [← potential_sub_eq_intervalSum hχ]
      dsimp only [R, b]
      abel
    rw [← Real.norm_of_nonneg pi_pos.le, ← Complex.norm_real, ← norm_mul, heq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
  apply h.trans_lt
  have hb := norm_potential_sub_sum_wave_lt χ b n
  have ha := norm_potential_sub_sum_wave_lt χ M n
  dsimp only [R, b, F] at *
  linear_combination hmain + hb + ha

/-- For every interval sum `S` of an odd primitive character modulo `q` and every cutoff `n`,
`π ‖S‖ < √q (log n + γ + log 2 + 1/n) + π + (4q/π) log(4q/π) / (2n+1)`. -/
theorem Odd.pi_mul_norm_intervalSum_lt (ho : χ.Odd) (hp : χ.IsPrimitive)
    (M : ℤ) (N n : ℕ) :
    π * ‖χ.intervalSum M N‖ <
      √q * (log n + eulerMascheroniConstant + log 2 + 1 / n) +
        π + 4 * q / π * log (4 * q / π) / (2 * n + 1) := by
  let x := angle ((M : ZMod q) + (N : ZMod q))
  let y := angle (M : ZMod q)
  refine (DirichletCharacter.pi_mul_norm_intervalSum_lt ho.ne_one M N n).trans_le ?_
  gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_Icc_abs_cos_sub_cos_div_lt x y n).le (sqrt_nonneg q))
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  simp only [odd_wave ho, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  rw [← mul_div_assoc, mul_comm]
  gcongr
  exact hp.norm_gaussSum_le _

/-- For every interval sum `S` of an even primitive nonprincipal character modulo `q` and
every cutoff `n`,
`π ‖S‖ < √q (4/π) (log n + γ + log 2 + 1/n) + π + (4q/π) log(4q/π) / (2n+1)`. -/
theorem Even.pi_mul_norm_intervalSum_lt (he : χ.Even) (hp : χ.IsPrimitive) (hχ : χ ≠ 1)
    (M : ℤ) (N n : ℕ) :
    π * ‖χ.intervalSum M N‖ <
      √q * (4 / π) * (log n + eulerMascheroniConstant + log 2 + 1 / n) +
        π + 4 * q / π * log (4 * q / π) / (2 * n + 1) := by
  let x := angle ((M : ZMod q) + (N : ZMod q))
  let y := angle (M : ZMod q)
  refine (DirichletCharacter.pi_mul_norm_intervalSum_lt hχ M N n).trans_le ?_
  gcongr
  calc
    _ ≤ √q * ∑ j ∈ Icc 1 n, (|sin (j * x)| / j + |sin (j * y)| / j) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ ↦ ?_
      simp only [even_wave he, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      rw [← add_div, ← mul_div_assoc, mul_comm]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (hp.norm_gaussSum_le _) (abs_sub _ _) (abs_nonneg _) (sqrt_nonneg _))
        j.cast_nonneg
    _ ≤ _ := by
      rw [sum_add_distrib]
      have h := add_le_add (sum_Icc_abs_sin_mul_div_lt x n).le (sum_Icc_abs_sin_mul_div_lt y n).le
      exact (mul_le_mul_of_nonneg_left h (sqrt_nonneg q)).trans_eq (by ring)

/-! ### Choosing the truncation point -/

private theorem log_four_mul_div_pi_le {x : ℝ} (hx : 0 < x) :
    log (4 * x / π) ≤ log x + 0.245 := by
  have h := one_sub_inv_le_log_of_pos (x := π / 3) (by positivity)
  rw [inv_div, log_div pi_ne_zero (by norm_num)] at h
  have hπ : 3 / π ≤ 0.956 := by
    rw [div_le_iff₀ pi_pos]
    linarith [pi_gt_d2]
  rw [log_div (by positivity) pi_ne_zero, log_mul (by norm_num) hx.ne', log_four_eq]
  linarith [log_two_lt_d9, log_three_gt_d9]

-- The classical bound suffices on the entire real interval [3, 10].
private theorem classical_le_pomerance {x : ℝ} (hx : 3 ≤ x) (hx' : x ≤ 10) :
    2 * log (4 * x / π) ≤ log x / 2 + log (log x) + π := by
  have hx₀ : 0 < x := by linarith
  have h₁ := one_lt_log_of_three_le hx
  have h₂ : log x ≤ 2.303 := by
    refine (log_le_log hx₀ hx').trans ?_
    rw [log_ten_eq]
    linarith [log_two_lt_d9, log_five_lt_d9]
  have hl : 0 < log x := by linarith
  have h := one_sub_inv_le_log_of_pos (x := log x / 2) (by positivity)
  rw [inv_div, log_div hl.ne' two_ne_zero] at h
  -- After multiplying by log x the comparison is a quadratic in log x.
  have hratio : 2 / log x ≤ 4.343 - 1.5 * log x := by
    rw [div_le_iff₀ hl]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr h₂)]
  linarith [log_four_mul_div_pi_le hx₀, log_two_gt_d9, pi_gt_d2]

-- For n = ⌊√x log x⌋ ≥ 7 we have √x log x / (2n+1) ≤ 8/15.
private theorem pomerance_tail_le {x : ℝ} (hx₀ : 0 < x) (hl : 2.3 ≤ log x)
    {n : ℕ} (hn : 7 ≤ (n : ℝ))
    (hcut : √x * log x ≤ n + 1) :
    4 * x / π * log (4 * x / π) / (2 * n + 1) ≤ 0.76 * √x := by
  have hlog : log (4 * x / π) ≤ 1.11 * log x := by
    linarith [log_four_mul_div_pi_le hx₀]
  calc
    _ ≤ 4 * x / π * (1.11 * log x) / (2 * n + 1) := by gcongr
    _ = √x * (4 * 1.11 / π * (√x * log x / (2 * n + 1))) := by
      nth_rw 1 [← sq_sqrt hx₀.le]
      ring
    _ ≤ √x * (4 * 1.11 / 3.14 * (8 / 15)) := by
      gcongr √x * (4 * 1.11 / ?_ * ?_)
      · exact pi_gt_d2.le
      · rw [div_le_iff₀ (by positivity)]
        linarith
    _ ≤ _ := by linarith [sqrt_nonneg x]

private theorem pomerance_cutoff_le {x k : ℝ} (hx : 11 ≤ x) (hk : 1 ≤ k) :
    let n := ⌊√x * log x⌋₊
    √x * k * (log n + eulerMascheroniConstant + log 2 + 1 / n) +
        π + 4 * x / π * log (4 * x / π) / (2 * n + 1) ≤
      √x * k * (log x / 2 + log (log x) + π) := by
  intro n
  have hx₀ : 0 < x := by linarith
  have hs : 3.3 ≤ √x := le_sqrt_of_sq_le (by linarith)
  have hl : 2.3 ≤ log x :=
    le_trans (by linarith [TauCeti.lt_log_ten] : 2.3 ≤ log 10)
      (log_le_log (by norm_num) (by linarith))
  have hn : (7 : ℝ) ≤ n := by
    have : 7 ≤ n := Nat.le_floor (by push_cast; nlinarith)
    exact_mod_cast this
  have hlog : log n ≤ log x / 2 + log (log x) := by
    rw [← log_sqrt hx₀.le, ← log_mul (by positivity) (by linarith)]
    have : 0 ≤ log x := by linarith
    exact log_le_log (by linarith) (Nat.floor_le (by positivity))
  have hmain : log n + eulerMascheroniConstant + log 2 + 1 / n ≤
      log x / 2 + log (log x) + 1.42 := by
    have hdiv := one_div_le_one_div_of_le (by norm_num) hn
    linarith [TauCeti.eulerMascheroniConstant_lt_d5, log_two_lt_d9]
  have htail := pomerance_tail_le hx₀ hl hn (Nat.lt_floor_add_one _).le
  have hk' := le_mul_of_one_le_right (sqrt_nonneg x) hk
  have hπ : π ≤ 0.96 * √x := by linarith [pi_lt_d2]
  have hbudget : π + 4 * x / π * log (4 * x / π) / (2 * n + 1) ≤ √x * k * (π - 1.42) := by
    nlinarith only [htail, hπ, hk', mul_le_mul_of_nonneg_left pi_gt_d2.le
      (mul_nonneg (sqrt_nonneg x) (zero_le_one.trans hk))]
  linear_combination (√x * k) * hmain + hbudget

private theorem norm_intervalSum_lt_of_cutoff (hp : χ.IsPrimitive) (hχ : χ ≠ 1)
    (M : ℤ) (N : ℕ) {k : ℝ} (hk : 1 ≤ k)
    (h : ∀ n : ℕ, π * ‖χ.intervalSum M N‖ <
      √q * k * (log n + eulerMascheroniConstant + log 2 + 1 / n) +
        π + 4 * q / π * log (4 * q / π) / (2 * n + 1)) :
    π * ‖χ.intervalSum M N‖ < √q * k * (log q / 2 + log (log q) + π) := by
  rcases le_or_gt q 10 with hq | hq
  · have hq₃ : (3 : ℝ) ≤ q := by exact_mod_cast three_le_level_of_ne_one hχ
    have hl := one_lt_log_of_three_le hq₃
    have hll := log_pos hl
    calc
      _ < π * (2 / π * √q * log (4 * q / π)) :=
        mul_lt_mul_of_pos_left (χ.norm_intervalSum_lt_two_div_pi_mul_sqrt_mul_log hp hχ M N) pi_pos
      _ = √q * (2 * log (4 * q / π)) := by field_simp
      _ ≤ √q * (log q / 2 + log (log q) + π) :=
        mul_le_mul_of_nonneg_left (classical_le_pomerance hq₃ (by exact_mod_cast hq))
          (sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sqrt_nonneg _) hk)
        (by linarith [pi_pos])
  · have hq' : (11 : ℝ) ≤ q := by exact_mod_cast hq
    exact (h _).trans_le (pomerance_cutoff_le hq' hk)

/-- **Pomerance's Pólya–Vinogradov inequality for odd characters.** Every interval sum of
an odd primitive character has leading constant `1 / (2π)`, with no restriction on the level. -/
theorem Odd.norm_intervalSum_lt_pomerance (ho : χ.Odd) (hp : χ.IsPrimitive) (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ <
      1 / (2 * π) * √q * log q + 1 / π * √q * log (log q) + √q := by
  rw [← mul_lt_mul_iff_right₀ pi_pos]
  refine (norm_intervalSum_lt_of_cutoff hp ho.ne_one M N le_rfl ?_).trans_eq ?_
  · simpa only [mul_one] using ho.pi_mul_norm_intervalSum_lt hp M N
  · field_simp

/-- **Pomerance's Pólya–Vinogradov inequality for even characters.** For every even primitive
nonprincipal character, the leading constant is `2 / π²`. The coefficient `4 / π` of `√q`
improves Pomerance's `3 / 2`. -/
theorem Even.norm_intervalSum_lt_pomerance (he : χ.Even) (hp : χ.IsPrimitive) (hχ : χ ≠ 1)
    (M : ℤ) (N : ℕ) :
    ‖χ.intervalSum M N‖ <
      2 / π ^ 2 * √q * log q + 4 / π ^ 2 * √q * log (log q) + 4 / π * √q := by
  have hk : 1 ≤ 4 / π := (one_le_div pi_pos).mpr (by linarith [pi_lt_d2])
  rw [← mul_lt_mul_iff_right₀ pi_pos]
  refine (norm_intervalSum_lt_of_cutoff hp hχ M N hk
    (he.pi_mul_norm_intervalSum_lt hp hχ M N)).trans_eq ?_
  field_simp
  ring

end DirichletCharacter
