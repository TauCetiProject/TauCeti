/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The power series of the inverse error function

On the whole interval `(-1, 1)` the inverse error function is the sum of its Maclaurin series
(DLMF 7.17.2)

`erfInv x = ∑ a_m t^{2m+1}`, `t = √π x / 2`,

whose coefficients are given by `a₀ = 1` and the recursion (DLMF 7.17.2_5)

`a_{m+1} = 1/(2m+3) ∑_{n ≤ m} (2n+1)/(m−n+1) a_n a_{m−n}`.

The function `g(t) = erfInv (2t/√π)` solves `g′ = e^{g²}`, so `(e^{−g²})′ = −2g` and
`g′ (1 − 2∫₀ᵗ g) = 1`; the recursion is this equation for the coefficients. Since they are
positive, the recursion also bounds every partial sum of the series of `g′` by `g′` itself, by
induction on the number of terms. This gives convergence up to the singularity `t = √π/2` of `g`,
without any estimate of the size of the coefficients.

## Main definitions

* `Real.erfInvCoeff`: the coefficients `a_m`.

## Main results

* `Real.erfInvCoeff_succ`: the recursion DLMF 7.17.2_5.
* `Real.erfInvCoeff_one`, `Real.erfInvCoeff_two`, `Real.erfInvCoeff_three`: the values `1/3`,
  `7/30` and `127/630` printed in DLMF 7.17.2.
* `Real.hasSum_erfInv`: the expansion DLMF 7.17.2 for `|x| < 1`.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.17(ii)](https://dlmf.nist.gov/7.17.ii).
-/

public section

open Finset Set TauCeti.Real

open scoped Real

namespace Real

/-! ### The coefficients -/

/-- The coefficients `a_m` of the expansion `erfInv x = ∑ a_m (√π x / 2)^{2m+1}` of the inverse
error function, defined by the recursion DLMF 7.17.2_5. -/
noncomputable def erfInvCoeff : ℕ → ℝ
  | 0 => 1
  | m + 1 => 1 / (2 * m + 3) * ∑ n : Fin (m + 1),
      (2 * (n : ℝ) + 1) / (m - n + 1) * erfInvCoeff n * erfInvCoeff (m - n)

/-- The leading coefficient is `a₀ = 1`. -/
@[simp]
theorem erfInvCoeff_zero : erfInvCoeff 0 = 1 := by rw [erfInvCoeff]

/-- **DLMF 7.17.2_5**: the recursion for the coefficients of the inverse error function. -/
theorem erfInvCoeff_succ (m : ℕ) :
    erfInvCoeff (m + 1) = 1 / (2 * m + 3) * ∑ n ∈ range (m + 1),
      (2 * (n : ℝ) + 1) / (m - n + 1) * erfInvCoeff n * erfInvCoeff (m - n) := by
  rw [erfInvCoeff, Finset.sum_range]

/-- The coefficient `a₁ = 1/3` of DLMF 7.17.2. -/
@[simp]
theorem erfInvCoeff_one : erfInvCoeff 1 = 1 / 3 := by
  norm_num [erfInvCoeff_succ]

/-- The coefficient `a₂ = 7/30` of DLMF 7.17.2. -/
@[simp]
theorem erfInvCoeff_two : erfInvCoeff 2 = 7 / 30 := by
  norm_num [erfInvCoeff_succ 1, sum_range_succ, erfInvCoeff_one]

/-- The coefficient `a₃ = 127/630` of DLMF 7.17.2. -/
@[simp]
theorem erfInvCoeff_three : erfInvCoeff 3 = 127 / 630 := by
  norm_num [erfInvCoeff_succ 2, sum_range_succ, erfInvCoeff_one, erfInvCoeff_two]

/-- The coefficients of the inverse error function are positive. -/
theorem erfInvCoeff_pos (m : ℕ) : 0 < erfInvCoeff m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [erfInvCoeff_succ]
      refine mul_pos (by positivity) (sum_pos (fun n hn => ?_) nonempty_range_add_one)
      have hnm : n ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hn)
      have hcast : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
      have := ih n (by omega)
      have := ih (m - n) (by omega)
      have : (0 : ℝ) < m - n + 1 := by linarith
      positivity

/-! ### The three series

For the partial sums, `t ↦ ∑ a_m t^{2m+1}` is compared with `g(t) = erfInv (2t/√π)`, its
derivative `∑ (2m+1) a_m t^{2m}` with `e^{g²}`, and `∑ a_m t^{2m+2}/(m+1)`, whose derivative is
twice the first sum, with `1 − e^{−g²}`. -/

/-- The recursion for the terms of the differentiated series: they are those of the Cauchy product
of the series for `g′` and `1 − e^{−g²}`. -/
private theorem term_deriv_succ (m : ℕ) (t : ℝ) :
    (2 * ((m + 1 : ℕ) : ℝ) + 1) * erfInvCoeff (m + 1) * t ^ (2 * (m + 1)) =
      ∑ n ∈ range (m + 1), ((2 * (n : ℝ) + 1) * erfInvCoeff n * t ^ (2 * n)) *
        (erfInvCoeff (m - n) / ((m - n : ℕ) + 1) * t ^ (2 * (m - n) + 2)) := by
  have h3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  rw [erfInvCoeff_succ, show (2 * ((m + 1 : ℕ) : ℝ) + 1) = 2 * m + 3 by push_cast; ring,
    ← mul_assoc, mul_one_div_cancel h3, one_mul, sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have hnm : n ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hn)
  rw [Nat.cast_sub hnm, show 2 * (m + 1) = 2 * n + (2 * (m - n) + 2) by omega, pow_add]
  ring

private theorem term_deriv_nonneg (m : ℕ) (t : ℝ) :
    0 ≤ (2 * (m : ℝ) + 1) * erfInvCoeff m * t ^ (2 * m) := by
  have := erfInvCoeff_pos m
  have := (even_two_mul m).pow_nonneg t
  positivity

private theorem term_antideriv_nonneg (m : ℕ) (t : ℝ) :
    0 ≤ erfInvCoeff m / ((m : ℝ) + 1) * t ^ (2 * m + 2) := by
  have := erfInvCoeff_pos m
  have := (even_two_mul (m + 1)).pow_nonneg t
  rw [show 2 * m + 2 = 2 * (m + 1) by ring]
  positivity

private theorem hasDerivAt_term (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t => erfInvCoeff m * t ^ (2 * m + 1))
      ((2 * (m : ℝ) + 1) * erfInvCoeff m * t ^ (2 * m)) t := by
  refine ((hasDerivAt_pow (2 * m + 1) t).const_mul (erfInvCoeff m)).congr_deriv ?_
  push_cast [Nat.add_sub_cancel]
  ring

private theorem hasDerivAt_term_antideriv (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t => erfInvCoeff m / ((m : ℝ) + 1) * t ^ (2 * m + 2))
      (2 * (erfInvCoeff m * t ^ (2 * m + 1))) t := by
  refine ((hasDerivAt_pow (2 * m + 2) t).const_mul (erfInvCoeff m / (m + 1))).congr_deriv ?_
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega]
  push_cast
  field_simp

/-! ### The partial sums stay below the inverse error function -/

/-- For `|t| < √π/2`, the argument `t / (√π/2)` lies in the domain of `erfInv`. -/
private theorem div_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-(√π / 2)) (√π / 2)) :
    t / (√π / 2) ∈ Ioo (-1 : ℝ) 1 := by
  have hT : 0 < √π / 2 := by positivity
  exact ⟨by rw [lt_div_iff₀ hT]; linarith [ht.1], by rw [div_lt_one hT]; exact ht.2⟩

/-- The rescaled inverse error function `g(t) = erfInv (2t/√π)` solves `g′ = e^{g²}`. -/
private theorem hasDerivAt_erfInv_div {t : ℝ} (ht : t ∈ Ioo (-(√π / 2)) (√π / 2)) :
    HasDerivAt (fun t => erfInv (t / (√π / 2))) (rexp (erfInv (t / (√π / 2)) ^ 2)) t := by
  refine ((hasDerivAt_erfInv (div_mem_Ioo ht)).comp t
    ((hasDerivAt_id t).div_const (√π / 2))).congr_deriv ?_
  field_simp

/-- If `f(0) ≤ g(0)` and `f′ ≤ g′` on `[0, T)`, then `f ≤ g` on `[0, T)`. -/
private theorem le_of_hasDerivAt_le {f g f' g' : ℝ → ℝ} {T : ℝ} (h0 : f 0 ≤ g 0)
    (hf : ∀ t ∈ Ico 0 T, HasDerivAt f (f' t) t) (hg : ∀ t ∈ Ico 0 T, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Ico 0 T, f' t ≤ g' t) {t : ℝ} (ht : t ∈ Ico 0 T) : f t ≤ g t := by
  have hsub {s : ℝ} (hs : s ∈ Icc 0 t) : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
  exact image_le_of_deriv_right_le_deriv_boundary
    (fun s hs => (hf s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt) h0
    (fun s hs => (hg s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hg s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt)
    (fun s hs => h s (hsub (Ico_subset_Icc_self hs))) (right_mem_Icc.2 ht.1)

/-- If the partial sums of the differentiated series are at most `g′ = e^{g²}` on `[0, √π/2)`, then
the partial sums of `∑ a_m t^{2m+2}/(m+1)` are at most `1 − e^{−g²}` there. -/
private theorem sum_antideriv_le {N : ℕ}
    (h : ∀ t ∈ Ico 0 (√π / 2), ∑ m ∈ range N, (2 * (m : ℝ) + 1) * erfInvCoeff m * t ^ (2 * m) ≤
      rexp (erfInv (t / (√π / 2)) ^ 2)) {t : ℝ} (ht : t ∈ Ico 0 (√π / 2)) :
    ∑ m ∈ range N, erfInvCoeff m / ((m : ℝ) + 1) * t ^ (2 * m + 2) ≤
      1 - rexp (-erfInv (t / (√π / 2)) ^ 2) := by
  have hmem {t : ℝ} (ht : t ∈ Ico 0 (√π / 2)) : t ∈ Ioo (-(√π / 2)) (√π / 2) :=
    ⟨by linarith [ht.1, ht.2], ht.2⟩
  have hle (t : ℝ) (ht : t ∈ Ico 0 (√π / 2)) :
      ∑ m ∈ range N, erfInvCoeff m * t ^ (2 * m + 1) ≤ erfInv (t / (√π / 2)) :=
    le_of_hasDerivAt_le (by simp) (fun s _ => .fun_sum fun m _ => hasDerivAt_term m s)
      (fun s hs => hasDerivAt_erfInv_div (hmem hs)) h ht
  refine le_of_hasDerivAt_le (g := fun t => 1 - rexp (-erfInv (t / (√π / 2)) ^ 2))
    (g' := fun t => 2 * erfInv (t / (√π / 2))) (by simp)
    (fun s _ => .fun_sum fun m _ => hasDerivAt_term_antideriv m s) (fun s hs => ?_)
    (fun s hs => ?_) ht
  · refine (((hasDerivAt_erfInv_div (hmem hs)).pow 2).neg.exp.const_sub 1).congr_deriv ?_
    have hexp := Real.exp_add (-erfInv (s / (√π / 2)) ^ 2) (erfInv (s / (√π / 2)) ^ 2)
    rw [neg_add_cancel, Real.exp_zero] at hexp
    simp only [Pi.neg_apply, Pi.pow_apply]
    linear_combination (-2 * erfInv (s / (√π / 2))) * hexp
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hle s hs) zero_le_two

/-- On `[0, √π/2)`, every partial sum of the differentiated series is at most `g′ = e^{g²}`. -/
private theorem sum_deriv_le (N : ℕ) {t : ℝ} (ht : t ∈ Ico 0 (√π / 2)) :
    ∑ m ∈ range N, (2 * (m : ℝ) + 1) * erfInvCoeff m * t ^ (2 * m) ≤
      rexp (erfInv (t / (√π / 2)) ^ 2) := by
  induction N generalizing t with
  | zero => simpa using (Real.exp_pos _).le
  | succ N ih =>
    have hU := sum_antideriv_le (fun t ht => ih ht) ht
    -- the terms of index `m + 1`, `m < N`, form a triangle inside the square `N × N`
    have hsq : ∑ m ∈ range N, (2 * ((m + 1 : ℕ) : ℝ) + 1) * erfInvCoeff (m + 1) *
          t ^ (2 * (m + 1)) ≤
        (∑ n ∈ range N, (2 * (n : ℝ) + 1) * erfInvCoeff n * t ^ (2 * n)) *
          ∑ k ∈ range N, erfInvCoeff k / ((k : ℝ) + 1) * t ^ (2 * k + 2) := by
      simp only [term_deriv_succ]
      rw [sum_range_diag_flip N fun n k => ((2 * (n : ℝ) + 1) * erfInvCoeff n * t ^ (2 * n)) *
        (erfInvCoeff k / ((k : ℝ) + 1) * t ^ (2 * k + 2)), sum_mul_sum]
      exact sum_le_sum fun n _ => sum_le_sum_of_subset_of_nonneg (range_mono (N.sub_le n))
        fun k _ _ => mul_nonneg (term_deriv_nonneg n t) (term_antideriv_nonneg k t)
    rw [sum_range_succ']
    have hexp : rexp (erfInv (t / (√π / 2)) ^ 2) * rexp (-erfInv (t / (√π / 2)) ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have := hsq.trans (mul_le_mul (ih ht) hU (sum_nonneg fun k _ => term_antideriv_nonneg k t)
      (Real.exp_pos _).le)
    simp only [CharP.cast_eq_zero, mul_zero, zero_add, erfInvCoeff_zero, pow_zero, mul_one]
    linarith

/-! ### The sum of the series -/

private theorem summable_term_deriv {t : ℝ} (ht : |t| < √π / 2) :
    Summable fun m : ℕ => (2 * (m : ℝ) + 1) * erfInvCoeff m * t ^ (2 * m) := by
  have h := summable_of_sum_range_le (fun m => term_deriv_nonneg m |t|) fun N =>
    sum_deriv_le N ⟨abs_nonneg t, ht⟩
  simpa only [(even_two_mul _).pow_abs] using h

private theorem summable_term_antideriv {t : ℝ} (ht : |t| < √π / 2) :
    Summable fun m : ℕ => erfInvCoeff m / ((m : ℝ) + 1) * t ^ (2 * m + 2) := by
  have h := summable_of_sum_range_le (fun m => term_antideriv_nonneg m |t|) fun N =>
    sum_antideriv_le (N := N) (fun s hs => sum_deriv_le N hs) ⟨abs_nonneg t, ht⟩
  simpa only [show ∀ m : ℕ, 2 * m + 2 = 2 * (m + 1) from fun m => by ring,
    (even_two_mul _).pow_abs] using h

private theorem summable_term {t : ℝ} (ht : |t| < √π / 2) :
    Summable fun m : ℕ => erfInvCoeff m * t ^ (2 * m + 1) := by
  refine Summable.of_norm_bounded ((summable_term_deriv ht).mul_right |t|) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (erfInvCoeff_pos m), abs_pow, pow_succ,
    (even_two_mul m).pow_abs, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    ((even_two_mul m).pow_nonneg t)) (abs_nonneg t)
  nlinarith [erfInvCoeff_pos m, (m.cast_nonneg : (0 : ℝ) ≤ m)]

/-- The recursion for the coefficients, summed: `s′ = 1 + s′ U`, where `s′ = ∑ (2m+1) a_m t^{2m}`
and `U = ∑ a_m t^{2m+2}/(m+1)`. -/
private theorem tsum_deriv_eq {t : ℝ} (ht : |t| < √π / 2) :
    ∑' m : ℕ, (2 * (m : ℝ) + 1) * erfInvCoeff m * t ^ (2 * m) =
      1 + (∑' m : ℕ, (2 * (m : ℝ) + 1) * erfInvCoeff m * t ^ (2 * m)) *
        ∑' m : ℕ, erfInvCoeff m / ((m : ℝ) + 1) * t ^ (2 * m + 2) := by
  conv_lhs => rw [(summable_term_deriv ht).tsum_eq_zero_add]
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_term_deriv ht).norm
    (summable_term_antideriv ht).norm]
  simp only [term_deriv_succ]
  simp

/-- The sum of the series is differentiable term by term. -/
private theorem hasDerivAt_tsum_term {t : ℝ} (ht : |t| < √π / 2) :
    HasDerivAt (fun t => ∑' m : ℕ, erfInvCoeff m * t ^ (2 * m + 1))
      (∑' m : ℕ, (2 * (m : ℝ) + 1) * erfInvCoeff m * t ^ (2 * m)) t := by
  obtain ⟨r, htr, hr⟩ := exists_between ht
  have hr0 : 0 < r := (abs_nonneg t).trans_lt htr
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (-r) r) (y₀ := 0)
    (summable_term_deriv (abs_of_pos hr0 ▸ hr)) isOpen_Ioo isPreconnected_Ioo
    (fun m s _ => hasDerivAt_term m s) (fun m s hs => ?_) ⟨by linarith, hr0⟩
    (summable_term (by simpa using (abs_nonneg t).trans_lt ht)) (abs_lt.1 htr)
  rw [Real.norm_of_nonneg (term_deriv_nonneg m s), ← (even_two_mul m).pow_abs s]
  have := erfInvCoeff_pos m
  gcongr
  exact (abs_lt.2 hs).le

/-- The antiderivative series is differentiable term by term. -/
private theorem hasDerivAt_tsum_term_antideriv {t : ℝ} (ht : |t| < √π / 2) :
    HasDerivAt (fun t => ∑' m : ℕ, erfInvCoeff m / ((m : ℝ) + 1) * t ^ (2 * m + 2))
      (2 * ∑' m : ℕ, erfInvCoeff m * t ^ (2 * m + 1)) t := by
  obtain ⟨r, htr, hr⟩ := exists_between ht
  have hr0 : 0 < r := (abs_nonneg t).trans_lt htr
  rw [← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (-r) r) (y₀ := 0)
    ((summable_term (abs_of_pos hr0 ▸ hr)).mul_left 2) isOpen_Ioo isPreconnected_Ioo
    (fun m s _ => hasDerivAt_term_antideriv m s) (fun m s hs => ?_) ⟨by linarith, hr0⟩
    (summable_term_antideriv (by simpa using (abs_nonneg t).trans_lt ht)) (abs_lt.1 htr)
  have := erfInvCoeff_pos m
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos this, abs_two]
  gcongr
  exact (abs_lt.2 hs).le

/-- If `U′ = 2s`, `s′ (1 − U) = 1` and `s(0) = U(0) = 0` on `(−T, T)`, then
`erf (s(t)) = 2t/√π` there: the function `(1 − U) e^{s²}` is constant, so `s′ = e^{s²}`. -/
private theorem erf_eq_of_hasDerivAt {s s' U : ℝ → ℝ} {T : ℝ} (hs0 : s 0 = 0) (hU0 : U 0 = 0)
    (hs : ∀ t ∈ Ioo (-T) T, HasDerivAt s (s' t) t)
    (hU : ∀ t ∈ Ioo (-T) T, HasDerivAt U (2 * s t) t)
    (h : ∀ t ∈ Ioo (-T) T, s' t * (1 - U t) = 1) {t : ℝ} (ht : t ∈ Ioo (-T) T) :
    erf (s t) = t / (√π / 2) := by
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := by constructor <;> linarith [ht.1, ht.2]
  have hconst (y : ℝ) (hy : y ∈ Ioo (-T) T) : (1 - U y) * rexp (s y ^ 2) = 1 := by
    have hd (y : ℝ) (hy : y ∈ Ioo (-T) T) :
        HasDerivAt (fun y => (1 - U y) * rexp (s y ^ 2)) 0 y := by
      refine (((hU y hy).const_sub 1).fun_mul ((hs y hy).fun_pow 2).exp).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      linear_combination 2 * s y * rexp (s y ^ 2) * h y hy
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).deriv) hy h0
    simpa [hs0, hU0] using this
  have hd (y : ℝ) (hy : y ∈ Ioo (-T) T) :
      HasDerivAt (fun y => erf (s y) - y / (√π / 2)) 0 y := by
    refine (((hasDerivAt_erf (s y)).comp y (hs y hy)).fun_sub
      ((hasDerivAt_id' y).div_const (√π / 2))).congr_deriv ?_
    have hs' : s' y = rexp (s y ^ 2) := by
      linear_combination rexp (s y ^ 2) * h y hy - s' y * hconst y hy
    rw [hs', mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_div_div,
      sub_self]
  have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) ht h0
  simpa [hs0, sub_eq_zero] using this

/-- **The Maclaurin series of the inverse error function** (DLMF 7.17.2): for `|x| < 1`,
`erfInv x = ∑ a_m (√π x / 2)^{2m+1}`, with the coefficients `Real.erfInvCoeff` of
DLMF 7.17.2_5. -/
theorem hasSum_erfInv {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m => erfInvCoeff m * (√π / 2 * x) ^ (2 * m + 1)) (erfInv x) := by
  have hT : 0 < √π / 2 := by positivity
  have ht : |√π / 2 * x| < √π / 2 := by
    rw [abs_mul, abs_of_pos hT]
    exact mul_lt_of_lt_one_right hT hx
  have h := erf_eq_of_hasDerivAt (by simp) (by simp)
    (fun t ht => hasDerivAt_tsum_term (abs_lt.2 ht))
    (fun t ht => hasDerivAt_tsum_term_antideriv (abs_lt.2 ht))
    (fun t ht => by linarith [tsum_deriv_eq (abs_lt.2 ht)]) (abs_lt.1 ht)
  rw [mul_div_cancel_left₀ _ hT.ne'] at h
  rw [(erfInv_eq_iff (abs_lt.1 hx)).2 h]
  exact (summable_term ht).hasSum

end Real
