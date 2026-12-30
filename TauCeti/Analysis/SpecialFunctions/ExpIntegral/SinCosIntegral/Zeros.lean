/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.IntegralRepresentations
import TauCeti.Order.Northcott.Enumeration

/-!
# The real zeros of the sine and cosine integrals

The functions `si(x) = Si(x) − π/2` and `Ci(x)` of a real variable `x` have infinitely many zeros,
all positive and simple (DLMF §6.13). The extrema of `si` on `(0, ∞)` are at the points `nπ`, those
of `Ci` at the points `(n + 1/2)π`, and there is exactly one zero between any two consecutive ones.

The signs at the extrema come from

`Ci(x) sin x − si(x) cos x = ∫₀^∞ e^{−xt}/(1 + t²) dt > 0` for `x > 0`

(DLMF 6.2.17 and 6.7.13): at `x = nπ` and at `x = (n + 1/2)π` one of the two terms on the left
vanishes. Between two consecutive extrema the function is strictly monotone and changes sign. The
interval `(0, π/2)` contains a zero of `Ci` because `Ci(e⁻¹) ≤ γ − 1 < 0`.

## Main results

* `TauCeti.neg_one_pow_mul_sineIntegral_nat_mul_pi_sub_neg`,
  `TauCeti.neg_one_pow_mul_re_cosIntegral_pos`: the signs of `si(nπ)` and of `Ci((n + 1/2)π)`.
* `TauCeti.existsUnique_sinIntegralTail_eq_zero`, `TauCeti.existsUnique_cosIntegral_eq_zero`:
  `si` has exactly one zero in `(nπ, (n + 1)π)`, and `Ci` has exactly one zero in
  `((n − 1/2)π, (n + 1/2)π)`, for every `n : ℕ`.
* `TauCeti.pos_of_sinIntegralTail_eq_zero`, `TauCeti.pos_of_cosIntegral_eq_zero`: all real zeros
  are positive.
* `TauCeti.deriv_sinIntegralTail_ne_zero_of_eq_zero`,
  `TauCeti.deriv_cosIntegral_ne_zero_of_eq_zero`: all real zeros are simple.
* `TauCeti.exists_strictMono_range_eq_setOf_sinIntegralTail_eq_zero`,
  `TauCeti.exists_strictMono_range_eq_setOf_cosIntegral_eq_zero`: the real zeros are the values of
  a strictly increasing sequence, whose term number `n` lies in the interval above.

## References

* NIST *Digital Library of Mathematical Functions*, §6.13, <https://dlmf.nist.gov/6.13>.

The proofs follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ExpIntegrals/RealZeros.lean`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

/-! ### Signs at the extrema -/

/-- `Ci(x) sin x − si(x) cos x = ∫₀^∞ e^{−xt}/(1 + t²) dt` for `x > 0`. -/
private theorem re_cosIntegral_mul_sin_sub_eq_integral {x : ℝ} (hx : 0 < x) :
    (cosIntegral x).re * Real.sin x - (Real.sineIntegral x - π / 2) * Real.cos x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) / (1 + t ^ 2) := by
  have h₁ (t : ℝ) : (x : ℂ) * (t + 1 * I) ∈ slitPlane := .inr (by simp [hx.ne'])
  have h₂ (t : ℝ) : (x : ℂ) * (t - 1 * I) ∈ slitPlane := .inr (by simp [hx.ne'])
  have h := integral_exp_neg_mul_div_sq_add_sq (c := x) (a := 1) (x := 0) (by simpa using hx.le)
    one_ne_zero (fun t _ ↦ h₁ t) fun t _ ↦ h₂ t
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  rw [ofReal_re_cosIntegral hx.le]
  have hsi : (Real.sineIntegral x : ℂ) - π / 2 =
      I / 2 * (expIntegralE 1 (-I * x) - expIntegralE 1 (I * x)) := by
    rw [← sinIntegral_ofReal, sinIntegral_eq_expIntegralE (by simpa using hx), add_sub_cancel_right]
  rw [hsi, cosIntegral_eq_expIntegralE (by simpa using hx), Complex.sin, Complex.cos]
  simp only [one_pow, one_mul, mul_one, ofReal_zero, zero_sub, zero_add] at h
  rw [h, show (x : ℂ) * -I = -I * x by ring, show (x : ℂ) * I = I * x by ring,
    show -(x : ℂ) * I = -(I * x) by ring, div_eq_mul_inv _ (2 * I), mul_inv, inv_I]
  ring

/-- `Ci(x) sin x − si(x) cos x > 0` for `x ≥ 0`. -/
private theorem re_cosIntegral_mul_sin_sub_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < (cosIntegral x).re * Real.sin x - (Real.sineIntegral x - π / 2) * Real.cos x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.pi_pos]
  have hpos (t : ℝ) : 0 < Real.exp (-(x * t)) / (1 + t ^ 2) := by positivity
  rw [re_cosIntegral_mul_sin_sub_eq_integral hx, setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall fun t ↦ (hpos t).le)]
  · rw [Function.support_eq_univ fun t ↦ (hpos t).ne']
    simp
  · refine integrable_inv_one_add_sq.integrableOn.mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (hpos t).le, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (by nlinarith))

/-- `(−1)ⁿ si(nπ) < 0` for every `n : ℕ`, where `si(x) = Si(x) − π/2`: the extrema of `si` have
alternating signs. -/
theorem neg_one_pow_mul_sineIntegral_nat_mul_pi_sub_neg (n : ℕ) :
    (-1) ^ n * (Real.sineIntegral (n * π) - π / 2) < 0 := by
  have h := re_cosIntegral_mul_sin_sub_pos (x := n * π) (by positivity)
  rw [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi] at h
  linarith

/-- `(−1)ⁿ Ci((n + 1/2)π) > 0` for every `n : ℕ`: the extrema of `Ci` have alternating signs. -/
theorem neg_one_pow_mul_re_cosIntegral_pos (n : ℕ) :
    0 < (-1) ^ n * (cosIntegral (((n + 1 / 2) * π : ℝ) : ℂ)).re := by
  have h := re_cosIntegral_mul_sin_sub_pos (x := (n + 1 / 2) * π) (by positivity)
  have hx : ((n : ℝ) + 1 / 2) * π = π / 2 + n * π := by ring
  rw [hx, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi, Real.sin_pi_div_two,
    Real.cos_pi_div_two, ← hx] at h
  linarith

/-! ### Zeros of the tail sine integral -/

/-- On the real axis `si(x) = 0` means `Si(x) = π/2`. -/
theorem sinIntegralTail_ofReal_eq_zero_iff {x : ℝ} :
    sinIntegralTail x = 0 ↔ Real.sineIntegral x = π / 2 := by
  rw [sinIntegralTail_ofReal, ofReal_eq_zero, sub_eq_zero]

/-- Every real zero of `si` is positive. -/
theorem pos_of_sinIntegralTail_eq_zero {x : ℝ} (h : sinIntegralTail x = 0) : 0 < x := by
  rw [sinIntegralTail_ofReal_eq_zero_iff] at h
  by_contra! hx
  have := Real.sineIntegral_nonneg (neg_nonneg.2 hx)
  rw [Real.sineIntegral_neg, h] at this
  linarith [Real.pi_pos]

/-- `(−1)ⁿ si` is strictly increasing on `[nπ, (n + 1)π]`. -/
private theorem strictMonoOn_neg_one_pow_mul_sineIntegral_sub (n : ℕ) :
    StrictMonoOn (fun x ↦ (-1) ^ n * (Real.sineIntegral x - π / 2))
      (Icc (n * π) ((n + 1) * π)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (continuous_const.mul (Real.continuous_sineIntegral.sub continuous_const)).continuousOn
    (fun x _ ↦ (((Real.hasDerivAt_sineIntegral x).sub_const _).const_mul _).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
  rw [Real.sinc_of_ne_zero hx0.ne', ← mul_div_assoc, ← Real.sin_sub_nat_mul_pi]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])) hx0

/-- **DLMF §6.13.** `si` has exactly one zero in `(nπ, (n + 1)π)`, for every `n : ℕ`. -/
theorem existsUnique_sinIntegralTail_eq_zero (n : ℕ) :
    ∃! x : ℝ, x ∈ Ioo (n * π) ((n + 1) * π) ∧ sinIntegralTail x = 0 := by
  have hmono := strictMonoOn_neg_one_pow_mul_sineIntegral_sub n
  have hzero (x : ℝ) : sinIntegralTail x = 0 ↔
      (-1) ^ n * (Real.sineIntegral x - π / 2) = 0 := by
    rw [sinIntegralTail_ofReal_eq_zero_iff]
    simp [sub_eq_zero]
  have hr := neg_one_pow_mul_sineIntegral_nat_mul_pi_sub_neg (n + 1)
  rw [pow_succ, mul_neg_one, neg_mul, neg_lt_zero, Nat.cast_add_one] at hr
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by nlinarith [Real.pi_pos])
    (continuous_const.mul (Real.continuous_sineIntegral.sub continuous_const)).continuousOn
    ⟨neg_one_pow_mul_sineIntegral_nat_mul_pi_sub_neg n, hr⟩
  exact ⟨x, ⟨hx, (hzero x).2 hx0⟩, fun y ⟨hy, hy0⟩ ↦ hmono.injOn (Ioo_subset_Icc_self hy)
    (Ioo_subset_Icc_self hx) (((hzero y).1 hy0).trans hx0.symm)⟩

/-- `si(nπ) ≠ 0` for every `n : ℕ`. -/
theorem sinIntegralTail_nat_mul_pi_ne_zero (n : ℕ) : sinIntegralTail ((n * π : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := neg_one_pow_mul_sineIntegral_nat_mul_pi_sub_neg n
  simp [sinIntegralTail_ofReal_eq_zero_iff.1 h] at this

/-- **DLMF §6.13.** Every real zero of `si` is simple. -/
theorem deriv_sinIntegralTail_ne_zero_of_eq_zero {x : ℝ} (h : sinIntegralTail x = 0) :
    deriv sinIntegralTail x ≠ 0 := by
  have hx := pos_of_sinIntegralTail_eq_zero h
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [deriv_sinIntegralTail hx0]
  refine div_ne_zero (fun hsin ↦ ?_) hx0
  obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 (by exact_mod_cast hsin)
  lift n to ℕ using by exact_mod_cast (pos_of_mul_pos_left hx Real.pi_pos.le).le
  exact sinIntegralTail_nat_mul_pi_ne_zero n h

/-- **DLMF §6.13.** The real zeros of `si` are the values of a strictly increasing sequence
`s : ℕ → ℝ`, with `s n` in `(nπ, (n + 1)π)`. -/
theorem exists_strictMono_range_eq_setOf_sinIntegralTail_eq_zero :
    ∃ s : ℕ → ℝ, StrictMono s ∧ (∀ n : ℕ, s n ∈ Ioo (n * π) ((n + 1) * π)) ∧
      range s = {x : ℝ | sinIntegralTail x = 0} := by
  have h := exists_strictMono_range_eq_of_existsUnique_mem_Ioo
    (S := {x : ℝ | sinIntegralTail x = 0}) (t := fun n : ℕ ↦ n * π)
    (fun x hx ↦ by simpa using pos_of_sinIntegralTail_eq_zero hx)
    (fun x _ ↦ (exists_nat_gt (x / π)).imp fun n hn ↦ (div_lt_iff₀ Real.pi_pos).1 hn)
    sinIntegralTail_nat_mul_pi_ne_zero
    (fun n ↦ by simpa using existsUnique_sinIntegralTail_eq_zero n)
  simpa using h

/-! ### Zeros of the cosine integral -/

/-- Every real zero of `Ci` is positive. On the negative real axis `Ci` has imaginary part `π`, and
its junk value at `0` is `γ ≠ 0`. -/
theorem pos_of_cosIntegral_eq_zero {x : ℝ} (h : cosIntegral x = 0) : 0 < x := by
  by_contra! hx
  rcases hx.eq_or_lt with rfl | hx
  · have hγ := Real.one_half_lt_eulerMascheroniConstant
    simp only [cosIntegral_def, ofReal_zero, cosIntegralCin_zero, log_zero, neg_zero, zero_add,
      ofReal_eq_zero] at h
    linarith
  · have him := congrArg Complex.im h
    simp [cosIntegral_def, log_im, arg_ofReal_of_neg hx, Real.pi_ne_zero] at him

/-- For `x ≥ 0`, `Ci(x) = 0` holds when the real part vanishes. -/
private theorem cosIntegral_ofReal_eq_zero_iff {x : ℝ} (hx : 0 ≤ x) :
    cosIntegral x = 0 ↔ (cosIntegral x).re = 0 := by
  rw [← ofReal_eq_zero, ofReal_re_cosIntegral hx]

/-- `Ci(e⁻¹) < 0`. -/
private theorem re_cosIntegral_exp_neg_one_neg : (cosIntegral (Real.exp (-1) : ℝ)).re < 0 := by
  have hmono : MonotoneOn (fun x : ℝ ↦ (cosIntegralCin x).re) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      continuous_re_cosIntegralCin.continuousOn
      (fun x _ ↦ (hasDerivAt_re_cosIntegralCin x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    exact div_nonneg (sub_nonneg.2 (Real.cos_le_one x)) (le_of_lt hx)
  have h := hmono self_mem_Ici (Real.exp_pos (-1)).le (Real.exp_pos (-1)).le
  simp only [ofReal_zero, cosIntegralCin_zero, zero_re] at h
  rw [re_cosIntegral_ofReal, Real.log_exp]
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]

/-- `(−1)ⁿ Ci` is strictly increasing on the positive part of `[(n − 1/2)π, (n + 1/2)π]`. -/
private theorem strictMonoOn_neg_one_pow_mul_re_cosIntegral (n : ℕ) :
    StrictMonoOn (fun x : ℝ ↦ (-1) ^ n * (cosIntegral x).re)
      (Ioi 0 ∩ Icc ((n - 1 / 2) * π) ((n + 1 / 2) * π)) := by
  have hderiv (x : ℝ) (hx : 0 < x) :=
    (hasDerivAt_re_cosIntegral hx.ne').const_mul ((-1 : ℝ) ^ n)
  refine strictMonoOn_of_hasDerivWithinAt_pos ((convex_Ioi 0).inter (convex_Icc _ _))
    (fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx).1).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_inter, interior_Ioi, interior_Icc] at hx
  rw [← mul_div_assoc, ← Real.cos_sub_nat_mul_pi]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩) hx.1

/-- The positive part of `[(n − 1/2)π, (n + 1/2)π)` contains a point where `(−1)ⁿ Ci` is
negative. -/
private theorem exists_neg_one_pow_mul_re_cosIntegral_neg (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ a ∈ Ico ((n - 1 / 2) * π) ((n + 1 / 2) * π) ∧
      (-1) ^ n * (cosIntegral a).re < 0 := by
  cases n with
  | zero =>
    have h : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have hexp := Real.exp_pos (-1)
    refine ⟨Real.exp (-1), hexp, ⟨?_, ?_⟩, by simpa using re_cosIntegral_exp_neg_one_neg⟩ <;>
      rw [Nat.cast_zero] <;> linarith [Real.two_le_pi]
  | succ m =>
    have h := neg_one_pow_mul_re_cosIntegral_pos m
    refine ⟨(m + 1 / 2) * π, by positivity, ⟨?_, ?_⟩, by rw [pow_succ]; linarith⟩ <;>
      rw [Nat.cast_add_one] <;> nlinarith [Real.pi_pos]

/-- **DLMF §6.13.** `Ci` has exactly one real zero in `((n − 1/2)π, (n + 1/2)π)`, for every
`n : ℕ`. For `n = 0` it lies in `(0, π/2)`, by `TauCeti.pos_of_cosIntegral_eq_zero`. -/
theorem existsUnique_cosIntegral_eq_zero (n : ℕ) :
    ∃! x : ℝ, x ∈ Ioo ((n - 1 / 2) * π) ((n + 1 / 2) * π) ∧ cosIntegral x = 0 := by
  have hmono := strictMonoOn_neg_one_pow_mul_re_cosIntegral n
  have hzero {x : ℝ} (hx : 0 < x) :
      cosIntegral x = 0 ↔ (-1) ^ n * (cosIntegral x).re = 0 := by
    simp [cosIntegral_ofReal_eq_zero_iff hx.le]
  obtain ⟨a, ha0, ha, hneg⟩ := exists_neg_one_pow_mul_re_cosIntegral_neg n
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo ha.2.le
    (fun y hy ↦ ((hasDerivAt_re_cosIntegral (ha0.trans_le hy.1).ne').const_mul
      ((-1 : ℝ) ^ n)).continuousAt.continuousWithinAt)
    ⟨hneg, neg_one_pow_mul_re_cosIntegral_pos n⟩
  have hxpos : 0 < x := ha0.trans hx.1
  have hxI := Ioo_subset_Ioo_left ha.1 hx
  refine ⟨x, ⟨hxI, (hzero hxpos).2 hx0⟩, fun y ⟨hy, hy0⟩ ↦ ?_⟩
  have hypos := pos_of_cosIntegral_eq_zero hy0
  exact hmono.injOn ⟨hypos, Ioo_subset_Icc_self hy⟩ ⟨hxpos, Ioo_subset_Icc_self hxI⟩
    (((hzero hypos).1 hy0).trans hx0.symm)

/-- `Ci((n + 1/2)π) ≠ 0` for every `n : ℕ`. -/
theorem cosIntegral_nat_add_half_mul_pi_ne_zero (n : ℕ) :
    cosIntegral (((n + 1 / 2) * π : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := neg_one_pow_mul_re_cosIntegral_pos n
  simp only [h, zero_re, mul_zero, lt_irrefl] at this

/-- **DLMF §6.13.** Every real zero of `Ci` is simple. -/
theorem deriv_cosIntegral_ne_zero_of_eq_zero {x : ℝ} (h : cosIntegral x = 0) :
    deriv cosIntegral x ≠ 0 := by
  have hx := pos_of_cosIntegral_eq_zero h
  rw [deriv_cosIntegral (ofReal_mem_slitPlane.2 hx)]
  refine div_ne_zero (fun hcos ↦ ?_) (ofReal_ne_zero.2 hx.ne')
  obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 (by exact_mod_cast hcos : Real.cos x = 0)
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) < 2 * n + 1 := by
      by_contra! hle
      nlinarith [Real.pi_pos]
    have : 0 < 2 * n + 1 := by exact_mod_cast this
    omega
  lift n to ℕ using hn0
  refine cosIntegral_nat_add_half_mul_pi_ne_zero n ?_
  rwa [show ((n : ℝ) + 1 / 2) * π = x by rw [hn]; push_cast; ring]

/-- **DLMF §6.13.** The real zeros of `Ci` are the values of a strictly increasing sequence
`c : ℕ → ℝ`, with `c n` in `((n − 1/2)π, (n + 1/2)π)`. All `c n` are positive, by
`TauCeti.pos_of_cosIntegral_eq_zero`. -/
theorem exists_strictMono_range_eq_setOf_cosIntegral_eq_zero :
    ∃ c : ℕ → ℝ, StrictMono c ∧ (∀ n : ℕ, c n ∈ Ioo ((n - 1 / 2) * π) ((n + 1 / 2) * π)) ∧
      range c = {x : ℝ | cosIntegral x = 0} := by
  have hsucc (n : ℕ) : (((n + 1 : ℕ) : ℝ) - 1 / 2) * π = (n + 1 / 2) * π := by push_cast; ring
  have h := exists_strictMono_range_eq_of_existsUnique_mem_Ioo
    (S := {x : ℝ | cosIntegral x = 0}) (t := fun n : ℕ ↦ (n - 1 / 2) * π)
    (fun x hx ↦ lt_trans (by simp [Real.pi_pos]) (pos_of_cosIntegral_eq_zero hx))
    (fun x _ ↦ (exists_nat_gt (x / π + 1 / 2)).imp fun n hn ↦
      (div_lt_iff₀ Real.pi_pos).1 (lt_sub_iff_add_lt.2 hn))
    (fun n hn ↦ by
      cases n with
      | zero =>
        have := pos_of_cosIntegral_eq_zero hn
        rw [Nat.cast_zero] at this
        linarith [Real.pi_pos]
      | succ n =>
        rw [hsucc] at hn
        exact cosIntegral_nat_add_half_mul_pi_ne_zero n hn)
    (fun n ↦ by simpa only [hsucc, mem_ofPred_eq] using existsUnique_cosIntegral_eq_zero n)
  simpa only [hsucc] using h

end TauCeti
