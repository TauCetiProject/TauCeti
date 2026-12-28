/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Convex.HermiteHadamard
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cosecant sums and integrals

The sum of `1 / sin (π k / q)` over the nonzero frequencies `1 ≤ k < q` is bounded
by `(2q / π) log (4q / π)`. The leading constant `2 / π` is used in explicit
Pólya–Vinogradov bounds for character interval sums. Every natural power of cosecant is convex
between the poles, and the squared cosecant is log-convex there because `log ∘ sin` is concave;
for its squared and fourth powers we give integral formulas. The difference `1 / sin x - 1 / x`,
which measures how far the cosecant is from its polar part at `0`, is nondecreasing on `[0, π)`.

The midpoint integral comparison is from C. Pomerance, *Remarks on the Pólya–Vinogradov
inequality*, Integers 11 (2011), 531–542, proof of Lemma 4. Here the symmetric integral is
bounded directly by `x < tan x`, so no positive inverse-square correction is needed.
-/

public section

open Set MeasureTheory intervalIntegral
namespace Real

/-- Sine is concave between its zeros at `0` and `π`. -/
private theorem concaveOn_sin_Ioo : ConcaveOn ℝ (Ioo 0 π) sin :=
  strictConcaveOn_sin_Icc.concaveOn.subset Ioo_subset_Icc_self (convex_Ioo 0 π)

/-- Sine is positive between its zeros at `0` and `π`. -/
private theorem sin_image_Ioo_subset_Ioi : sin '' Ioo 0 π ⊆ Ioi 0 := by
  rintro _ ⟨x, hx, rfl⟩
  exact sin_pos_of_pos_of_lt_pi hx.1 hx.2

/-- The image of `(0, π)` under sine is convex, being connected. -/
private theorem convex_sin_image_Ioo : Convex ℝ (sin '' Ioo 0 π) :=
  (isPreconnected_Ioo.image sin continuous_sin.continuousOn).convex

/-- Cosecant is convex on `(0, π)`: it is the decreasing convex reciprocal composed with
positive concave sine. -/
theorem convexOn_inv_sin_Ioo : ConvexOn ℝ (Ioo 0 π) (fun x ↦ (sin x)⁻¹) := by
  have hinv : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ x⁻¹) := by
    simpa only [zpow_neg_one] using (convexOn_zpow (𝕜 := ℝ) (-1))
  exact (hinv.subset sin_image_Ioo_subset_Ioi convex_sin_image_Ioo).comp_concaveOn
    concaveOn_sin_Ioo (inv_antitoneOn_Ioi.mono sin_image_Ioo_subset_Ioi)

/-- The derivative of `log (tan (x / 2))` is cosecant wherever `sin x` is nonzero. -/
theorem hasDerivAt_log_tan_half {x : ℝ} (hx : sin x ≠ 0) :
    HasDerivAt (fun t ↦ log (tan (t / 2))) (sin x)⁻¹ x := by
  have hs : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hs' : sin (x / 2) ≠ 0 := fun h ↦ hx (by simp [hs, h])
  have hc : cos (x / 2) ≠ 0 := fun h ↦ hx (by simp [hs, h])
  have ht : tan (x / 2) ≠ 0 := by rw [tan_eq_sin_div_cos]; exact div_ne_zero hs' hc
  have h : HasDerivAt (fun t ↦ tan (t / 2)) (1 / cos (x / 2) ^ 2 * (1 / 2)) x := by
    simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_comm] using
      (hasDerivAt_tan hc).scomp x ((hasDerivAt_id x).div_const 2)
  convert h.log ht using 1
  rw [hs, tan_eq_sin_div_cos]
  field_simp

/-- The integral of cosecant on an interval not containing a zero of sine. -/
theorem integral_inv_sin {a b : ℝ} (hne : ∀ x ∈ uIcc a b, sin x ≠ 0) :
    (∫ x in a..b, (sin x)⁻¹) = log (tan (b / 2)) - log (tan (a / 2)) :=
  integral_eq_sub_of_hasDerivAt (fun x hx ↦ hasDerivAt_log_tan_half (hne x hx))
    ((continuous_sin.continuousOn.inv₀ hne).intervalIntegrable)

/-- Cosecant is continuous between its consecutive poles at `0` and `π`. -/
theorem continuousOn_inv_sin_Ioo : ContinuousOn (fun x ↦ (sin x)⁻¹) (Ioo 0 π) :=
  continuous_sin.continuousOn.inv₀ fun _ hx ↦ (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'

private theorem intervalIntegrable_inv_sin_of_mem_Ioo {a b : ℝ}
    (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) :
    IntervalIntegrable (fun x ↦ (sin x)⁻¹) volume a b :=
  (continuousOn_inv_sin_Ioo.mono (ordConnected_Ioo.uIcc_subset ha hb)).intervalIntegrable

/-- The bound `x² cos x ≤ sin² x` for `|x| ≤ 3π/2`. It says that `1 / sin x - 1 / x` has nonnegative
derivative between `0` and `π`; see `Real.monotoneOn_inv_sin_sub_inv`. -/
theorem sq_mul_cos_le_sin_sq {x : ℝ} (hx : |x| ≤ 3 * π / 2) : x ^ 2 * cos x ≤ sin x ^ 2 := by
  wlog hx₀ : 0 ≤ x generalizing x
  · simpa using this (x := -x) (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg hx₀] at hx
  rcases le_or_gt (π / 2) x with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
      (cos_nonpos_of_pi_div_two_le_of_le h (by linarith))).trans (sq_nonneg _)
  -- With `s = x / 2`, combine `s cos s ≤ sin s` with `cos 2s = cos² s - sin² s ≤ cos⁴ s`.
  have hcos : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosx : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith, h.le⟩
  have htan : x / 2 * cos (x / 2) ≤ sin (x / 2) := by
    rw [← le_div_iff₀ hcos, ← tan_eq_sin_div_cos]
    exact le_tan (by linarith) (by linarith)
  have hsq : (x / 2) ^ 2 * cos (x / 2) ^ 2 ≤ sin (x / 2) ^ 2 := by
    rw [← mul_pow]
    gcongr
  have hc : cos x = cos (x / 2) ^ 2 - sin (x / 2) ^ 2 := by
    rw [← cos_two_mul', mul_div_cancel₀ x two_ne_zero]
  have hs : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ x two_ne_zero]
  have h₁ := sin_sq_add_cos_sq (x / 2)
  refine le_of_mul_le_mul_right ?_ (pow_pos hcos 2)
  calc x ^ 2 * cos x * cos (x / 2) ^ 2
      = 4 * ((x / 2) ^ 2 * cos (x / 2) ^ 2) * cos x := by ring
    _ ≤ 4 * sin (x / 2) ^ 2 * cos x := by gcongr
    _ ≤ 4 * sin (x / 2) ^ 2 * (cos (x / 2) ^ 2 * cos (x / 2) ^ 2) := by
        gcongr
        rw [hc]
        nlinarith [sq_nonneg (sin (x / 2) ^ 2)]
    _ = sin x ^ 2 * cos (x / 2) ^ 2 := by rw [hs]; ring

/-- The difference `1 / sin x - 1 / x` is nondecreasing on `[0, π)`. At `x = 0`, where both terms
have a pole, it takes its limit `0`, by the convention `0⁻¹ = 0`. -/
theorem monotoneOn_inv_sin_sub_inv : MonotoneOn (fun x ↦ (sin x)⁻¹ - x⁻¹) (Ico 0 π) := by
  have hsin {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hderiv {x : ℝ} (hx : x ∈ Ioo 0 π) :
      HasDerivAt (fun x ↦ (sin x)⁻¹ - x⁻¹) (-cos x / sin x ^ 2 - -(x ^ 2)⁻¹) x :=
    ((hasDerivAt_sin x).fun_inv (hsin hx).ne').sub (hasDerivAt_inv hx.1.ne')
  have hmono : MonotoneOn (fun x ↦ (sin x)⁻¹ - x⁻¹) (Ioo 0 π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 π)
      (fun x hx ↦ (hderiv hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    replace hx := interior_subset hx
    have h := sq_mul_cos_le_sin_sq (x := x) (by rw [abs_of_pos hx.1]; linarith [hx.2, pi_pos])
    rw [sub_neg_eq_add, neg_div, neg_add_eq_sub, sub_nonneg, inv_eq_one_div,
      div_le_div_iff₀ (pow_pos (hsin hx) 2) (pow_pos hx.1 2)]
    linarith
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with rfl | hx₀
  · rcases hxy.eq_or_lt with rfl | hy₀
    · exact le_rfl
    · simpa using inv_anti₀ (hsin ⟨hy₀, hy.2⟩) (sin_le hy.1)
  · exact hmono ⟨hx₀, hx.2⟩ ⟨hx₀.trans_le hxy, hy.2⟩ hxy

/-- Every natural power of cosecant is convex between `0` and `π`. -/
theorem convexOn_inv_sin_pow_Ioo (n : ℕ) : ConvexOn ℝ (Ioo 0 π) (fun x ↦ (sin x ^ n)⁻¹) := by
  convert convexOn_inv_sin_Ioo.pow
    (fun x hx ↦ inv_nonneg.mpr (sin_pos_of_pos_of_lt_pi hx.1 hx.2).le) n using 1
  ext x
  simp only [Pi.pow_apply, inv_pow]

/-- The logarithm of sine is concave between its zeros at `0` and `π`: it is the increasing
concave logarithm composed with positive concave sine. -/
theorem concaveOn_log_sin_Ioo : ConcaveOn ℝ (Ioo 0 π) (fun x ↦ log (sin x)) :=
  (strictConcaveOn_log_Ioi.concaveOn.subset sin_image_Ioo_subset_Ioi convex_sin_image_Ioo).comp
    concaveOn_sin_Ioo (strictMonoOn_log.monotoneOn.mono sin_image_Ioo_subset_Ioi)

/-- The logarithm of the squared cosecant is convex between the poles at `0` and `π`,
because `log ∘ sin` is concave there. -/
theorem convexOn_log_inv_sin_sq_Ioo : ConvexOn ℝ (Ioo 0 π) (fun x ↦ log (sin x ^ 2)⁻¹) := by
  refine (concaveOn_log_sin_Ioo.neg.smul (by norm_num : (0 : ℝ) ≤ 2)).congr fun x _ ↦ ?_
  simp only [Pi.neg_apply, smul_eq_mul, log_inv, log_pow]
  push_cast
  ring

/-- Squares of `sin (π t)` are `1`-periodic, so they may be evaluated at fractional parts. -/
theorem sin_pi_mul_fract_sq (t : ℝ) : sin (π * Int.fract t) ^ 2 = sin (π * t) ^ 2 := by
  have hper : Function.Periodic (fun t ↦ sin (π * t) ^ 2) 1 :=
    fun t ↦ by simp only [mul_add, mul_one, sin_add_pi, neg_sq]
  exact hper.apply_fract t

/-- Integrating squared cosecant away from the poles gives a difference of cotangents. -/
theorem integral_inv_sin_sq {a b : ℝ} (h : ∀ x ∈ uIcc a b, sin x ≠ 0) :
    (∫ x in a..b, (sin x ^ 2)⁻¹) = cot a - cot b := by
  rw [← neg_sub_neg]
  have hc : ContinuousOn (fun x ↦ (sin x ^ 2)⁻¹) (uIcc a b) :=
    (continuous_sin.pow 2).continuousOn.inv₀ fun x hx ↦ pow_ne_zero _ (h x hx)
  refine integral_eq_sub_of_hasDerivAt (f := fun x ↦ -cot x) (fun x hx ↦ ?_)
    hc.intervalIntegrable
  have hcot : HasDerivAt cot (-1 / sin x ^ 2) x := by
    exact mod_cast (Complex.hasDerivAt_cot (by exact_mod_cast h x hx)).real_of_complex
  simpa only [neg_div, neg_neg, one_div] using hcot.fun_neg

/-- Integrating the fourth power of cosecant away from the poles: `-cot x - cot x ^ 3 / 3` is
an antiderivative. -/
theorem integral_inv_sin_pow_four {a b : ℝ} (h : ∀ x ∈ uIcc a b, sin x ≠ 0) :
    (∫ x in a..b, (sin x ^ 4)⁻¹) = (cot a + cot a ^ 3 / 3) - (cot b + cot b ^ 3 / 3) := by
  have hc : ContinuousOn (fun x ↦ (sin x ^ 4)⁻¹) (uIcc a b) :=
    (continuous_sin.pow 4).continuousOn.inv₀ fun x hx ↦ pow_ne_zero _ (h x hx)
  rw [integral_eq_sub_of_hasDerivAt (f := fun x ↦ -(cot x + cot x ^ 3 / 3)) (fun x hx ↦ ?_)
    hc.intervalIntegrable]
  · ring
  have hs := h x hx
  have hcot := hasDerivAt_cot hs
  refine (hcot.add ((hcot.pow 3).div_const 3)).neg.congr_deriv ?_
  -- The derivative is `(1 + cot² x) / sin² x`, and `1 + cot² x = 1 / sin² x`.
  rw [Nat.cast_ofNat, show 3 - 1 = 2 from rfl]
  calc
    _ = (1 + cot x ^ 2) * (sin x ^ 2)⁻¹ := by ring
    _ = _ := by rw [← inv_sin_sq_eq_one_add_cot_sq hs, ← mul_inv, ← pow_add]

private theorem mul_sum_inv_sin_le_integral (q : ℕ) :
    (π / q) * (∑ k ∈ Finset.Ico 1 q, (sin (π * k / q))⁻¹) ≤
      ∫ x in π / (2 * q)..π - π / (2 * q), (sin x)⁻¹ := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simpa using (integral_nonneg (a := 0) (b := π) (f := fun x ↦ (sin x)⁻¹) pi_pos.le
      (fun _ hx ↦ inv_nonneg.mpr (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)))
  let h : ℝ := π / q
  let a (k : ℕ) := h * ((k : ℝ) - 1 / 2)
  have hq₀ : (0 : ℝ) < q := by positivity
  have hh : 0 < h := div_pos pi_pos hq₀
  have hmul : h * q = π := div_mul_cancel₀ _ hq₀.ne'
  have hstep (k : ℕ) : a (k + 1) - a k = h := by simp [a]; ring
  have hmid (k : ℕ) : (a k + a (k + 1)) / 2 = π * k / q := by simp [a, h]; ring
  have hlt (k : ℕ) : a k < a (k + 1) := by linarith only [hstep k, hh]
  have hends (k : ℕ) (hk : k ∈ Finset.Ico 1 q) :
      a k ∈ Ioo 0 π ∧ a (k + 1) ∈ Ioo 0 π := by
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hkq : ((k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Ico.mp hk).2
    have ha : 0 < a k := mul_pos hh (by linarith)
    have hb : a (k + 1) < π := by
      rw [← hmul]
      exact mul_lt_mul_of_pos_left (by linarith) hh
    exact ⟨⟨ha, (hlt k).trans hb⟩, ⟨ha.trans (hlt k), hb⟩⟩
  have ha₁ : a 1 = π / (2 * q) := by simp [a, h]; ring
  have haq : a q = π - π / (2 * q) := calc
    a q = h * q - a 1 := by simp [a]; ring
    _ = _ := by rw [hmul, ha₁]
  rw [← haq, ← ha₁, Finset.mul_sum,
    ← sum_integral_adjacent_intervals_Ico (a := a) (by omega : 1 ≤ q)]
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨ha, hb⟩ := hends k hk
    have hsub : Icc (a k) (a (k + 1)) ⊆ Ioo 0 π := ordConnected_Ioo.out ha hb
    have hconv := convexOn_inv_sin_Ioo.subset hsub (convex_Icc _ _)
    simpa only [hstep k, hmid k] using hconv.sub_mul_le_intervalIntegral_midpoint (hlt k).le
  · intro k hk
    obtain ⟨ha, hb⟩ := hends k (Finset.mem_Ico.mpr hk)
    exact intervalIntegrable_inv_sin_of_mem_Ioo ha hb

/-- The sum of cosecants at the nonzero frequencies of level `q` is strictly less than
`(2q / π) log (4q / π)`. This includes the empty sum at `q = 1`. -/
theorem sum_inv_sin_pi_mul_div_lt {q : ℕ} (hq : 0 < q) :
    ∑ k ∈ Finset.Ico 1 q, (sin (π * k / q))⁻¹ <
      (2 * q / π) * log (4 * q / π) := by
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let t : ℝ := π / (4 * q)
  have ht : 0 < t := by positivity
  have ht' : t < π / 2 := by
    rw [div_lt_div_iff_of_pos_left pi_pos (by positivity) (by norm_num)]
    linarith
  have hleft : π / (2 * q) = 2 * t := by dsimp only [t]; ring
  have hright : (π - π / (2 * q)) / 2 = π / 2 - t := by rw [hleft]; ring
  have hmid : π / (2 * q) < π := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * q)]
    nlinarith only [pi_pos, mul_nonneg pi_pos.le (sub_nonneg.mpr hq₁)]
  have hsub : uIcc (π / (2 * q)) (π - π / (2 * q)) ⊆ Ioo 0 π :=
    (ordConnected_Ioo (a := 0) (b := π)).uIcc_subset
      ⟨by positivity, hmid⟩ ⟨sub_pos.mpr hmid, sub_lt_self _ (by positivity)⟩
  have hI := integral_inv_sin fun x hx ↦ (sin_pos_of_pos_of_lt_pi (hsub hx).1 (hsub hx).2).ne'
  have hval : (∫ x in π / (2 * q)..π - π / (2 * q), (sin x)⁻¹) = 2 * log (tan t)⁻¹ := by
    have ht₂ : (π / (2 * q)) / 2 = t := by rw [hleft]; ring
    simp only [hI, hright, tan_pi_div_two_sub, ht₂, log_inv]
    ring
  have hlog := log_lt_log (inv_pos.mpr (ht.trans (lt_tan ht ht')))
    (inv_strictAnti₀ ht (lt_tan ht ht'))
  have hinv : t⁻¹ = 4 * q / π := by simp [t]
  rw [hinv] at hlog
  have h := mul_sum_inv_sin_le_integral q
  rw [hval] at h
  have hscale_pos : 0 < (q : ℝ) / π := div_pos hq₀ pi_pos
  calc
    _ = (q / π) * ((π / q) * ∑ k ∈ Finset.Ico 1 q, (sin (π * k / q))⁻¹) := by
      field_simp
    _ ≤ (q / π) * (2 * log (tan t)⁻¹) := mul_le_mul_of_nonneg_left h hscale_pos.le
    _ < (q / π) * (2 * log (4 * q / π)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlog (by norm_num)) hscale_pos
    _ = _ := by ring

end Real
