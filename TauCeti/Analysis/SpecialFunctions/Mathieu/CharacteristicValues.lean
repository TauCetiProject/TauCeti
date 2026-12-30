/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Mathieu.BasicSolutions
public import TauCeti.Order.NthLeast
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Order.Filter.AtTopBot.ModEq
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.ODE.Hill.Band
import TauCeti.Analysis.ODE.Hill.Discriminant
import TauCeti.Analysis.ODE.Hill.Roots
import TauCeti.Analysis.SpecialFunctions.Mathieu.Ince
import TauCeti.Analysis.SpecialFunctions.Mathieu.Stability
import TauCeti.Analysis.SpecialFunctions.Mathieu.Translations
import TauCeti.Order.Filter.AtTopBot.Parity
import TauCeti.Topology.Order.IntermediateValue.Frequently

/-!
# Characteristic values of Mathieu's equation

Let `q` be real, and let `w_I(z; a, q)`, `w_II(z; a, q)` be the basic solutions of Mathieu's
equation `w'' + (a - 2q cos 2z) w = 0`. The four boundary value problems on `[0, π/2]` with
conditions `w = 0` or `w' = 0` at the two ends have as eigenvalues the real roots `a` of
`w_I'(π/2; a, q)`, `w_I(π/2; a, q)`, `w_II'(π/2; a, q)` and `w_II(π/2; a, q)`. Listed in increasing
order these are the *characteristic values* `a_{2m}(q)`, `a_{2m+1}(q)`, `b_{2m+1}(q)` and
`b_{2m+2}(q)`.
This file shows that each of the four sets is an increasing sequence tending to infinity, and that
the characteristic values are the parameters `a` for which there is a solution of period `π` or
`2π`.

## Main definitions

* `TauCeti.mathieuA n q`: the characteristic value `a_n(q)`, for `n ≥ 0`.
* `TauCeti.mathieuB n q`: the characteristic value `b_n(q)`, for `n ≥ 1`, with `b_0 = 0`.

## Main results

* `TauCeti.mathieuA_two_mul`, `TauCeti.mathieuA_two_mul_add_one`, `TauCeti.mathieuB_zero`,
  `TauCeti.mathieuB_two_mul_add_one`, `TauCeti.mathieuB_two_mul_add_two`: the definitions, by the
  parity of the index.
* `TauCeti.range_mathieuA_two_mul`, `TauCeti.range_mathieuA_two_mul_add_one`,
  `TauCeti.range_mathieuB_two_mul_add_one`, `TauCeti.range_mathieuB_two_mul_add_two`: the
  characteristic values are all the roots of the four boundary functions; in particular
  `TauCeti.deriv_mathieuWI_mathieuA_two_mul`, `TauCeti.mathieuWI_mathieuA_two_mul_add_one`,
  `TauCeti.deriv_mathieuWII_mathieuB_two_mul_add_one`,
  `TauCeti.mathieuWII_mathieuB_two_mul_add_two`.
* `TauCeti.strictMono_mathieuA_two_mul`, `TauCeti.strictMono_mathieuA_two_mul_add_one`,
  `TauCeti.strictMono_mathieuB_two_mul_add_one`, `TauCeti.strictMono_mathieuB_two_mul_add_two`:
  each of the four sequences is strictly increasing.
* `TauCeti.tendsto_mathieuA_atTop`, `TauCeti.tendsto_mathieuB_atTop`: `a_n(q), b_n(q) → ∞`.
* `TauCeti.mathieuA_even_neg`, `TauCeti.mathieuA_odd_neg`, `TauCeti.mathieuB_odd_neg`,
  `TauCeti.mathieuB_even_neg`: the symmetries under `q ↦ -q` (DLMF 28.2.26 to 28.2.28).
* `TauCeti.mathieuA_zero_right`, `TauCeti.mathieuB_zero_right`: `a_n(0) = b_n(0) = n²`.
* `TauCeti.exists_isMathieuSolution_periodic_pi_iff`,
  `TauCeti.exists_isMathieuSolution_antiperiodic_pi_iff`,
  `TauCeti.exists_isMathieuSolution_periodic_two_mul_pi_iff`: for real `q` and complex `a`, there is
  a nonzero solution of period `π`, antiperiod `π` or period `2π` if and only if `a` is a
  characteristic value of even index, of odd index, or of any index.
* `TauCeti.mathieuA_ne_mathieuB`: `a_n(q) ≠ b_n(q)` for `q ≠ 0` and `n ≥ 1`.

## Implementation notes

The four boundary functions are entire in `a` and real for real `a`. For large `a > 0` they are
close to `cos (√a π/2)` or `sin (√a π/2)`, up to a factor (`TauCeti.norm_hillWI_sub_cos_le` and its
companions), so they change sign infinitely often. By the half-period identities
`w_I(π) - 1 = 2 w_I'(π/2) w_II(π/2)` and `w_I(π) + 1 = 2 w_I(π/2) w_II'(π/2)`, their roots satisfy
`w_I(π; a, q)² = 1`, and so they are discrete and bounded below. No oscillation theorem is used.

## References

* [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov/28.2), §28.2(v), (vi).
* T. Kato, *Perturbation Theory for Linear Operators*, Example VII-3.4, pp. 389–390.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, §19.2, p. 407.
* Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
  `DLMF/Mathieu/Basic/Spectral.lean`, `DLMF/Mathieu/Basic/SpectralExistence.lean` and
  `DLMF/Mathieu/Properties/Spectra.lean`.
-/

public section

open Filter Set
open scoped Real

namespace TauCeti

variable {q : ℝ}

/-! ### The characteristic values -/

/-- The characteristic value `a_n(q)` of Mathieu's equation for real `q` (DLMF 28.2.21 and
Table 28.2.1): the `⌊n/2⌋`-th smallest real root `a`, counted from `0`, of `w_I'(π/2; a, q) = 0` for
even `n` and of `w_I(π/2; a, q) = 0` for odd `n`. -/
noncomputable def mathieuA (n : ℕ) (q : ℝ) : ℝ :=
  if Even n then nthLeast {a : ℝ | deriv (mathieuWI a q) (π / 2) = 0} (n / 2)
  else nthLeast {a : ℝ | mathieuWI a q (π / 2) = 0} (n / 2)

/-- The characteristic value `b_n(q)` of Mathieu's equation for real `q` and `n ≥ 1` (DLMF 28.2.22
and Table 28.2.1): the `⌊(n-1)/2⌋`-th smallest real root `a`, counted from `0`, of
`w_II'(π/2; a, q) = 0` for odd `n` and of `w_II(π/2; a, q) = 0` for even `n`. By convention
`b_0 = 0`. -/
noncomputable def mathieuB (n : ℕ) (q : ℝ) : ℝ :=
  if n = 0 then 0
  else if Odd n then nthLeast {a : ℝ | deriv (mathieuWII a q) (π / 2) = 0} ((n - 1) / 2)
  else nthLeast {a : ℝ | mathieuWII a q (π / 2) = 0} ((n - 1) / 2)

/-- `a_{2m}(q)` is the `m`-th smallest real root `a`, counted from `0`, of `w_I'(π/2; a, q) = 0`. -/
theorem mathieuA_two_mul (m : ℕ) (q : ℝ) :
    mathieuA (2 * m) q = nthLeast {a : ℝ | deriv (mathieuWI a q) (π / 2) = 0} m := by
  rw [mathieuA, ite_eq_left (even_two_mul m), Nat.mul_div_cancel_left m two_pos]

/-- `a_{2m+1}(q)` is the `m`-th smallest real root `a`, counted from `0`, of
`w_I(π/2; a, q) = 0`. -/
theorem mathieuA_two_mul_add_one (m : ℕ) (q : ℝ) :
    mathieuA (2 * m + 1) q = nthLeast {a : ℝ | mathieuWI a q (π / 2) = 0} m := by
  rw [mathieuA, ite_eq_right (Nat.not_even_two_mul_add_one m), show (2 * m + 1) / 2 = m by omega]

/-- `b_0 = 0`, by convention. -/
@[simp]
theorem mathieuB_zero (q : ℝ) : mathieuB 0 q = 0 := by
  rw [mathieuB, ite_eq_left rfl]

/-- `b_{2m+1}(q)` is the `m`-th smallest real root `a`, counted from `0`, of
`w_II'(π/2; a, q) = 0`. -/
theorem mathieuB_two_mul_add_one (m : ℕ) (q : ℝ) :
    mathieuB (2 * m + 1) q = nthLeast {a : ℝ | deriv (mathieuWII a q) (π / 2) = 0} m := by
  rw [mathieuB, ite_eq_right (by omega), ite_eq_left (odd_two_mul_add_one m),
    show (2 * m + 1 - 1) / 2 = m by omega]

/-- `b_{2m+2}(q)` is the `m`-th smallest real root `a`, counted from `0`, of
`w_II(π/2; a, q) = 0`. -/
theorem mathieuB_two_mul_add_two (m : ℕ) (q : ℝ) :
    mathieuB (2 * m + 2) q = nthLeast {a : ℝ | mathieuWII a q (π / 2) = 0} m := by
  rw [mathieuB, ite_eq_right (by omega),
    ite_eq_right (by rw [Nat.not_odd_iff_even]; exact ⟨m + 1, by ring⟩),
    show (2 * m + 2 - 1) / 2 = m by omega]

/-! ### The four spectra are infinite and have finitely many elements below each point -/

private theorem ofReal_pi_div_two : ((π / 2 : ℝ) : ℂ) = π / 2 := by push_cast; rfl

private theorem continuous_neg_two_mul_cos (q : ℝ) :
    Continuous fun x : ℝ ↦ -2 * q * Real.cos (2 * x) := by fun_prop

private theorem hillWI_pi_div_two (a : ℂ) (q : ℝ) :
    hillWI (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a (π / 2) = mathieuWI a q (π / 2) := by
  simp only [hillWI_mathieu, ofReal_pi_div_two]

private theorem hillWII_pi_div_two (a : ℂ) (q : ℝ) :
    hillWII (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a (π / 2) = mathieuWII a q (π / 2) := by
  simp only [hillWII_mathieu, ofReal_pi_div_two]

private theorem deriv_hillWI_pi_div_two (a : ℂ) (q : ℝ) :
    deriv (hillWI (fun x : ℝ ↦ -2 * q * Real.cos (2 * x)) a) (π / 2) =
      deriv (mathieuWI a q) (π / 2) := by
  rw [hillWI_mathieu, ((isMathieuSolution_mathieuWI a q).differentiable _).deriv_comp_ofReal,
    ofReal_pi_div_two]

private theorem continuous_param {F : ℂ × ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F univ) (z q : ℂ) :
    Continuous fun a : ℝ ↦ F (z, a, q) :=
  (continuousOn_univ.1 hF.continuousOn).comp
    (continuous_const.prodMk (Complex.continuous_ofReal.prodMk continuous_const))

/-- Let `g` be a continuous function with real values. If, up to positive factors, `g` is close to
`(-1) ^ j` at the squares of numbers `k j → ∞`, then it has infinitely many real zeros. -/
private theorem infinite_setOf_eq_zero_of_norm_sub_neg_one_pow_le {g : ℝ → ℂ} (hg : Continuous g)
    (hre : ∀ a, (g a).im = 0) {k c : ℕ → ℝ} (hk : Tendsto k atTop atTop) (hc : ∀ j, 0 ≤ c j)
    {C : ℝ} (h : ∀ᶠ j in atTop, ‖(c j : ℂ) * g (k j ^ 2) - (-1) ^ j‖ ≤ C / k j) :
    {a : ℝ | g a = 0}.Infinite := by
  have hlt : ∀ᶠ j in atTop, |c j * (g (k j ^ 2)).re - (-1) ^ j| < 1 := by
    filter_upwards [h, (tendsto_const_nhds.div_atTop hk).eventually_lt_const one_pos] with j hj hj1
    refine lt_of_le_of_lt ?_ (hj.trans_lt hj1)
    have hsub : c j * (g (k j ^ 2)).re - (-1) ^ j = ((c j : ℂ) * g (k j ^ 2) - (-1) ^ j).re := by
      rw [Complex.sub_re, Complex.re_ofReal_mul]
      norm_cast
    exact hsub ▸ Complex.abs_re_le_norm _
  have hsq : Tendsto (fun j ↦ k j ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hk
  have hpos : ∃ᶠ a in atTop, 0 ≤ (g a).re := by
    refine hsq.frequently ((Nat.frequently_even.and_eventually hlt).mono fun j ⟨hj, hj1⟩ ↦ ?_)
    rw [hj.neg_one_pow, abs_lt] at hj1
    exact (pos_of_mul_pos_right (by linarith [hj1.1]) (hc j)).le
  have hneg : ∃ᶠ a in atTop, (g a).re ≤ 0 := by
    refine hsq.frequently ((Nat.frequently_odd.and_eventually hlt).mono fun j ⟨hj, hj1⟩ ↦ ?_)
    rw [hj.neg_one_pow, abs_lt] at hj1
    exact (neg_of_mul_neg_right (by linarith [hj1.2]) (hc j)).le
  have hzero := (Complex.continuous_re.comp hg).frequently_atTop_eq hneg hpos
  intro hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  obtain ⟨a, hba, ha⟩ := (frequently_atTop'.1 hzero) b
  exact (hb (Complex.ext ha (hre a))).not_gt hba

private theorem sqrt_ofReal_sq {k : ℝ} (hk : 0 < k) : Complex.sqrt ((k ^ 2 : ℝ) : ℂ) = k := by
  rw [Complex.ofReal_pow, Complex.sqrt_sq_of_re_pos (by rwa [Complex.ofReal_re])]

private theorem tendsto_two_mul_add (b : ℝ) :
    Tendsto (fun j : ℕ ↦ 2 * (j : ℝ) + b) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)

private theorem one_le_norm_sq {k : ℝ} (hk : 1 ≤ k) : 1 ≤ ‖((k ^ 2 : ℝ) : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k)]
  exact one_le_pow₀ hk

private theorem sin_two_mul_add_one_mul_pi_div_two (j : ℕ) :
    Complex.sin (((2 * j + 1 : ℝ) : ℂ) * (π / 2 : ℝ)) = (-1) ^ j := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin,
    show (2 * j + 1 : ℝ) * (π / 2) = j * π + π / 2 by ring, Real.sin_add_pi_div_two,
    Real.cos_nat_mul_pi]
  push_cast
  rfl

variable (q)

private theorem infinite_setOf_mathieuWI : {a : ℝ | mathieuWI a q (π / 2) = 0}.Infinite := by
  obtain ⟨C, -, hC⟩ := norm_hillWI_sub_cos_le (continuous_neg_two_mul_cos q) (π / 2)
  refine infinite_setOf_eq_zero_of_norm_sub_neg_one_pow_le (c := fun _ ↦ 1) (C := C)
    (continuous_param analyticOnNhd_mathieuWI _ _) (fun a ↦ ?_) (tendsto_two_mul_add 0)
    (fun _ ↦ zero_le_one) ?_
  · rw [← hillWI_pi_div_two]
    exact hillWI_ofReal_im (continuous_neg_two_mul_cos q) a _
  · filter_upwards [(tendsto_two_mul_add 0).eventually_ge_atTop 1] with j hj
    have h := hC _ (one_le_norm_sq hj) (π / 2) (by positivity) le_rfl
    have hcos : Complex.cos (((2 * j + 0 : ℝ) : ℂ) * (π / 2 : ℝ)) = (-1) ^ j := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos,
        show (2 * j + 0 : ℝ) * (π / 2) = j * π by ring, Real.cos_nat_mul_pi]
      push_cast
      rfl
    rw [sqrt_ofReal_sq (one_pos.trans_le hj), hcos, hillWI_pi_div_two, Complex.ofReal_im, abs_zero,
      mul_zero, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
    rwa [Complex.ofReal_one, one_mul]

private theorem infinite_setOf_mathieuWII : {a : ℝ | mathieuWII a q (π / 2) = 0}.Infinite := by
  obtain ⟨C, -, hC⟩ := norm_hillWII_sub_sin_div_le (continuous_neg_two_mul_cos q) (π / 2)
  refine infinite_setOf_eq_zero_of_norm_sub_neg_one_pow_le (c := fun j ↦ 2 * j + 1) (C := C)
    (continuous_param analyticOnNhd_mathieuWII _ _) (fun a ↦ ?_) (tendsto_two_mul_add 1)
    (fun _ ↦ by positivity) (Eventually.of_forall fun j ↦ ?_)
  · rw [← hillWII_pi_div_two]
    exact hillWII_ofReal_im (continuous_neg_two_mul_cos q) a _
  · have hj : (1 : ℝ) ≤ 2 * j + 1 := by linarith [j.cast_nonneg (α := ℝ)]
    have hj0 : ((2 * j + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have h := hC _ (one_le_norm_sq hj) (π / 2) (by positivity) le_rfl
    rw [sqrt_ofReal_sq (one_pos.trans_le hj), sin_two_mul_add_one_mul_pi_div_two,
      hillWII_pi_div_two, Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h
    rw [← mul_div_cancel₀ ((-1) ^ j) hj0, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    refine (mul_le_mul_of_nonneg_left h (by linarith)).trans_eq ?_
    field_simp

private theorem infinite_setOf_deriv_mathieuWI :
    {a : ℝ | deriv (mathieuWI a q) (π / 2) = 0}.Infinite := by
  obtain ⟨C, -, hC⟩ := norm_deriv_hillWI_add_mul_sin_le (continuous_neg_two_mul_cos q) (π / 2)
  have hneg : {a : ℝ | deriv (mathieuWI a q) (π / 2) = 0} =
      {a : ℝ | -deriv (mathieuWI a q) (π / 2) = 0} := by simp only [neg_eq_zero]
  rw [hneg]
  refine infinite_setOf_eq_zero_of_norm_sub_neg_one_pow_le (c := fun j ↦ (2 * j + 1)⁻¹) (C := C)
    (continuous_param analyticOnNhd_deriv_mathieuWI _ _).neg (fun a ↦ ?_) (tendsto_two_mul_add 1)
    (fun _ ↦ by positivity) (Eventually.of_forall fun j ↦ ?_)
  · rw [← deriv_hillWI_pi_div_two, Complex.neg_im,
      deriv_hillWI_ofReal_im (continuous_neg_two_mul_cos q) a _, neg_zero]
  · have hj : (1 : ℝ) ≤ 2 * j + 1 := by linarith [j.cast_nonneg (α := ℝ)]
    have hj0 : ((2 * j + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have h := hC _ (one_le_norm_sq hj) (π / 2) (by positivity) le_rfl
    rw [sqrt_ofReal_sq (one_pos.trans_le hj), sin_two_mul_add_one_mul_pi_div_two,
      deriv_hillWI_pi_div_two, Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at h
    rw [← inv_mul_cancel_left₀ hj0 ((-1) ^ j), Complex.ofReal_inv, ← mul_sub, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by linarith), ← neg_add', norm_neg]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (div_eq_inv_mul _ _).symm

private theorem infinite_setOf_deriv_mathieuWII :
    {a : ℝ | deriv (mathieuWII a q) (π / 2) = 0}.Infinite := by
  have h := infinite_setOf_mathieuWI (-q)
  simpa only [Complex.ofReal_neg, mathieuWI_pi_div_two_neg] using h

variable {q}

/-- For real `q` the real `a` with `w_I(π; a, q) = ±1` are bounded below and discrete, since
`w_I(π; ·, q)` is entire and tends to `∞` at `-∞`. All four spectra lie in this set. -/
private theorem finite_inter_Iio_of_forall_sq_eq_one {S : Set ℝ}
    (hS : ∀ a ∈ S, mathieuWI a q π ^ 2 = 1) (x : ℝ) : (S ∩ Iio x).Finite := by
  have hlow : ∀ᶠ a : ℝ in atBot, mathieuWI a q π ^ 2 ≠ 1 := by
    filter_upwards [(tendsto_hillDiscriminant_re_atBot_atTop
      (continuous_neg_two_mul_cos q)).eventually_gt_atTop 2] with a ha h
    rw [hillDiscriminant_mathieu] at ha
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (one_pow 2).symm) with h1 | h1 <;>
      norm_num [h1] at ha
  obtain ⟨c, hc⟩ := eventually_atBot.1 hlow
  have han : AnalyticOnNhd ℂ (fun a : ℂ ↦ mathieuWI a q π ^ 2 - 1) univ := fun a _ ↦
    (((analyticOnNhd_mathieuWI (π, a, q) (mem_univ _)).comp_of_eq
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl).pow 2).sub
        analyticAt_const
  have hfin := han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
    (mem_univ (c : ℂ)) (sub_ne_zero.2 (hc c le_rfl))
    ((isCompact_Icc (a := c) (b := x)).image Complex.continuous_ofReal) (subset_univ _)
  refine (hfin.preimage Complex.ofReal_injective.injOn).subset fun a ⟨haS, hax⟩ ↦ ⟨?_, ?_⟩
  · refine mem_image_of_mem _ ⟨le_of_not_gt fun hac ↦ hc a hac.le (hS a haS), le_of_lt hax⟩
  · exact sub_eq_zero.2 (hS a haS)

private theorem finite_setOf_deriv_mathieuWI (x : ℝ) :
    ({a : ℝ | deriv (mathieuWI a q) (π / 2) = 0} ∩ Iio x).Finite :=
  finite_inter_Iio_of_forall_sq_eq_one
    (fun a ha ↦ by rw [mathieuWI_pi_eq_one_iff.2 (.inl ha), one_pow]) x

private theorem finite_setOf_mathieuWII (x : ℝ) :
    ({a : ℝ | mathieuWII a q (π / 2) = 0} ∩ Iio x).Finite :=
  finite_inter_Iio_of_forall_sq_eq_one
    (fun a ha ↦ by rw [mathieuWI_pi_eq_one_iff.2 (.inr ha), one_pow]) x

private theorem finite_setOf_mathieuWI (x : ℝ) :
    ({a : ℝ | mathieuWI a q (π / 2) = 0} ∩ Iio x).Finite :=
  finite_inter_Iio_of_forall_sq_eq_one
    (fun a ha ↦ by rw [mathieuWI_pi_eq_neg_one_iff.2 (.inl ha), neg_one_sq]) x

private theorem finite_setOf_deriv_mathieuWII (x : ℝ) :
    ({a : ℝ | deriv (mathieuWII a q) (π / 2) = 0} ∩ Iio x).Finite :=
  finite_inter_Iio_of_forall_sq_eq_one
    (fun a ha ↦ by rw [mathieuWI_pi_eq_neg_one_iff.2 (.inr ha), neg_one_sq]) x

/-! ### The characteristic values enumerate the four spectra -/

section Enumeration

variable (q)

/-- For real `q` the `a_{2m}(q)` are all the real `a` with `w_I'(π/2; a, q) = 0`, that is, for which
there is a nonzero solution with `w'(0) = w'(π/2) = 0` (DLMF Table 28.2.1). -/
theorem range_mathieuA_two_mul : range (fun m ↦ mathieuA (2 * m) q) =
    {a : ℝ | deriv (mathieuWI a q) (π / 2) = 0} := by
  simp only [mathieuA_two_mul]
  exact range_nthLeast (infinite_setOf_deriv_mathieuWI q) finite_setOf_deriv_mathieuWI

/-- For real `q` the `a_{2m+1}(q)` are all the real `a` with `w_I(π/2; a, q) = 0`, that is, for
which there is a nonzero solution with `w'(0) = w(π/2) = 0` (DLMF Table 28.2.1). -/
theorem range_mathieuA_two_mul_add_one : range (fun m ↦ mathieuA (2 * m + 1) q) =
    {a : ℝ | mathieuWI a q (π / 2) = 0} := by
  simp only [mathieuA_two_mul_add_one]
  exact range_nthLeast (infinite_setOf_mathieuWI q) finite_setOf_mathieuWI

/-- For real `q` the `b_{2m+1}(q)` are all the real `a` with `w_II'(π/2; a, q) = 0`, that is, for
which there is a nonzero solution with `w(0) = w'(π/2) = 0` (DLMF Table 28.2.1). -/
theorem range_mathieuB_two_mul_add_one : range (fun m ↦ mathieuB (2 * m + 1) q) =
    {a : ℝ | deriv (mathieuWII a q) (π / 2) = 0} := by
  simp only [mathieuB_two_mul_add_one]
  exact range_nthLeast (infinite_setOf_deriv_mathieuWII q) finite_setOf_deriv_mathieuWII

/-- For real `q` the `b_{2m+2}(q)` are all the real `a` with `w_II(π/2; a, q) = 0`, that is, for
which there is a nonzero solution with `w(0) = w(π/2) = 0` (DLMF Table 28.2.1). -/
theorem range_mathieuB_two_mul_add_two : range (fun m ↦ mathieuB (2 * m + 2) q) =
    {a : ℝ | mathieuWII a q (π / 2) = 0} := by
  simp only [mathieuB_two_mul_add_two]
  exact range_nthLeast (infinite_setOf_mathieuWII q) finite_setOf_mathieuWII

/-- `a₀(q) < a₂(q) < a₄(q) < ⋯` for real `q`. -/
theorem strictMono_mathieuA_two_mul : StrictMono fun m ↦ mathieuA (2 * m) q := by
  simp only [mathieuA_two_mul]
  exact strictMono_nthLeast (infinite_setOf_deriv_mathieuWI q) finite_setOf_deriv_mathieuWI

/-- `a₁(q) < a₃(q) < a₅(q) < ⋯` for real `q`. -/
theorem strictMono_mathieuA_two_mul_add_one : StrictMono fun m ↦ mathieuA (2 * m + 1) q := by
  simp only [mathieuA_two_mul_add_one]
  exact strictMono_nthLeast (infinite_setOf_mathieuWI q) finite_setOf_mathieuWI

/-- `b₁(q) < b₃(q) < b₅(q) < ⋯` for real `q`. -/
theorem strictMono_mathieuB_two_mul_add_one : StrictMono fun m ↦ mathieuB (2 * m + 1) q := by
  simp only [mathieuB_two_mul_add_one]
  exact strictMono_nthLeast (infinite_setOf_deriv_mathieuWII q) finite_setOf_deriv_mathieuWII

/-- `b₂(q) < b₄(q) < b₆(q) < ⋯` for real `q`. -/
theorem strictMono_mathieuB_two_mul_add_two : StrictMono fun m ↦ mathieuB (2 * m + 2) q := by
  simp only [mathieuB_two_mul_add_two]
  exact strictMono_nthLeast (infinite_setOf_mathieuWII q) finite_setOf_mathieuWII

/-- `w_I'(π/2; a, q) = 0` for `a = a_{2m}(q)`. -/
theorem deriv_mathieuWI_mathieuA_two_mul (m : ℕ) :
    deriv (mathieuWI (mathieuA (2 * m) q) q) (π / 2) = 0 :=
  (range_mathieuA_two_mul q).subset ⟨m, rfl⟩

/-- `w_I(π/2; a, q) = 0` for `a = a_{2m+1}(q)`. -/
theorem mathieuWI_mathieuA_two_mul_add_one (m : ℕ) :
    mathieuWI (mathieuA (2 * m + 1) q) q (π / 2) = 0 :=
  (range_mathieuA_two_mul_add_one q).subset ⟨m, rfl⟩

/-- `w_II'(π/2; a, q) = 0` for `a = b_{2m+1}(q)`. -/
theorem deriv_mathieuWII_mathieuB_two_mul_add_one (m : ℕ) :
    deriv (mathieuWII (mathieuB (2 * m + 1) q) q) (π / 2) = 0 :=
  (range_mathieuB_two_mul_add_one q).subset ⟨m, rfl⟩

/-- `w_II(π/2; a, q) = 0` for `a = b_{2m+2}(q)`. -/
theorem mathieuWII_mathieuB_two_mul_add_two (m : ℕ) :
    mathieuWII (mathieuB (2 * m + 2) q) q (π / 2) = 0 :=
  (range_mathieuB_two_mul_add_two q).subset ⟨m, rfl⟩

/-- For fixed real `q` the characteristic values `a_n(q)` tend to infinity with `n`. -/
theorem tendsto_mathieuA_atTop : Tendsto (fun n ↦ mathieuA n q) atTop atTop := by
  refine tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one ?_ ?_
  · simp only [mathieuA_two_mul]
    exact tendsto_nthLeast_atTop (infinite_setOf_deriv_mathieuWI q) finite_setOf_deriv_mathieuWI
  · simp only [mathieuA_two_mul_add_one]
    exact tendsto_nthLeast_atTop (infinite_setOf_mathieuWI q) finite_setOf_mathieuWI

/-- For fixed real `q` the characteristic values `b_n(q)` tend to infinity with `n`. -/
theorem tendsto_mathieuB_atTop : Tendsto (fun n ↦ mathieuB n q) atTop atTop := by
  refine tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one
    ((tendsto_add_atTop_iff_nat 1).1 ?_) ?_
  · simp only [mul_add_one, mathieuB_two_mul_add_two]
    exact tendsto_nthLeast_atTop (infinite_setOf_mathieuWII q) finite_setOf_mathieuWII
  · simp only [mathieuB_two_mul_add_one]
    exact tendsto_nthLeast_atTop (infinite_setOf_deriv_mathieuWII q) finite_setOf_deriv_mathieuWII

end Enumeration

/-! ### Symmetries -/

/-- `a_{2m}(-q) = a_{2m}(q)` (DLMF 28.2.26). -/
theorem mathieuA_even_neg (m : ℕ) (q : ℝ) : mathieuA (2 * m) (-q) = mathieuA (2 * m) q := by
  simp only [mathieuA_two_mul, Complex.ofReal_neg, deriv_mathieuWI_pi_div_two_neg]

/-- `a_{2m+1}(-q) = b_{2m+1}(q)` (DLMF 28.2.27). -/
theorem mathieuA_odd_neg (m : ℕ) (q : ℝ) :
    mathieuA (2 * m + 1) (-q) = mathieuB (2 * m + 1) q := by
  simp only [mathieuA_two_mul_add_one, mathieuB_two_mul_add_one, Complex.ofReal_neg,
    mathieuWI_pi_div_two_neg]

/-- `b_{2m+1}(-q) = a_{2m+1}(q)`, a form of DLMF 28.2.27. -/
theorem mathieuB_odd_neg (m : ℕ) (q : ℝ) :
    mathieuB (2 * m + 1) (-q) = mathieuA (2 * m + 1) q := by
  rw [← mathieuA_odd_neg, neg_neg]

/-- `b_{2m}(-q) = b_{2m}(q)` (DLMF 28.2.28, for `m ≥ 1`). -/
theorem mathieuB_even_neg (m : ℕ) (q : ℝ) : mathieuB (2 * m) (-q) = mathieuB (2 * m) q := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [mul_add_one, mathieuB_two_mul_add_two, Complex.ofReal_neg,
      mathieuWII_pi_div_two_neg]

/-! ### The case `q = 0` -/

/-- A set of real numbers `a = s²`, with `s` complex, is the set of the squares of the `f m`. -/
private theorem setOf_eq_range_sq {S : Set ℝ} {f : ℕ → ℕ}
    (h : ∀ s : ℂ, (∃ a ∈ S, (a : ℂ) = s ^ 2) → ∃ m, s ^ 2 = (f m : ℂ) ^ 2)
    (hf : ∀ m, (f m : ℝ) ^ 2 ∈ S) : S = range fun m ↦ (f m : ℝ) ^ 2 := by
  refine Subset.antisymm (fun a ha ↦ ?_) (range_subset_iff.2 hf)
  have hs : (a : ℂ) = Complex.sqrt a ^ 2 := (Complex.sq_sqrt _).symm
  obtain ⟨m, hm⟩ := h _ ⟨a, ha, hs⟩
  exact ⟨m, by exact_mod_cast (hs.trans hm).symm⟩

private theorem exists_sq_eq_of_sin_eq_zero {s : ℂ} (h : Complex.sin (s * (π / 2)) = 0) :
    ∃ m : ℕ, s ^ 2 = ((2 * m : ℕ) : ℂ) ^ 2 := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  have hs : s = 2 * k := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_right_cancel₀ hpi (by linear_combination 2 * hk)
  refine ⟨k.natAbs, ?_⟩
  rw [hs, Nat.cast_mul, mul_pow, mul_pow, Nat.cast_natAbs, ← Int.cast_pow |k|, sq_abs, Int.cast_pow,
    Nat.cast_ofNat]

private theorem exists_sq_eq_of_cos_eq_zero {s : ℂ} (h : Complex.cos (s * (π / 2)) = 0) :
    ∃ m : ℕ, s ^ 2 = ((2 * m + 1 : ℕ) : ℂ) ^ 2 := by
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
  have hs : s = (2 * k + 1 : ℤ) := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    exact mul_right_cancel₀ hpi (by linear_combination 2 * hk)
  obtain ⟨m, hm⟩ : ∃ m, (2 * k + 1).natAbs = 2 * m + 1 := ⟨(2 * k + 1).natAbs / 2, by omega⟩
  exact ⟨m, by rw [hs, ← hm, Nat.cast_natAbs, ← Int.cast_pow |_|, sq_abs, Int.cast_pow]⟩

private theorem setOf_deriv_mathieuWI_zero : {a : ℝ | deriv (mathieuWI a 0) (π / 2) = 0} =
    range fun m : ℕ ↦ ((2 * m : ℕ) : ℝ) ^ 2 := by
  have hderiv (s : ℂ) : deriv (mathieuWI (s ^ 2) 0) (π / 2) =
      -Complex.sin (s * (π / 2)) * s := by
    rw [funext (mathieuWI_sq_zero s)]
    exact (((hasDerivAt_id _).const_mul s).ccos.congr_deriv (by simp)).deriv
  refine setOf_eq_range_sq (fun s ⟨a, ha, has⟩ ↦ ?_) fun m ↦ ?_
  · rw [mem_ofPred_eq, has, hderiv, mul_eq_zero, neg_eq_zero] at ha
    rcases ha with ha | rfl
    exacts [exists_sq_eq_of_sin_eq_zero ha, ⟨0, by simp⟩]
  · rw [mem_ofPred_eq, Complex.ofReal_pow, hderiv]
    have : Complex.sin (((2 * m : ℕ) : ℝ) * (π / 2)) = 0 := by
      rw [← Complex.sin_nat_mul_pi m]
      congr 1
      push_cast
      ring
    rw [this, neg_zero, zero_mul]

private theorem setOf_mathieuWI_zero : {a : ℝ | mathieuWI a 0 (π / 2) = 0} =
    range fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
  refine setOf_eq_range_sq (fun s ⟨a, ha, has⟩ ↦ ?_) fun m ↦ ?_
  · rw [mem_ofPred_eq, has, mathieuWI_sq_zero] at ha
    exact exists_sq_eq_of_cos_eq_zero ha
  · rw [mem_ofPred_eq, Complex.ofReal_pow, mathieuWI_sq_zero, Complex.cos_eq_zero_iff]
    exact ⟨m, by push_cast; ring⟩

private theorem setOf_mathieuWII_zero : {a : ℝ | mathieuWII a 0 (π / 2) = 0} =
    range fun m : ℕ ↦ ((2 * m + 2 : ℕ) : ℝ) ^ 2 := by
  refine setOf_eq_range_sq (fun s ⟨a, ha, has⟩ ↦ ?_) fun m ↦ ?_
  · rw [mem_ofPred_eq, has] at ha
    have hs : s ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, mathieuWII_zero_zero] at ha
      exact div_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) two_ne_zero ha
    rw [mathieuWII_sq_zero hs, div_eq_zero_iff, or_iff_left hs] at ha
    obtain ⟨m, hm⟩ := exists_sq_eq_of_sin_eq_zero ha
    cases m with
    | zero => exact absurd (by simpa using hm) hs
    | succ m => exact ⟨m, by rw [hm, mul_add_one]⟩
  · have hm : (((2 * m + 2 : ℕ) : ℝ) : ℂ) ≠ 0 := by norm_cast
    rw [mem_ofPred_eq, Complex.ofReal_pow, mathieuWII_sq_zero hm, div_eq_zero_iff,
      Complex.sin_eq_zero_iff]
    exact .inl ⟨m + 1, by push_cast; ring⟩

private theorem strictMono_natCast_sq {f : ℕ → ℕ} (hf : StrictMono f) :
    StrictMono fun m ↦ (f m : ℝ) ^ 2 :=
  fun _ _ h ↦ pow_lt_pow_left₀ (Nat.cast_lt.2 (hf h)) (Nat.cast_nonneg _) two_ne_zero

/-- `a_n(0) = n²`. -/
theorem mathieuA_zero_right (n : ℕ) : mathieuA n 0 = n ^ 2 := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · rw [mathieuA_two_mul, Complex.ofReal_zero, setOf_deriv_mathieuWI_zero]
    exact (strictMono_natCast_sq fun _ _ h ↦ by omega).nthLeast_range m
  · rw [mathieuA_two_mul_add_one, Complex.ofReal_zero, setOf_mathieuWI_zero]
    exact (strictMono_natCast_sq fun _ _ h ↦ by omega).nthLeast_range m

/-- `b_n(0) = n²`. For `n = 0` this is the convention `b_0 = 0`. -/
theorem mathieuB_zero_right (n : ℕ) : mathieuB n 0 = n ^ 2 := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · cases m with
    | zero => simp
    | succ m =>
      rw [mul_add_one, mathieuB_two_mul_add_two, Complex.ofReal_zero, setOf_mathieuWII_zero]
      exact (strictMono_natCast_sq fun _ _ h ↦ by omega).nthLeast_range m
  · rw [← mathieuA_odd_neg, neg_zero, mathieuA_zero_right]

/-! ### Periodic solutions -/

section Periodic

variable {a : ℂ}

/-- For real `q`, if `w_I(π; a, q) = t` with `-1 ≤ t ≤ 1`, then `a` is real. -/
private theorem exists_eq_ofReal_of_mathieuWI_pi_eq {t : ℝ} (ht : |t| ≤ 1)
    (h : mathieuWI a q π = t) : ∃ r : ℝ, a = r := by
  refine ⟨a.re, (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 ?_)).symm⟩
  refine im_eq_zero_of_hillDiscriminant_eq_ofReal (continuous_neg_two_mul_cos q) (t := 2 * t)
    (by rw [abs_mul, abs_two]; linarith) ?_
  rw [hillDiscriminant_mathieu, h, Complex.ofReal_mul, Complex.ofReal_ofNat]

private theorem exists_eq_ofReal_iff_mem_range {f : ℕ → ℝ} {F : ℂ → ℂ}
    (hf : range f = {a : ℝ | F a = 0}) {r : ℝ} : (∃ m, (r : ℂ) = f m) ↔ F r = 0 := by
  have h : r ∈ range f ↔ F r = 0 := by rw [hf, mem_ofPred_eq]
  rw [← h]
  exact exists_congr fun m ↦ by rw [Complex.ofReal_inj, eq_comm]

/-- For real `q` and complex `a`, Mathieu's equation has a nonzero entire solution of period `π` if
and only if `a` is one of the characteristic values `a_{2m}(q)`, `b_{2m+2}(q)`, `m ≥ 0`. -/
theorem exists_isMathieuSolution_periodic_pi_iff :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Periodic w π) ↔
      ∃ m, a = mathieuA (2 * m) q ∨ a = mathieuB (2 * m + 2) q := by
  have h1 : (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Periodic w π) ↔
      mathieuWI a q π = 1 := by
    have h := exists_mathieuSolution_forall_add_pi_eq_mul_iff a q 1
    simp only [one_mul] at h
    refine h.trans ⟨fun h' ↦ by linear_combination -h' / 2, fun h' ↦ by rw [h']; norm_num⟩
  have h2 {r : ℝ} : mathieuWI r q π = 1 ↔
      ∃ m, (r : ℂ) = mathieuA (2 * m) q ∨ (r : ℂ) = mathieuB (2 * m + 2) q := by
    rw [mathieuWI_pi_eq_one_iff, exists_or,
      exists_eq_ofReal_iff_mem_range (F := fun a ↦ deriv (mathieuWI a q) (π / 2))
        (range_mathieuA_two_mul q),
      exists_eq_ofReal_iff_mem_range (F := fun a ↦ mathieuWII a q (π / 2))
        (range_mathieuB_two_mul_add_two q)]
  rw [h1]
  constructor
  · intro h
    obtain ⟨r, rfl⟩ := exists_eq_ofReal_of_mathieuWI_pi_eq (t := 1) (by simp) (by simpa using h)
    exact h2.1 h
  · rintro ⟨m, rfl | rfl⟩
    exacts [h2.2 ⟨m, .inl rfl⟩, h2.2 ⟨m, .inr rfl⟩]

/-- For real `q` and complex `a`, Mathieu's equation has a nonzero entire solution of antiperiod `π`
if and only if `a` is one of the characteristic values `a_{2m+1}(q)`, `b_{2m+1}(q)`, `m ≥ 0`. -/
theorem exists_isMathieuSolution_antiperiodic_pi_iff :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Antiperiodic w π) ↔
      ∃ m, a = mathieuA (2 * m + 1) q ∨ a = mathieuB (2 * m + 1) q := by
  have h1 : (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Antiperiodic w π) ↔
      mathieuWI a q π = -1 := by
    have h := exists_mathieuSolution_forall_add_pi_eq_mul_iff a q (-1)
    simp only [neg_one_mul] at h
    refine h.trans ⟨fun h' ↦ by linear_combination h' / 2, fun h' ↦ by rw [h']; norm_num⟩
  have h2 {r : ℝ} : mathieuWI r q π = -1 ↔
      ∃ m, (r : ℂ) = mathieuA (2 * m + 1) q ∨ (r : ℂ) = mathieuB (2 * m + 1) q := by
    rw [mathieuWI_pi_eq_neg_one_iff, exists_or,
      exists_eq_ofReal_iff_mem_range (F := fun a ↦ mathieuWI a q (π / 2))
        (range_mathieuA_two_mul_add_one q),
      exists_eq_ofReal_iff_mem_range (F := fun a ↦ deriv (mathieuWII a q) (π / 2))
        (range_mathieuB_two_mul_add_one q)]
  rw [h1]
  constructor
  · intro h
    obtain ⟨r, rfl⟩ := exists_eq_ofReal_of_mathieuWI_pi_eq (t := -1) (by simp) (by simpa using h)
    exact h2.1 h
  · rintro ⟨m, rfl | rfl⟩
    exacts [h2.2 ⟨m, .inl rfl⟩, h2.2 ⟨m, .inr rfl⟩]

/-- For real `q` and complex `a`, Mathieu's equation has a nonzero entire solution of period `2π` if
and only if `a = a_n(q)` for some `n ≥ 0` or `a = b_n(q)` for some `n ≥ 1`. -/
theorem exists_isMathieuSolution_periodic_two_mul_pi_iff :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Periodic w (2 * π)) ↔
      ∃ n, a = mathieuA n q ∨ n ≠ 0 ∧ a = mathieuB n q := by
  have h1 : (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Periodic w (2 * π)) ↔
      (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Periodic w π) ∨
        ∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ Function.Antiperiodic w π := by
    constructor
    · rintro ⟨w, hw, hw0, hper⟩
      by_cases h : (fun z ↦ w (z + π)) + w = 0
      · exact .inr ⟨w, hw, hw0, fun z ↦ eq_neg_of_add_eq_zero_left (congrFun h z)⟩
      · refine .inl ⟨_, hw.comp_add_pi.add hw, h, fun z ↦ ?_⟩
        simp only [Pi.add_apply]
        rw [add_assoc, ← two_mul, hper, add_comm]
    · rintro (⟨w, hw, hw0, h⟩ | ⟨w, hw, hw0, h⟩)
      · exact ⟨w, hw, hw0, by simpa using h.nat_mul 2⟩
      · exact ⟨w, hw, hw0, h.periodic_two_mul⟩
  rw [h1, exists_isMathieuSolution_periodic_pi_iff, exists_isMathieuSolution_antiperiodic_pi_iff]
  constructor
  · rintro (⟨m, h | h⟩ | ⟨m, h | h⟩)
    exacts [⟨_, .inl h⟩, ⟨_, .inr ⟨by omega, h⟩⟩, ⟨_, .inl h⟩, ⟨_, .inr ⟨by omega, h⟩⟩]
  · rintro ⟨n, h⟩
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · rcases h with h | ⟨hm, h⟩
      · exact .inl ⟨m, .inl h⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul hm)
        exact .inl ⟨k, .inr h⟩
    · exact .inr ⟨m, h.imp_right And.right⟩

end Periodic

/-- For real `q ≠ 0` and `n ≥ 1`, `a_n(q) ≠ b_n(q)`: by Ince's theorem the solutions of period `2π`
of Mathieu's equation do not coexist. For `q = 0` both values are `n²`. -/
theorem mathieuA_ne_mathieuB {n : ℕ} (hn : n ≠ 0) (hq : q ≠ 0) : mathieuA n q ≠ mathieuB n q := by
  intro h
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  refine mathieuMonodromy_ne_smul_one (a := mathieuA n q) hq' (mathieuWI (mathieuA n q) q π) ?_
  have key : mathieuWII (mathieuA n q) q π = 0 ∧ deriv (mathieuWI (mathieuA n q) q) π = 0 := by
    rw [mathieuWII_pi, deriv_mathieuWI_pi]
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (right_ne_zero_of_mul hn)
      have hB := mathieuWII_mathieuB_two_mul_add_two q k
      rw [← mul_add_one, ← h] at hB
      simp [hB, deriv_mathieuWI_mathieuA_two_mul]
    · have hB := deriv_mathieuWII_mathieuB_two_mul_add_one q m
      rw [← h] at hB
      simp [hB, mathieuWI_mathieuA_two_mul_add_one]
  rw [mathieuMonodromy_def, key.1, key.2, ← mathieuWI_pi_eq_deriv_mathieuWII_pi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end TauCeti
