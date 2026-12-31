/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Normalized
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zeros.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.LommelIntegral
import TauCeti.Analysis.SpecialFunctions.Bessel.Rotation
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Reality of the zeros of `J_ν` for real `ν ≥ -1`

For `ν > -1`, if `z` is a zero that is neither real nor imaginary, then `z² ≠ (conj z)²`, and the
orthogonality relation at the two zeros `z` and `conj z` gives `∫₀¹ t |J_ν(zt)|² dt = 0`. This is
impossible, since `J_ν` has finitely many zeros in a disc. On the imaginary axis the series of
`𝔧_ν` has nonnegative terms and a positive constant term.

See B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Bessel/DiniZeros.lean`, for another proof of reality.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace Complex

/-- For real `ν ≥ -1` all zeros of `J_ν` are real (DLMF §10.21(i)). For `ν < -1` that is not an
integer, `J_ν` can have zeros off the real axis. -/
theorem im_eq_zero_of_besselJ_eq_zero {ν : ℝ} (hν : -1 ≤ ν) {z : ℂ} (h : besselJ ν z = 0) :
    z.im = 0 := by
  -- At the endpoint use J_{-1} = -J₁.
  obtain ⟨ν, hν, h⟩ : ∃ μ : ℝ, -1 < μ ∧ besselJ μ z = 0 := by
    rcases hν.eq_or_lt with rfl | hlt
    · refine ⟨1, by norm_num, ?_⟩
      have hneg := besselJ_neg_int 1 z
      norm_num at hneg
      simpa [hneg] using h
    · exact ⟨ν, hlt, h⟩
  by_contra him
  have hz0 : z ≠ 0 := fun h0 ↦ him (by rw [h0, zero_im])
  rcases eq_or_ne z.re 0 with hre | hre
  · have hzI : z = z.im * I := by simpa [hre] using (re_add_im z).symm
    refine besselJNormalized_ofReal_mul_I_ne_zero hν z.im ?_
    rw [← hzI, TauCeti.besselJNormalized_eq_mul_besselJ _ hz0, h, mul_zero]
  -- `J_ν(z t)` and `J_ν(conj z t)` are conjugate, so orthogonality at `z` and `conj z` applies.
  have hconj {t : ℝ} (ht : 0 < t) : besselJ ν (conj z * t) = conj (besselJ ν (z * t)) := by
    rw [← besselJ_ofReal_conj ν fun harg ↦ ?_, map_mul, conj_ofReal]
    have := (arg_eq_pi_iff.1 harg).2
    simp [him, ht.ne'] at this
  have hint : EqOn (fun t : ℝ ↦ (t : ℂ) * besselJ ν (z * t) * besselJ ν (conj z * t))
      (fun t : ℝ ↦ ((t * ‖besselJ ν (z * t)‖ ^ 2 : ℝ) : ℂ)) (uIoc 0 1) := fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    simp only [hconj ht.1, mul_assoc, mul_conj, normSq_eq_norm_sq, ofReal_mul]
  have hsq : z ^ 2 ≠ conj z ^ 2 := by
    rw [Ne, sq_eq_sq_iff_eq_or_eq_neg, not_or]
    refine ⟨fun h' ↦ him (conj_eq_iff_im.1 h'.symm), fun h' ↦ hre ?_⟩
    have := congrArg re h'
    simp only [neg_re, conj_re] at this
    linarith
  have hi := (intervalIntegrable_mul_besselJ_mul_besselJ (ν := ν)
    (Or.inl (by simpa using hν)) z (conj z) 1).congr hint
  have h0 := integral_mul_besselJ_mul_besselJ_eq_zero (x := 1) hsq (by simpa using h)
    (by simpa [h] using hconj one_pos)
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦
      hint (Ioo_subset_Ioc_self.trans Ioc_subset_uIoc ht), intervalIntegral.integral_ofReal,
    ofReal_eq_zero] at h0
  exact (integral_mul_norm_besselJ_sq_pos hz0
    ⟨by simpa only [RCLike.re_to_complex, ofReal_re] using hi.1.re,
      by simpa only [RCLike.re_to_complex, ofReal_re] using hi.2.re⟩).ne' h0

end Complex

namespace TauCeti

/-- The zeros of `𝔧_ν` are simple, for every complex `ν` that is not a negative integer. -/
theorem deriv_besselJNormalized_ne_zero_of_eq_zero {ν z : ℂ} (hν : Gamma (ν + 1) ≠ 0)
    (h : besselJNormalized ν z = 0) : deriv (besselJNormalized ν) z ≠ 0 := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact one_ne_zero ((besselJNormalized_zero_right hν).symm.trans h)
  have hν1 : ν + 1 ≠ 0 := fun h0 ↦ hν (by rw [h0, Gamma_zero])
  have hν2 : Gamma (ν + 1 + 1) ≠ 0 := by
    rw [Gamma_add_one _ hν1]
    exact mul_ne_zero hν1 hν
  have hJ := besselJ_add_one_ne_zero_of_eq_zero hz ((besselJNormalized_eq_zero_iff hν hz).1 h)
  rw [deriv_besselJNormalized]
  exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero hz (mul_ne_zero two_ne_zero hν1)))
    ((besselJNormalized_eq_zero_iff hν2 hz).not.2 hJ)

/-- For real `ν > -1` the zeros of `𝔧_ν` are the points `±j_{ν,k}`, `k ≥ 1`. -/
theorem besselJNormalized_ofReal_eq_zero_iff {ν : ℝ} (hν : -1 < ν) {z : ℂ} :
    besselJNormalized ν z = 0 ↔ ∃ k : ℕ, (Real.besselJZero ν (k + 1) : ℂ) ^ 2 = z ^ 2 := by
  have hΓ := Gamma_ofReal_add_one_ne_zero hν
  -- For real `x > 0` the zeros of `𝔧_ν` are those of the real function `J_ν`.
  have hreal {x : ℝ} (hx : 0 < x) : besselJNormalized ν x = 0 ↔ Real.besselJ ν x = 0 := by
    rw [besselJNormalized_eq_zero_iff hΓ (ofReal_ne_zero.2 hx.ne'),
      Real.besselJ_eq_zero_iff ν hx.le]
  constructor
  · intro h
    have hz : z ≠ 0 := by
      rintro rfl
      exact one_ne_zero ((besselJNormalized_zero_right hΓ).symm.trans h)
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, conj_eq_iff_re.1 (conj_eq_iff_im.2
      (im_eq_zero_of_besselJ_eq_zero hν.le ((besselJNormalized_eq_zero_iff hΓ hz).1 h)))⟩
    have hx : 0 < |x| := abs_pos.2 (ofReal_ne_zero.1 hz)
    have habs : besselJNormalized ν (|x| : ℝ) = 0 := by
      rcases abs_choice x with hx' | hx' <;> simp [hx', h]
    obtain ⟨m, hm, hxm⟩ := Real.exists_eq_besselJZero hx ((hreal hx).1 habs)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact ⟨k, by rw [← hxm, ← ofReal_pow, sq_abs, ofReal_pow]⟩
  · rintro ⟨k, hk⟩
    have h0 := (hreal (Real.besselJZero_pos ν (k + 1))).2 (Real.besselJ_besselJZero ν (k + 1))
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with hk | hk
    · rwa [← hk]
    · rwa [hk, besselJNormalized_neg] at h0

end TauCeti
