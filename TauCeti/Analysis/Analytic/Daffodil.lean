/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.Ray
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# The Daffodil lemma

Let `aₙ ≥ 0` be real coefficients whose support is aperiodic: for every `d ≥ 2` it contains two
indices that are not congruent modulo `d`. If `∑ aₙ |z|ⁿ` converges and `z` lies off the ray
`[0, ∞)`, then `|∑ aₙ zⁿ| < ∑ aₙ |z|ⁿ`.

Equality in the triangle inequality would put all terms `aₙ zⁿ` with `aₙ ≠ 0` on one ray, so that
`wᵐ = wⁿ` for `w = z / |z|` and all `m`, `n` in the support. Then `m ≡ n` modulo the order of `w`;
by aperiodicity that order is `1`, so `w = 1` and `z` lies on `[0, ∞)`. The strict inequality for
two terms off a common ray is `TauCeti.norm_tsum_lt_tsum_norm_of_not_sameRay`.

Aperiodicity cannot be dropped: for `aₙ = 1` at even `n` and `aₙ = 0` at odd `n` the two sides
agree at every `z = -r` with `0 ≤ r < 1`.

## Main results

* `TauCeti.norm_tsum_lt_of_aperiodic_of_summable`: the Daffodil lemma under convergence of
  `∑ aₙ |z|ⁿ`.
* `TauCeti.norm_tsum_lt_of_aperiodic`: the Daffodil lemma inside the disc of convergence.
* `Polynomial.sum_mul_one_sub_cos_pos` gives the strict real-part inequality on the unit circle
  for polynomials with nonnegative nonconstant coefficients and support of gcd one.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Definition IV.5 and Lemma IV.1, p. 266.
-/

public section

namespace TauCeti

/-- **Daffodil lemma.** Let `aₙ ≥ 0` have aperiodic support (for every `d ≥ 2` there are indices
`m`, `n` with `aₘ ≠ 0`, `aₙ ≠ 0` and `m ≢ n [MOD d]`). If `∑ aₙ |z|ⁿ` converges and `z` lies off
the ray `[0, ∞)`, then `|∑ aₙ zⁿ| < ∑ aₙ |z|ⁿ`. -/
theorem norm_tsum_lt_of_aperiodic_of_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hper : ∀ d : ℕ, 2 ≤ d → ∃ m n, a m ≠ 0 ∧ a n ≠ 0 ∧ ¬m ≡ n [MOD d]) {z : ℂ}
    (hsum : Summable fun n ↦ a n * ‖z‖ ^ n) (hz : z.im ≠ 0 ∨ z.re < 0) :
    ‖∑' n, (a n : ℂ) * z ^ n‖ < ∑' n, a n * ‖z‖ ^ n := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hr : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
  have hnorm (n : ℕ) : ‖(a n : ℂ) * z ^ n‖ = a n * ‖z‖ ^ n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha n), norm_pow]
  simp only [← hnorm] at hsum ⊢
  obtain ⟨m, n, hmn⟩ : ∃ m n, ¬SameRay ℝ ((a m : ℂ) * z ^ m) ((a n : ℂ) * z ^ n) := by
    by_contra! hray
    -- On a common ray, the terms of the support all have the same direction `(z / |z|)ⁿ`.
    obtain ⟨u, hu⟩ : ∃ u : ℂˣ, (u : ℂ) = z / ‖z‖ := ⟨Units.mk0 _ (div_ne_zero hz0 hr), rfl⟩
    have hmod (m n : ℕ) (hm : a m ≠ 0) (hn : a n ≠ 0) : m ≡ n [MOD orderOf u] := by
      refine pow_eq_pow_iff_modEq.1 (Units.ext ?_)
      have h := SameRay.norm_smul_eq (hray m n)
      rw [hnorm, hnorm, Complex.real_smul, Complex.real_smul] at h
      have hab : (a m : ℂ) * a n ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hm)
        (Complex.ofReal_ne_zero.2 hn)
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu, div_pow, div_pow,
        div_eq_div_iff (pow_ne_zero _ hr) (pow_ne_zero _ hr)]
      refine mul_left_cancel₀ hab ?_
      push_cast at h
      linear_combination -h
    rcases Nat.lt_or_ge (orderOf u) 2 with hu2 | hu2
    · obtain ⟨m, n, hm, hn, hne⟩ := hper 2 le_rfl
      obtain hd | hd : orderOf u = 0 ∨ orderOf u = 1 := by omega
      · have h0 := hmod m n hm hn
        rw [hd, Nat.modEq_zero_iff] at h0
        exact hne (h0 ▸ Nat.ModEq.refl m)
      · -- The direction `z / |z|` is `1`, so `z = |z|` lies on `[0, ∞)`.
        have hw : z = ‖z‖ := by
          rw [← div_eq_one_iff_eq hr, ← hu, orderOf_eq_one_iff.1 hd, Units.val_one]
        rw [hw, Complex.ofReal_im, Complex.ofReal_re] at hz
        exact hz.elim (fun h ↦ h rfl) fun h ↦ (norm_nonneg z).not_gt h
    · obtain ⟨m, n, hm, hn, hne⟩ := hper _ hu2
      exact hne (hmod m n hm hn)
  exact norm_tsum_lt_tsum_norm_of_not_sameRay hsum hmn

/-- **Daffodil lemma** inside the disc of convergence. Let `aₙ ≥ 0` have aperiodic support and
let `∑ aₙ rⁿ` converge for `0 ≤ r < R`. Then `|∑ aₙ zⁿ| < ∑ aₙ |z|ⁿ` for every `z` with `|z| < R`
off the ray `[0, ∞)`. -/
theorem norm_tsum_lt_of_aperiodic {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hper : ∀ d : ℕ, 2 ≤ d → ∃ m n, a m ≠ 0 ∧ a n ≠ 0 ∧ ¬m ≡ n [MOD d])
    {R : ℝ} (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n ↦ a n * r ^ n)
    {z : ℂ} (hz : ‖z‖ < R) (hz' : z.im ≠ 0 ∨ z.re < 0) :
    ‖∑' n, (a n : ℂ) * z ^ n‖ < ∑' n, a n * ‖z‖ ^ n :=
  norm_tsum_lt_of_aperiodic_of_summable ha hper (hsum _ (norm_nonneg z) hz) hz'

end TauCeti

namespace Polynomial

open Complex TauCeti
open scoped Real

/-- **Aperiodicity.** If the support of `P` has greatest common divisor `1`, and its nonconstant
coefficients are nonnegative, the real part of `P(e^{iθ})` is below `P(1)` for `0 < |θ| ≤ π`. -/
theorem sum_mul_one_sub_cos_pos {P : ℝ[X]} (hP : ∀ j ≠ 0, 0 ≤ P.coeff j)
    (hgcd : ∀ d : ℕ, 2 ≤ d → ∃ j, P.coeff j ≠ 0 ∧ ¬d ∣ j) {θ : ℝ} (hθ : θ ≠ 0) (hθπ : |θ| ≤ π) :
    0 < ∑ j ∈ P.support, P.coeff j * (1 - Real.cos (j * θ)) := by
  -- Replace the constant coefficient by `1`, and apply the Daffodil lemma at `z = e^{iθ}`.
  set q : ℕ → ℝ := fun j ↦ if j = 0 then 1 else P.coeff j with hq
  have hqj {j : ℕ} (hj : j ≠ 0) : q j = P.coeff j := ite_eq_right hj
  have hq_nonneg (j : ℕ) : 0 ≤ q j := by
    rcases eq_or_ne j 0 with rfl | hj
    · simp [hq]
    · exact hqj hj ▸ hP j hj
  have hq_supp : ∀ j ∉ insert 0 P.support, q j = 0 := fun j hj ↦ by
    rw [Finset.mem_insert, not_or, notMem_support_iff] at hj
    rw [hqj hj.1, hj.2]
  have hz : (exp (θ * I)).im ≠ 0 ∨ (exp (θ * I)).re < 0 := by
    rw [exp_ofReal_mul_I_im, exp_ofReal_mul_I_re]
    by_contra! h
    have hcos : Real.cos θ = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have := abs_le.1 hθπ
    exact hθ ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).1 hcos)
  have hlt := norm_tsum_lt_of_aperiodic_of_summable hq_nonneg (fun d hd ↦ by
    obtain ⟨j, hj, hdj⟩ := hgcd d hd
    have hj0 : j ≠ 0 := by rintro rfl; exact hdj (dvd_zero d)
    exact ⟨0, j, by simp [hq], hqj hj0 ▸ hj, fun h ↦ hdj (Nat.modEq_zero_iff_dvd.1 h.symm)⟩)
    (summable_of_ne_finset_zero (s := insert 0 P.support) fun j hj ↦ by
      rw [hq_supp j hj, zero_mul]) hz
  rw [tsum_eq_sum (s := insert 0 P.support) fun j hj ↦ by rw [hq_supp j hj, ofReal_zero, zero_mul],
    tsum_eq_sum (s := insert 0 P.support) fun j hj ↦ by rw [hq_supp j hj, zero_mul]] at hlt
  replace hlt := (re_le_norm _).trans_lt hlt
  simp only [re_sum, re_ofReal_mul, re_exp_ofReal_mul_I_pow, norm_exp_ofReal_mul_I, one_pow,
    mul_one] at hlt
  calc 0 < ∑ j ∈ insert 0 P.support, q j * (1 - Real.cos (j * θ)) := by
        simpa only [mul_sub, mul_one, Finset.sum_sub_distrib, sub_pos] using hlt
    _ = ∑ j ∈ P.support, q j * (1 - Real.cos (j * θ)) :=
        Finset.sum_insert_of_eq_zero_if_notMem fun _ ↦ by simp
    _ = _ := Finset.sum_congr rfl fun j _ ↦ by
        rcases eq_or_ne j 0 with rfl | hj
        · simp
        · rw [hqj hj]

end Polynomial
