/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ZeroBalanced.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.NegNatTopology
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Bounds
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Ordinary.Basic

/-!
# Quantitative bounds for the zero-balanced hypergeometric tail

Uniform remainder and parameter-derivative bounds for `TauCeti.zeroBalancedTail a x` on the
open unit disc `‖x‖ < 1`:

* `TauCeti.norm_zeroBalancedTail_le`: explicit uniform bound
  `‖zeroBalancedTail a x‖ ≤ 8 / (1 - ‖x‖) * ‖x‖ * (1 + ‖log x‖)` for `0 ≤ a.re`, `‖a‖ ≤ 1`.
* `TauCeti.norm_deriv_zeroBalancedTail_le`: Cauchy derivative estimate on
  `closedBall (1 / 2 : ℂ) (3 / 8)`.
* `TauCeti.norm_deriv_ofReal_zeroBalancedTail_le`: real parameter derivative bound on
  `[1 / 8, 7 / 8]`.
* `TauCeti.norm_zeroBalancedTail_sub_le`: mean-value Lipschitz bound in `a` on `[1 / 8, 7 / 8]`.
* `TauCeti.exists_norm_mul_zeroBalancedTail_and_deriv_le`: uniform
  `O(‖x‖(1 + ‖log x‖) / (1 - ‖x‖))` bound on `Γ(2a) / Γ(a)² * zeroBalancedTail a x` and its
  real `a`-derivative on `[1 / 4, 3 / 4]` (CDT Lemma 5.2.9).

## References

* F. Calegari, V. Dimitrov and Y. Tang (CDT), *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), Lemma 5.2.9 (p. 676).
-/

public section

open Complex Filter Metric Set
open scoped Real

namespace TauCeti

/-- Explicit uniform bound on `zeroBalancedTail a x` for `0 ≤ a.re`, `‖a‖ ≤ 1`, and `‖x‖ < 1`. -/
theorem norm_zeroBalancedTail_le {a x : ℂ} (hre : 0 ≤ a.re) (ha : ‖a‖ ≤ 1) (hx : ‖x‖ < 1) :
    ‖zeroBalancedTail a x‖ ≤ 8 / (1 - ‖x‖) * ‖x‖ * (1 + ‖Complex.log x‖) := by
  let M : ℝ := 8 * (1 + ‖Complex.log x‖)
  have hgeom : HasSum (fun k : ℕ ↦ ‖x‖ ^ (k + 1) * M)
      (8 / (1 - ‖x‖) * ‖x‖ * (1 + ‖Complex.log x‖)) := by
    convert ((((hasSum_geometric_of_lt_one (norm_nonneg x) hx).mul_left ‖x‖).mul_right M).congr_fun
      fun k ↦ by rw [← pow_succ']) using 1
    dsimp [M]; ring
  have hterm (k : ℕ) :
      ‖ordinaryHypergeometricCoefficient a a 1 (k + 1) * x ^ (k + 1) *
          (-Complex.log x + 2 *
            (Complex.digamma ((k + 1 : ℕ) + 1) - Complex.digamma ((k + 1 : ℕ) + a)))‖ ≤
        ‖x‖ ^ (k + 1) * M := by
    have hc : ‖ordinaryHypergeometricCoefficient a a 1 (k + 1)‖ ≤ 1 :=
      norm_ordinaryHypergeometricCoefficient_one_le_one ha ha (k + 1)
    have h1 := Complex.norm_digamma_sub_digamma_le_of_one_le_re
      (s := ((k + 1 : ℕ) : ℂ) + 1) (w := ((k + 1 : ℕ) : ℂ) + a)
      (by simp only [add_re, natCast_re, Nat.cast_add, Nat.cast_one, one_re]; linarith)
      (by simp only [add_re, natCast_re, Nat.cast_add, Nat.cast_one, one_re]; linarith)
    rw [add_sub_add_left_eq_sub] at h1
    have h1a : ‖(1 : ℂ) - a‖ ≤ 2 := (norm_sub_le 1 a).trans (by rw [norm_one]; linarith)
    have hdig : ‖Complex.digamma (((k + 1 : ℕ) : ℂ) + 1) -
        Complex.digamma (((k + 1 : ℕ) : ℂ) + a)‖ ≤ 7 / 2 := by
      nlinarith [Real.pi_pos, Real.pi_lt_d2, pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le
        (by norm_num : 2 ≠ 0)]
    have hlog : ‖-Complex.log x + 2 * (Complex.digamma (((k + 1 : ℕ) : ℂ) + 1) -
        Complex.digamma (((k + 1 : ℕ) : ℂ) + a))‖ ≤ M :=
      (norm_add_le _ _).trans <| by
        rw [norm_neg, norm_mul, Complex.norm_ofNat]
        dsimp [M]; linarith [norm_nonneg (Complex.log x)]
    rw [norm_mul, norm_mul, norm_pow]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg x) _)) hlog
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom.summable
  rw [zeroBalancedTail_def, ← hgeom.tsum_eq]
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hterm hgeom.summable)

private theorem norm_ofReal_sub_half (a : ℝ) : ‖(a : ℂ) - 1 / 2‖ = |a - 1 / 2| := by
  have hsub : (a : ℂ) - 1 / 2 = ((a - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]

/-- Cauchy derivative estimate for `b ↦ zeroBalancedTail b x` on `closedBall (1 / 2 : ℂ) (3 / 8)`
and `‖x‖ < 1`. -/
theorem norm_deriv_zeroBalancedTail_le {a x : ℂ}
    (ha : a ∈ closedBall (1 / 2 : ℂ) (3 / 8)) (hx : ‖x‖ < 1) :
    ‖deriv (fun b : ℂ ↦ zeroBalancedTail b x) a‖ ≤
      64 / (1 - ‖x‖) * ‖x‖ * (1 + ‖Complex.log x‖) := by
  have hre_half : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hmem {b : ℂ} (hb : b ∈ closedBall a (1 / 8)) : 0 ≤ b.re ∧ ‖b‖ ≤ 1 := by
    have hb12 : ‖b - (1 / 2 : ℂ)‖ ≤ 1 / 2 :=
      ((norm_add_le (b - a) (a - (1 / 2 : ℂ))).trans_eq' (by ring_nf)).trans
        (by linarith [mem_closedBall_iff_norm.mp hb, mem_closedBall_iff_norm.mp ha])
    have hbre := (abs_le.mp (abs_re_le_norm (b - (1 / 2 : ℂ)))).1
    have hbn : ‖b‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖b - (1 / 2 : ℂ)‖ :=
      (norm_add_le (1 / 2 : ℂ) (b - (1 / 2 : ℂ))).trans_eq' (by ring_nf)
    rw [sub_re, hre_half] at hbre
    rw [hnorm_half] at hbn
    exact ⟨by linarith, by linarith⟩
  have hdiff : DifferentiableOn ℂ (fun b : ℂ ↦ zeroBalancedTail b x) (closedBall a (1 / 8)) :=
    ((analyticOnNhd_zeroBalancedTail_left hx).mono fun b hb ↦
      Complex.ne_neg_succ_of_neg_one_lt_re (by linarith [(hmem hb).1])).differentiableOn
  exact (norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8)
    (hdiff.mono closure_ball_subset_closedBall).diffContOnCl
    (C := 8 / (1 - ‖x‖) * ‖x‖ * (1 + ‖Complex.log x‖)) fun _ hb ↦
      norm_zeroBalancedTail_le (hmem (sphere_subset_closedBall hb)).1
        (hmem (sphere_subset_closedBall hb)).2 hx).trans_eq (by ring)

/-- Real parameter derivative bound for `zeroBalancedTail` on `[1 / 8, 7 / 8]` and `‖x‖ < 1`. -/
theorem norm_deriv_ofReal_zeroBalancedTail_le {a : ℝ}
    (ha₁ : 1 / 8 ≤ a) (ha₂ : a ≤ 7 / 8) {x : ℂ} (hx : ‖x‖ < 1) :
    ‖deriv (fun b : ℝ ↦ zeroBalancedTail b x) a‖ ≤
      64 / (1 - ‖x‖) * ‖x‖ * (1 + ‖Complex.log x‖) := by
  have hd : DifferentiableAt ℂ (fun b : ℂ ↦ zeroBalancedTail b x) a :=
    (analyticOnNhd_zeroBalancedTail_left hx a
      (Complex.ne_neg_succ_of_neg_one_lt_re
        (by simp only [Complex.ofReal_re]; linarith))).differentiableAt
  rw [hd.hasDerivAt.comp_ofReal.deriv]
  refine norm_deriv_zeroBalancedTail_le (mem_closedBall_iff_norm.mpr ?_) hx
  rw [norm_ofReal_sub_half, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Mean-value Lipschitz bound on `a ↦ zeroBalancedTail a x` across `[1 / 8, 7 / 8]` for
`‖x‖ < 1`. -/
theorem norm_zeroBalancedTail_sub_le {a₁ a₂ : ℝ}
    (ha₁ : a₁ ∈ Icc (1 / 8 : ℝ) (7 / 8)) (ha₂ : a₂ ∈ Icc (1 / 8 : ℝ) (7 / 8))
    {x : ℂ} (hx : ‖x‖ < 1) :
    ‖zeroBalancedTail a₁ x - zeroBalancedTail a₂ x‖ ≤
      64 / (1 - ‖x‖) * |a₁ - a₂| * ‖x‖ * (1 + ‖Complex.log x‖) :=
  ((convex_Icc (1 / 8 : ℝ) (7 / 8)).norm_image_sub_le_of_norm_deriv_le
    (f := fun b : ℝ ↦ zeroBalancedTail b x) (fun b hb ↦
      ((analyticOnNhd_zeroBalancedTail_left hx b
        (Complex.ne_neg_succ_of_neg_one_lt_re
          (by simp only [Complex.ofReal_re]; linarith [hb.1]))).differentiableAt.hasDerivAt
        |>.comp_ofReal.differentiableAt))
    (fun _ (hb : _ ∈ Icc (1 / 8 : ℝ) (7 / 8)) ↦
      norm_deriv_ofReal_zeroBalancedTail_le hb.1 hb.2 hx) ha₂ ha₁).trans_eq
    (by rw [Real.norm_eq_abs]; ring)

private theorem closedBall_real_mem_bounds {a : ℝ} (ha : a ∈ Icc (1 / 4 : ℝ) (3 / 4))
    {b : ℂ} (hb : b ∈ closedBall (a : ℂ) (1 / 16)) :
    b ∈ closedBall (1 / 2 : ℂ) (5 / 16) ∧ 3 / 16 ≤ b.re ∧ ‖b‖ ≤ 1 := by
  have hba : ‖b - a‖ ≤ 1 / 16 := mem_closedBall_iff_norm.mp hb
  have ha12 : ‖(a : ℂ) - 1 / 2‖ ≤ 1 / 4 := by
    rw [norm_ofReal_sub_half, abs_le]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hbre := (abs_le.mp (abs_re_le_norm (b - a))).1
  simp only [sub_re, ofReal_re] at hbre
  have han : ‖(a : ℂ)‖ ≤ 3 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ha.1])]; exact ha.2
  have hbn : ‖b‖ ≤ ‖(a : ℂ)‖ + ‖b - a‖ :=
    (norm_add_le (a : ℂ) (b - a)).trans_eq' (by ring_nf)
  exact ⟨mem_closedBall_iff_norm.mpr (((norm_add_le (b - a) ((a : ℂ) - 1 / 2)).trans_eq'
    (by ring_nf)).trans (by linarith)), by linarith [ha.1], by linarith⟩

/-- Uniform `O(‖x‖(1 + ‖log x‖) / (1 - ‖x‖))` bound on the Gamma-normalized `k ≥ 1` remainder
`Γ(2a) / Γ(a)² * zeroBalancedTail a x` and its real `a`-derivative on `[1 / 4, 3 / 4]`
(CDT Lemma 5.2.9). -/
theorem exists_norm_mul_zeroBalancedTail_and_deriv_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃a : ℝ⦄, a ∈ Icc (1 / 4 : ℝ) (3 / 4) → ∀ ⦃x : ℂ⦄, ‖x‖ < 1 →
      ‖Complex.Gamma (2 * a) / Complex.Gamma a ^ 2 * zeroBalancedTail a x‖ ≤
        C / (1 - ‖x‖) * ‖x‖ * (1 + ‖Complex.log x‖) ∧
      ‖deriv (fun b : ℝ ↦ Complex.Gamma (2 * b) / Complex.Gamma b ^ 2 * zeroBalancedTail b x) a‖ ≤
        C / (1 - ‖x‖) * ‖x‖ * (1 + ‖Complex.log x‖) := by
  have hre_half : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hgamma : AnalyticOnNhd ℂ (fun b : ℂ ↦ Complex.Gamma (2 * b) / Complex.Gamma b ^ 2)
      (closedBall (1 / 2 : ℂ) (5 / 16)) :=
    analyticOnNhd_Gamma_two_mul_div_Gamma_sq.mono fun b hb ↦ by
      have hba := mem_closedBall_iff_norm.mp hb
      have hsub := (abs_le.mp (abs_re_le_norm (b - (1 / 2 : ℂ)))).1
      rw [sub_re, hre_half] at hsub
      exact ne_neg_natCast_of_re_pos
        (by simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (1 / 2 : ℂ) (5 / 16)).exists_bound_of_continuousOn
    hgamma.continuousOn
  let M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨128 * M', by positivity, fun a ha x hx ↦ ?_⟩
  have hbound : ∀ b ∈ closedBall (a : ℂ) (1 / 16),
      ‖Complex.Gamma (2 * b) / Complex.Gamma b ^ 2 * zeroBalancedTail b x‖ ≤
        8 * M' / (1 - ‖x‖) * ‖x‖ * (1 + ‖Complex.log x‖) := fun b hb ↦ by
    obtain ⟨hsub, hb0, hb1⟩ := closedBall_real_mem_bounds ha hb
    rw [norm_mul]
    exact (mul_le_mul ((hM b hsub).trans (le_max_left _ _))
      (norm_zeroBalancedTail_le (by linarith) hb1 hx) (norm_nonneg _) hM'.le).trans_eq (by ring)
  have hdiff : DifferentiableOn ℂ
      (fun b : ℂ ↦ Complex.Gamma (2 * b) / Complex.Gamma b ^ 2 * zeroBalancedTail b x)
      (closedBall (a : ℂ) (1 / 16)) :=
    ((hgamma.mono fun _ hb ↦ (closedBall_real_mem_bounds ha hb).1).differentiableOn).mul
      (((analyticOnNhd_zeroBalancedTail_left hx).mono fun b hb ↦
        Complex.ne_neg_succ_of_neg_one_lt_re
          (by linarith [(closedBall_real_mem_bounds ha hb).2.1])).differentiableOn)
  refine ⟨(hbound a (mem_closedBall_self (by norm_num))).trans
    (by have : 0 < 1 - ‖x‖ := sub_pos.mpr hx; gcongr; linarith), ?_⟩
  rw [(hdiff.differentiableAt (closedBall_mem_nhds _ (by norm_num))).hasDerivAt.comp_ofReal.deriv]
  exact (norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 16)
    (hdiff.mono closure_ball_subset_closedBall).diffContOnCl
    fun b hb ↦ hbound b (sphere_subset_closedBall hb)).trans_eq (by ring)

end TauCeti
