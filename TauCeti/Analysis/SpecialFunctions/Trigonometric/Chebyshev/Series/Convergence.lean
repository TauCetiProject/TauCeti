/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ExtremaInterpolation
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Monomial
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Absolutely convergent Chebyshev series

Let `f` be continuous on `[-1, 1]` with values in a real Banach space, with absolutely summable
Chebyshev coefficients `a_k`. Then the Chebyshev series `∑ a_k T_k` converges to `f` on `[-1, 1]`,
and the errors of the Chebyshev projection `f_n` and of the interpolant `p_n` in the Chebyshev
points `cos (jπ/n)` are given by the coefficients of degree greater than `n`:

`f - f_n = ∑_{k > n} a_k T_k` and `f - p_n = ∑_{k > n} a_k (T_k - q_k)`,

where `q_k` is the interpolant of `T_k`. For `n > 0` it is `T_m` with `m = chebyshevAlias n k`,
and for `n = 0` it is the constant `1`. Since both have norm at most `1` on `[-1, 1]`, the errors
are at most `∑_{k > n} ‖a_k‖` and `2 ∑_{k > n} ‖a_k‖`.

## Main results

* `ContinuousOn.hasSum_chebyshevCoeff_of_summable_norm`: the series converges to `f` on `[-1, 1]`.
* `ContinuousOn.hasSum_sub_chebyshevProj`, `ContinuousOn.hasSum_sub_chebyshevInterp`: the two error
  expansions.
* `ContinuousOn.norm_sub_chebyshevProj_le_tsum`,
  `ContinuousOn.norm_sub_chebyshevInterp_le_two_mul_tsum`: the two error bounds.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 3.1,
  Theorem 4.2 and (4.8)-(4.9).
-/

public section

noncomputable section

open Polynomial Real MeasureTheory Set

namespace TauCeti

/-- The case of a real-valued function continuous on `ℝ` of
`ContinuousOn.hasSum_chebyshevCoeff_of_summable_norm`, by Fourier series. -/
private theorem hasSum_chebyshevCoeff_real {f : ℝ → ℝ} (hf : Continuous f)
    (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) (θ : ℝ) :
    HasSum (fun k : ℕ ↦ Real.cos (k * θ) * chebyshevCoeff f k) (f (Real.cos θ)) := by
  let g (t : ℝ) : ℂ := f (Real.cos t)
  let c := AddCircle.fourierCoeffOn Real.two_pi_pos g
  have hg : Continuous g := by fun_prop
  have hc (n : ℤ) : c n =
      ((π⁻¹ * ∫ t in (0 : ℝ)..π, Real.cos (n * t) * f (Real.cos t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    simp only [Complex.ofReal_mul, ← Complex.real_smul]
    exact IntervalIntegrable.fourierCoeffOn_comp_cos (g := fun x ↦ (f x : ℂ))
      (hg.intervalIntegrable _ _) n
  have h₀ : c 0 = chebyshevCoeff f 0 := by
    simp [hc, chebyshevCoeff_zero]
  have hcoe {k : ℕ} (hk : k ≠ 0) : c k = (2⁻¹ * chebyshevCoeff f k : ℝ) ∧
      c (-k) = (2⁻¹ * chebyshevCoeff f k : ℝ) := by
    rw [hc, hc, chebyshevCoeff_of_ne_zero f hk]
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, smul_eq_mul, and_self]
    congr 1
    ring
  have hsum : Summable fun n ↦ ‖c n‖ := by
    have hle (k : ℕ) : ‖c k‖ ≤ ‖chebyshevCoeff f k‖ ∧ ‖c (-k)‖ ≤ ‖chebyshevCoeff f k‖ := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp [h₀]
      · rw [(hcoe hk).1, (hcoe hk).2, Complex.norm_real, norm_mul, and_self]
        exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    exact .of_nat_of_neg (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ (hle k).1) hs)
      (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ (hle k).2) hs)
  have hp : Function.Periodic g (2 * π - 0) := by
    intro t
    simp [g]
  unfold c at h₀ hcoe
  have hF := hp.hasSum_fourier_smul_fourierCoeffOn Real.two_pi_pos hg.continuousOn hsum θ
  have h := hF.nat_add_neg.sub (hasSum_ite_eq (0 : ℕ) ((chebyshevCoeff f 0 : ℝ) : ℂ))
  rw [← Complex.hasSum_ofReal]
  convert h using 1
  · funext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [h₀]
    · rw [(hcoe hk).1, (hcoe hk).2, ← add_smul, sub_zero, fourier_add_fourier_neg_two_pi]
      simp only [hk, ite_false, sub_zero, smul_eq_mul, Int.cast_natCast]
      push_cast
      ring
  · simp [h₀, g]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E] {f : ℝ → E}

/-- **Convergence of absolutely convergent Chebyshev series.** If `f` is continuous on `[-1, 1]` and
its Chebyshev coefficients `a_k` are absolutely summable, then `∑ a_k T_k(x) = f x` for every
`x ∈ [-1, 1]`. -/
theorem _root_.ContinuousOn.hasSum_chebyshevCoeff_of_summable_norm
    (hf : ContinuousOn f (Icc (-1) 1))
    (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    HasSum (fun k : ℕ ↦ (Chebyshev.T ℝ k).eval x • chebyshevCoeff f k) (f x) := by
  have hsum : Summable fun k : ℕ ↦ (Chebyshev.T ℝ k).eval x • chebyshevCoeff f k := by
    refine .of_norm_bounded hs fun k ↦ ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx))
  -- `g` is a continuous extension of the restriction of `f` to `[-1, 1]`.
  let g : ℝ → E := IccExtend (neg_le_self zero_le_one) ((Icc (-1 : ℝ) 1).domRestrict f)
  have hg : Continuous g := hf.domRestrict.Icc_extend'
  have hgf : EqOn g f (Icc (-1) 1) := fun y hy ↦ IccExtend_of_mem _ _ hy
  convert hsum.hasSum using 1
  -- Compare the values of every continuous linear functional.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_
  have hφ (k : ℕ) : chebyshevCoeff (fun y ↦ φ (g y)) k = φ (chebyshevCoeff f k) := by
    rw [← φ.map_chebyshevCoeff ((hg.comp Real.continuous_cos).intervalIntegrable _ _),
      chebyshevCoeff_congr hgf]
  have hφs : Summable fun k ↦ ‖chebyshevCoeff (fun y ↦ φ (g y)) k‖ := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hs.mul_left ‖φ‖)
    rw [hφ]
    exact φ.le_opNorm _
  have h := hasSum_chebyshevCoeff_real (f := fun y ↦ φ (g y)) (φ.continuous.comp hg) hφs
    (Real.arccos x)
  simp only [hφ, ← Int.cast_natCast (R := ℝ), ← Chebyshev.T_real_cos, Real.cos_arccos hx.1 hx.2,
    hgf hx] at h
  refine h.unique ?_
  simpa only [map_smul, smul_eq_mul] using φ.hasSum hsum.hasSum

/-- **The error of the Chebyshev projection** (Trefethen, (4.8)): for `f` continuous on `[-1, 1]`
with absolutely summable Chebyshev coefficients `a_k`, `f - f_n = ∑_{k > n} a_k T_k` on
`[-1, 1]`. -/
theorem _root_.ContinuousOn.hasSum_sub_chebyshevProj (hf : ContinuousOn f (Icc (-1) 1))
    (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    HasSum (fun k : ℕ ↦ (Chebyshev.T ℝ (k + (n + 1) : ℕ)).eval x • chebyshevCoeff f (k + (n + 1)))
      (f x - chebyshevProj f n x) := by
  rw [chebyshevProj_def]
  exact (hasSum_nat_add_iff' (n + 1)).2 (hf.hasSum_chebyshevCoeff_of_summable_norm hs hx)

/-- **The error of Chebyshev interpolation** (Trefethen, (4.9)): for `f` continuous on `[-1, 1]`
with absolutely summable Chebyshev coefficients `a_k`, `f - p_n = ∑_{k > n} a_k (T_k - q_k)` on
`[-1, 1]`, where `q_k` is the interpolant of degree `n` of `T_k`. For `n ≠ 0` it is `T_m`,
`m = chebyshevAlias n k` (`TauCeti.chebyshevInterp_T`); for `n = 0` it is the constant `1`. -/
theorem _root_.ContinuousOn.hasSum_sub_chebyshevInterp (hf : ContinuousOn f (Icc (-1) 1))
    (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    HasSum (fun k : ℕ ↦ ((Chebyshev.T ℝ (k + (n + 1) : ℕ)).eval x -
        chebyshevInterp (fun y ↦ (Chebyshev.T ℝ (k + (n + 1) : ℕ)).eval y) n x) •
          chebyshevCoeff f (k + (n + 1)))
      (f x - chebyshevInterp f n x) := by
  -- Interpolation is a finite combination of point values, so it commutes with the series.
  have hI : HasSum (fun k : ℕ ↦
      chebyshevInterp (fun y ↦ (Chebyshev.T ℝ k).eval y) n x • chebyshevCoeff f k)
      (chebyshevInterp f n x) := by
    simp only [chebyshevInterp_def, Finset.sum_smul, smul_eq_mul, mul_smul]
    exact hasSum_sum fun j _ ↦
      (hf.hasSum_chebyshevCoeff_of_summable_norm hs Chebyshev.node_mem_Icc).const_smul _
  have h := (hf.hasSum_chebyshevCoeff_of_summable_norm hs hx).sub hI
  simp only [← sub_smul] at h
  -- The terms of degree at most `n` vanish, since interpolation reproduces `T_k`.
  have h₀ : ∑ k ∈ Finset.range (n + 1), ((Chebyshev.T ℝ k).eval x -
      chebyshevInterp (fun y ↦ (Chebyshev.T ℝ k).eval y) n x) • chebyshevCoeff f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [chebyshevInterp_eval_of_degree_le n, sub_self, zero_smul]
      rw [Chebyshev.degree_T, Int.natAbs_natCast]
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  simpa only [h₀, sub_zero] using (hasSum_nat_add_iff' (n + 1)).2 h

/-- The error of the Chebyshev projection on `[-1, 1]` is at most `∑_{k > n} ‖a_k‖`, for `f`
continuous on `[-1, 1]` with absolutely summable Chebyshev coefficients `a_k`. -/
theorem _root_.ContinuousOn.norm_sub_chebyshevProj_le_tsum (hf : ContinuousOn f (Icc (-1) 1))
    (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖f x - chebyshevProj f n x‖ ≤ ∑' k, ‖chebyshevCoeff f (k + (n + 1))‖ := by
  refine (hf.hasSum_sub_chebyshevProj hs n hx).norm_le_of_bounded
    ((summable_nat_add_iff (n + 1)).2 hs).hasSum fun k ↦ ?_
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx))

/-- The error of Chebyshev interpolation on `[-1, 1]` is at most `2 ∑_{k > n} ‖a_k‖`, for `f`
continuous on `[-1, 1]` with absolutely summable Chebyshev coefficients `a_k`. -/
theorem _root_.ContinuousOn.norm_sub_chebyshevInterp_le_two_mul_tsum
    (hf : ContinuousOn f (Icc (-1) 1))
    (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖f x - chebyshevInterp f n x‖ ≤ 2 * ∑' k, ‖chebyshevCoeff f (k + (n + 1))‖ := by
  refine (hf.hasSum_sub_chebyshevInterp hs n hx).norm_le_of_bounded
    (((summable_nat_add_iff (n + 1)).2 hs).hasSum.mul_left 2) fun k ↦ ?_
  rw [norm_smul]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [Chebyshev.abs_eval_T_real_le_one (k + (n + 1) : ℕ) (abs_le.2 hx),
    abs_chebyshevInterp_T_le_one n (k + (n + 1)) hx]

end TauCeti
