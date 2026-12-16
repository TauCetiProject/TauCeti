/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ExtremaInterpolation
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Absolutely convergent Chebyshev series

Let `f` be continuous on `[-1, 1]` with values in a real Banach space, with absolutely summable
Chebyshev coefficients `a_k`. Then the Chebyshev series `∑ a_k T_k` converges to `f` on `[-1, 1]`,
and the errors of the Chebyshev projection `f_n` and of the interpolant `p_n` in the Chebyshev
points `cos (jπ/n)` are given by the coefficients of degree greater than `n`:

`f - f_n = ∑_{k > n} a_k T_k` and `f - p_n = ∑_{k > n} a_k (T_k - T_m)`,

where `T_m`, `m = chebyshevAlias n k`, is the interpolant of `T_k`. As `|T_k| ≤ 1` on `[-1, 1]`, the
errors are at most `∑_{k > n} ‖a_k‖` and `2 ∑_{k > n} ‖a_k‖`.

## Main results

* `TauCeti.hasSum_chebyshevCoeff_of_summable_norm`: the series converges to `f` on `[-1, 1]`.
* `TauCeti.chebyshevInterp_T`: the interpolant of `T_k` is `T_m`, `m = chebyshevAlias n k`.
* `TauCeti.hasSum_sub_chebyshevProj`, `TauCeti.hasSum_sub_chebyshevInterp`: the two error
  expansions.
* `TauCeti.norm_sub_chebyshevProj_le_tsum`, `TauCeti.norm_sub_chebyshevInterp_le_tsum`: the two
  error bounds.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 3.1,
  Theorem 4.2 and (4.8)-(4.9).
-/

public section

noncomputable section

open Polynomial Real MeasureTheory Set

namespace TauCeti

/-- The circle `ℝ / 2πℤ` has positive length. -/
local instance factTwoPiPosChebyshev : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The Fourier coefficients of `θ ↦ f (cos θ)`, a function on the circle `ℝ / 2πℤ`, are the cosine
integrals of `f` on `[0, π]`. -/
private theorem fourierCoeff_of_eq_comp_cos {f : ℝ → ℝ} (hf : Continuous f)
    {h : AddCircle (2 * π) → ℂ} (hh : ∀ θ : ℝ, h θ = f (Real.cos θ)) (n : ℤ) :
    AddCircle.fourierCoeff h n =
      ((π⁻¹ * ∫ θ in (0 : ℝ)..π, Real.cos (n * θ) * f (Real.cos θ) : ℝ) : ℂ) := by
  set G : ℝ → ℂ := fun θ ↦ Complex.exp (-(n * θ) * Complex.I) * f (Real.cos θ) with hG
  have hGc : Continuous G := by fun_prop
  have hGn : Continuous fun θ ↦ G (-θ) := hGc.comp continuous_neg
  have hint : ∫ θ in (-π)..π, G θ =
      ((2 * ∫ θ in (0 : ℝ)..π, Real.cos (n * θ) * f (Real.cos θ) : ℝ) : ℂ) := by
    have hneg : ∫ θ in (-π)..0, G θ = ∫ θ in (0 : ℝ)..π, G (-θ) := by
      rw [intervalIntegral.integral_comp_neg, neg_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _), hneg,
      ← intervalIntegral.integral_add (hGn.intervalIntegrable _ _) (hGc.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [hG, Real.cos_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_cos, Complex.ofReal_intCast]
    rw [← mul_assoc, Complex.two_cos, ← add_mul]
    ring_nf
  have hcongr (θ : ℝ) : AddCircle.fourier (-n) (θ : AddCircle (2 * π)) • h θ = G θ := by
    rw [AddCircle.fourier_coe_apply, smul_eq_mul, hG, hh]
    congr 2
    push_cast
    field_simp
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-π), show -π + 2 * π = π by ring]
  simp only [hcongr, hint]
  rw [Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- The case of a real-valued function continuous on `ℝ` of
`TauCeti.hasSum_chebyshevCoeff_of_summable_norm`, by Fourier series. -/
private theorem hasSum_chebyshevCoeff_real {f : ℝ → ℝ} (hf : Continuous f)
    (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) (θ : ℝ) :
    HasSum (fun k : ℕ ↦ Real.cos (k * θ) * chebyshevCoeff f k) (f (Real.cos θ)) := by
  -- `h` is the function `θ ↦ f (cos θ)` on the circle, where `cos θ` is the real part of `e^{iθ}`.
  let h : C(AddCircle (2 * π), ℂ) :=
    ⟨fun t ↦ (f (AddCircle.fourier 1 t).re : ℂ), by fun_prop⟩
  have hfour (n : ℤ) (θ : ℝ) :
      AddCircle.fourier n (θ : AddCircle (2 * π)) = Complex.exp ((n * θ : ℝ) * Complex.I) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  have hh (θ : ℝ) : h θ = f (Real.cos θ) := by
    simp only [h, ContinuousMap.coe_mk, hfour, Complex.exp_ofReal_mul_I_re, Int.cast_one, one_mul]
  have h₀ : AddCircle.fourierCoeff h 0 = chebyshevCoeff f 0 := by
    simp [fourierCoeff_of_eq_comp_cos hf hh, chebyshevCoeff_zero]
  have hcoe {k : ℕ} (hk : k ≠ 0) : AddCircle.fourierCoeff h k = (2⁻¹ * chebyshevCoeff f k : ℝ) ∧
      AddCircle.fourierCoeff h (-k) = (2⁻¹ * chebyshevCoeff f k : ℝ) := by
    rw [fourierCoeff_of_eq_comp_cos hf hh, fourierCoeff_of_eq_comp_cos hf hh,
      chebyshevCoeff_of_ne_zero f hk]
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, smul_eq_mul, and_self]
    congr 1
    ring
  have hsum : Summable (AddCircle.fourierCoeff h) := by
    have hle (k : ℕ) : ‖AddCircle.fourierCoeff h k‖ ≤ ‖chebyshevCoeff f k‖ ∧
        ‖AddCircle.fourierCoeff h (-k)‖ ≤ ‖chebyshevCoeff f k‖ := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp [h₀]
      · rw [(hcoe hk).1, (hcoe hk).2, Complex.norm_real, norm_mul, and_self]
        exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    exact .of_nat_of_neg (.of_norm_bounded hs fun k ↦ (hle k).1)
      (.of_norm_bounded hs fun k ↦ (hle k).2)
  -- Add the terms of degrees `k` and `-k` of the Fourier series of `h`.
  have hF := (AddCircle.hasSum_fourier_series_apply_of_summable hsum
    (θ : AddCircle (2 * π))).nat_add_neg
  rw [hh] at hF
  have := hF.sub (hasSum_ite_eq (0 : ℕ) ((chebyshevCoeff f 0 : ℝ) : ℂ))
  rw [← Complex.hasSum_ofReal]
  convert this using 1
  · funext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [h₀]
    · rw [(hcoe hk).1, (hcoe hk).2, hfour, hfour]
      have hc := Complex.two_cos ((k : ℂ) * θ)
      simp only [hk, ite_false, sub_zero, smul_eq_mul]
      push_cast
      rw [← mul_add, mul_comm (2⁻¹ : ℂ), mul_assoc, mul_comm (Complex.cos _)]
      congr 1
      rw [eq_inv_mul_iff_mul_eq₀ two_ne_zero, hc]
      simp only [neg_mul]
  · simp [h₀]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear map sends the Chebyshev coefficients of `f` to those of its composition
with `f`, if `f ∘ cos` is integrable on `[0, π]`. -/
theorem map_chebyshevCoeff [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : E →L[ℝ] F) {f : ℝ → E}
    (hf : IntervalIntegrable (fun θ ↦ f (Real.cos θ)) volume 0 π) (k : ℕ) :
    φ (chebyshevCoeff f k) = chebyshevCoeff (fun x ↦ φ (f x)) k := by
  have hint : IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • f (Real.cos θ)) volume 0 π :=
    hf.continuousOn_smul (by fun_prop)
  simp only [chebyshevCoeff_def, map_smul]
  rw [← φ.intervalIntegral_comp_comm hint]
  simp only [map_smul]

variable [CompleteSpace E] {f : ℝ → E}

/-- **Convergence of absolutely convergent Chebyshev series.** If `f` is continuous on `[-1, 1]` and
its Chebyshev coefficients `a_k` are absolutely summable, then `∑ a_k T_k(x) = f x` for every
`x ∈ [-1, 1]`. -/
theorem hasSum_chebyshevCoeff_of_summable_norm (hf : ContinuousOn f (Icc (-1) 1))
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
    rw [← map_chebyshevCoeff φ ((hg.comp Real.continuous_cos).intervalIntegrable _ _),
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
theorem hasSum_sub_chebyshevProj (hf : ContinuousOn f (Icc (-1) 1))
    (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    HasSum (fun k : ℕ ↦ (Chebyshev.T ℝ (k + (n + 1) : ℕ)).eval x • chebyshevCoeff f (k + (n + 1)))
      (f x - chebyshevProj f n x) := by
  rw [chebyshevProj_def]
  exact (hasSum_nat_add_iff' (n + 1)).2 (hasSum_chebyshevCoeff_of_summable_norm hf hs hx)

/-- **The error of Chebyshev interpolation** (Trefethen, (4.9)): for `f` continuous on `[-1, 1]`
with absolutely summable Chebyshev coefficients `a_k`, `f - p_n = ∑_{k > n} a_k (T_k - q_k)` on
`[-1, 1]`, where `q_k` is the interpolant of degree `n` of `T_k`. For `n ≠ 0` it is `T_m`,
`m = chebyshevAlias n k` (`TauCeti.chebyshevInterp_T`); for `n = 0` it is the constant `1`. -/
theorem hasSum_sub_chebyshevInterp (hf : ContinuousOn f (Icc (-1) 1))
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
      (hasSum_chebyshevCoeff_of_summable_norm hf hs Chebyshev.node_mem_Icc).const_smul _
  have h := (hasSum_chebyshevCoeff_of_summable_norm hf hs hx).sub hI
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
theorem norm_sub_chebyshevProj_le_tsum (hf : ContinuousOn f (Icc (-1) 1))
    (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖f x - chebyshevProj f n x‖ ≤ ∑' k, ‖chebyshevCoeff f (k + (n + 1))‖ := by
  refine (hasSum_sub_chebyshevProj hf hs n hx).norm_le_of_bounded
    ((summable_nat_add_iff (n + 1)).2 hs).hasSum fun k ↦ ?_
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx))

/-- The error of Chebyshev interpolation on `[-1, 1]` is at most `2 ∑_{k > n} ‖a_k‖`, for `f`
continuous on `[-1, 1]` with absolutely summable Chebyshev coefficients `a_k`. -/
theorem norm_sub_chebyshevInterp_le_tsum (hf : ContinuousOn f (Icc (-1) 1))
    (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖f x - chebyshevInterp f n x‖ ≤ 2 * ∑' k, ‖chebyshevCoeff f (k + (n + 1))‖ := by
  refine (hasSum_sub_chebyshevInterp hf hs n hx).norm_le_of_bounded
    (((summable_nat_add_iff (n + 1)).2 hs).hasSum.mul_left 2) fun k ↦ ?_
  rw [norm_smul]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [Chebyshev.abs_eval_T_real_le_one (k + (n + 1) : ℕ) (abs_le.2 hx),
    abs_chebyshevInterp_T_le_one n (k + (n + 1)) hx]

end TauCeti
