/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ExtremaInterpolation
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
public import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Normed.Module.BoundedCoefficients
import TauCeti.Analysis.Fourier.Monomial
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Convergence and uniqueness of Chebyshev series

Let `f` be continuous on `[-1, 1]` with values in a real Banach space, with absolutely summable
Chebyshev coefficients `a_k`. Then the Chebyshev series `∑ a_k T_k` converges to `f` on `[-1, 1]`,
and the errors of the Chebyshev projection `f_n` and of the interpolant `p_n` in the Chebyshev
points `cos (jπ/n)` are given by the coefficients of degree greater than `n`:

`f - f_n = ∑_{k > n} a_k T_k` and `f - p_n = ∑_{k > n} a_k (T_k - q_k)`,

where `q_k` is the interpolant of `T_k`. For `n > 0` it is `T_m` with `m = chebyshevAlias n k`,
and for `n = 0` it is the constant `1`. Since both have norm at most `1` on `[-1, 1]`, the errors
are at most `∑_{k > n} ‖a_k‖` and `2 ∑_{k > n} ‖a_k‖`.

Unconditional summability of the coefficients already gives uniform convergence on the interval.
Orthogonality then recovers each coefficient even when the expansion holds only almost everywhere.

## Main results

* `Summable.tendstoUniformlyOn_chebyshevSeries`: uniform convergence for summable coefficients.
* `ContinuousOn.tendstoUniformlyOn_chebyshevProj_of_summable`: uniform convergence to the function.
* `Summable.eq_chebyshevCoeff_of_hasSum`, `TauCeti.eq_chebyshevCoeff_of_forall_hasSum`: uniqueness
  for almost everywhere and everywhere expansions.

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

open Filter Polynomial Real MeasureTheory Set

namespace TauCeti

/-- At each pair of nonzero frequencies the Fourier coefficients of the cosine composition
are half the corresponding Chebyshev coefficient. -/
theorem _root_.IntervalIntegrable.fourierCoeffOn_eq_half_chebyshevCoeff {f : ℝ → ℝ}
    (hg : IntervalIntegrable (fun θ ↦ (f (Real.cos θ) : ℂ)) volume 0 π) {k : ℕ} (hk : k ≠ 0) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ (f (Real.cos θ) : ℂ)) k =
        (2⁻¹ * chebyshevCoeff f k : ℝ) ∧
      AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ (f (Real.cos θ) : ℂ)) (-k) =
        (2⁻¹ * chebyshevCoeff f k : ℝ) := by
  let c := AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ (f (Real.cos θ) : ℂ))
  have hc (n : ℤ) : c n =
      ((π⁻¹ * ∫ t in (0 : ℝ)..π, Real.cos (n * t) * f (Real.cos t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    simp only [Complex.ofReal_mul, ← Complex.real_smul]
    exact IntervalIntegrable.fourierCoeffOn_comp_cos (g := fun x ↦ (f x : ℂ))
      hg n
  change c k = _ ∧ c (-k) = _
  rw [hc, hc, chebyshevCoeff_of_ne_zero f hk]
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, smul_eq_mul, and_self]
  congr 1
  ring

/-- The case of a real-valued function continuous on `ℝ` of
`ContinuousOn.hasSum_chebyshevCoeff_of_summable_norm`, by Fourier series. -/
private theorem hasSum_chebyshevCoeff_real {f : ℝ → ℝ} (hf : Continuous f)
    (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) (θ : ℝ) :
    HasSum (fun k : ℕ ↦ Real.cos (k * θ) * chebyshevCoeff f k) (f (Real.cos θ)) := by
  let g (t : ℝ) : ℂ := f (Real.cos t)
  let c := AddCircle.fourierCoeffOn Real.two_pi_pos g
  have hg : Continuous g := by fun_prop
  have hint : IntervalIntegrable (fun θ ↦ (f (Real.cos θ) : ℂ)) volume 0 π :=
    hg.intervalIntegrable _ _
  have h₀ : c 0 = chebyshevCoeff f 0 := by
    rw [show c 0 = _ from IntervalIntegrable.fourierCoeffOn_comp_cos
      (g := fun x ↦ (f x : ℂ)) hint 0]
    simp [chebyshevCoeff_zero, Complex.real_smul, intervalIntegral.integral_ofReal]
  have hcoe {k : ℕ} (hk : k ≠ 0) : c k = (2⁻¹ * chebyshevCoeff f k : ℝ) ∧
      c (-k) = (2⁻¹ * chebyshevCoeff f k : ℝ) :=
    hint.fourierCoeffOn_eq_half_chebyshevCoeff hk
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

/-- A Chebyshev series with unconditionally summable coefficients converges uniformly on
`[-1, 1]`, even with partial sums indexed by arbitrary finite sets. -/
theorem _root_.Summable.tendstoUniformlyOn_chebyshevSeries {c : ℕ → E} (hc : Summable c) :
    TendstoUniformlyOn (fun s : Finset ℕ ↦ fun x ↦ ∑ m ∈ s, (Chebyshev.T ℝ m).eval x • c m)
      (fun x ↦ ∑' m : ℕ, (Chebyshev.T ℝ m).eval x • c m) atTop (Icc (-1) 1) := by
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ fun x hx ↦
    (hc.smul_of_norm_bounded (a := fun m ↦ (Chebyshev.T ℝ m).eval x) fun m ↦
      show ‖_‖ ≤ (1 : ℝ) from Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx)).hasSum
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hc (ε / 10) (by positivity)
  have hdist {t : Finset ℕ} (ht : s ⊆ t) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
      dist (∑ m ∈ t, (Chebyshev.T ℝ m).eval x • c m)
        (∑ m ∈ s, (Chebyshev.T ℝ m).eval x • c m) < ε / 2 := by
    rw [dist_eq_norm, ← Finset.sum_sdiff ht, add_sub_cancel_right]
    refine (norm_sum_smul_le_four_mul (fun u hu ↦
      (hs u (Finset.sdiff_disjoint.mono_left hu)).le) zero_le_one
      (fun m _ ↦ Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx))).trans_lt ?_
    linarith
  refine ⟨s, fun t ht u hu x hx ↦ ?_⟩
  calc _ ≤ _ := dist_triangle_right _ _ (∑ m ∈ s, (Chebyshev.T ℝ m).eval x • c m)
    _ < ε / 2 + ε / 2 := add_lt_add (hdist ht hx) (hdist hu hx)
    _ = ε := add_halves ε

/-- The projections of a continuous function with unconditionally summable Chebyshev
coefficients converge uniformly to the function on `[-1, 1]`. -/
theorem _root_.ContinuousOn.tendstoUniformlyOn_chebyshevProj_of_summable
    (hf : ContinuousOn f (Icc (-1) 1)) (hs : Summable (chebyshevCoeff f)) :
    TendstoUniformlyOn (chebyshevProj f) f atTop (Icc (-1) 1) := by
  rw [show chebyshevProj f = _ from funext fun n ↦ funext (chebyshevProj_def f n)]
  refine (hs.tendstoUniformlyOn_chebyshevSeries.seq_tendstoUniformlyOn
    (fun n ↦ Finset.range (n + 1))
    (tendsto_finset_range.comp (tendsto_add_atTop_nat 1))).congr_right fun x hx ↦ ?_
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_
  have hint := (hf.comp_continuous Real.continuous_cos Real.cos_mem_Icc).intervalIntegrable
    (μ := volume) 0 π
  have hφ : Summable (chebyshevCoeff (fun y ↦ φ (f y))) :=
    (φ.summable hs).congr fun k ↦ φ.map_chebyshevCoeff hint k
  have h := (φ.continuous.comp_continuousOn hf).hasSum_chebyshevCoeff_of_summable_norm
    (summable_norm_iff.2 hφ) hx
  have ht := φ.hasSum (hs.smul_of_norm_bounded (a := fun m ↦ (Chebyshev.T ℝ m).eval x)
    (M := 1) fun _ ↦ Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx)).hasSum
  simp only [map_smul, φ.map_chebyshevCoeff hint] at ht
  exact ht.unique h

/-- An almost everywhere Chebyshev expansion with summable coefficients determines each
coefficient uniquely. -/
theorem _root_.Summable.eq_chebyshevCoeff_of_hasSum {c : ℕ → E} (hc : Summable c)
    (hfc : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),
      HasSum (fun k : ℕ ↦ (Chebyshev.T ℝ k).eval x • c k) (f x)) (k : ℕ) :
    c k = chebyshevCoeff f k := by
  let g (x : ℝ) := ∑' m : ℕ, (Chebyshev.T ℝ m).eval x • c m
  rw [chebyshevCoeff_congr_ae (g := g) (hfc.mono fun x hx ↦ hx.tsum_eq.symm)]
  let p (m : ℕ) (x : ℝ) := (Chebyshev.T ℝ m).eval x • c m
  have hu : TendstoUniformlyOn (fun s : Finset ℕ ↦ ∑ m ∈ s, p m) g atTop (Icc (-1) 1) := by
    simp_rw [show ∀ s : Finset ℕ, (∑ m ∈ s, p m) = fun x ↦ ∑ m ∈ s, p m x from
      fun s ↦ funext fun x ↦ Finset.sum_apply x s p]
    exact hc.tendstoUniformlyOn_chebyshevSeries
  have hcont (s : Finset ℕ) : Continuous (∑ m ∈ s, p m) := by
    simpa only [← Finset.sum_apply] using
      (continuous_finsetSum (f := p) s fun m _ ↦ by unfold p; fun_prop)
  have hg := hu.continuousOn (.of_forall fun s ↦ (hcont s).continuousOn)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨s, hs, hk⟩ := ((Metric.tendstoUniformlyOn_iff.1 hu (ε / 2) (half_pos hε)).and
    (eventually_ge_atTop ({k} : Finset ℕ))).exists
  -- Orthogonality recovers the coefficient from any finite sum containing index k.
  have hcoeff : chebyshevCoeff (∑ m ∈ s, p m) k = c k := by
    rw [chebyshevCoeff_finsetSum _ _ (fun m _ ↦
      (by unfold p; fun_prop : Continuous _).intervalIntegrable _ _)]
    have hp (m : ℕ) : chebyshevCoeff (p m) k = (if k = m then (1 : ℝ) else 0) • c m := by
      rw [← chebyshevCoeff_T, chebyshevCoeff_def, chebyshevCoeff_def]
      simp only [p, ← smul_assoc, intervalIntegral.integral_smul_const]
    simp [hp, ite_smul, Finset.singleton_subset_iff.1 hk]
  -- Uniform approximation controls the coefficient of the remainder.
  have h := norm_chebyshevCoeff_le (f := g - ∑ m ∈ s, p m)
    (fun x hx ↦ by simpa only [Pi.sub_apply, dist_eq_norm] using (hs x hx).le) k
  rw [chebyshevCoeff_sub _ ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
    (hg.comp_continuous Real.continuous_cos Real.cos_mem_Icc) |>.intervalIntegrable _ _)
    ((by have := hcont s; fun_prop : Continuous _).intervalIntegrable _ _), hcoeff] at h
  rw [dist_comm, dist_eq_norm]
  exact h.trans (by split <;> linarith)

/-- A Chebyshev expansion converging unconditionally at every point of `[-1, 1]` is unique.
Convergence at `1` supplies summability of the coefficients. -/
theorem eq_chebyshevCoeff_of_forall_hasSum {c : ℕ → E}
    (hfc : ∀ x ∈ Icc (-1 : ℝ) 1, HasSum (fun k : ℕ ↦ (Chebyshev.T ℝ k).eval x • c k) (f x))
    (k : ℕ) : c k = chebyshevCoeff f k := by
  have hc : Summable c := by simpa using (hfc 1 (by simp)).summable
  exact hc.eq_chebyshevCoeff_of_hasSum (ae_restrict_of_forall_mem measurableSet_Icc hfc) k

end TauCeti
