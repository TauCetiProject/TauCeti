/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Convergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev series of Lipschitz functions, and uniqueness of the expansion

A Lipschitz function `f` on `[-1, 1]` with values in a finite-dimensional real normed space has
absolutely summable Chebyshev coefficients `a_k`, so that its Chebyshev series converges to `f` on
`[-1, 1]` and the Chebyshev projections `f_n` converge to `f` uniformly there. In a Banach space the
coefficients are the only absolutely summable ones: if `∑ c_k T_k(x) = f x` on `[-1, 1]` and
`∑ ‖c_k‖ < ∞`, then `c_k = a_k`.

For the summability, `g θ = f (cos θ)` is Lipschitz and `2π`-periodic, and its derivative, which
exists almost everywhere, is bounded. By Parseval's identity for `g'` the Fourier coefficients of
`g`, which are `a_k / 2` for `k ≥ 1`, satisfy `∑ k² |a_k|² < ∞`, and
`2 |a_k| ≤ k² |a_k|² + 1 / k²`. For the uniqueness, the series is integrated term by term against
`cos (kθ)`.

## Main results

* `LipschitzOnWith.summable_norm_chebyshevCoeff`: the Chebyshev coefficients of a Lipschitz
  function are absolutely summable.
* `ContinuousOn.tendstoUniformlyOn_chebyshevProj_of_summable_norm`: uniform convergence of the
  Chebyshev projections of a continuous function with absolutely summable coefficients.
* `TauCeti.hasSum_chebyshevCoeff_of_lipschitzOnWith`: absolute, pointwise and uniform convergence
  of the Chebyshev series of a Lipschitz function.
* `TauCeti.eq_chebyshevCoeff_of_hasSum`: uniqueness of the absolutely summable expansion.
* `TauCeti.eq_chebyshevCoeff_of_forall_hasSum`: uniqueness of an expansion that converges at every
  point of `[-1, 1]`, for values in a finite-dimensional space.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 3.1.
-/

public section

open Filter MeasureTheory Polynomial Real Set
open scoped NNReal Topology

namespace TauCeti

/-- The scalar case of `LipschitzOnWith.summable_norm_chebyshevCoeff`, by Parseval's identity for
the derivative of `θ ↦ f (cos θ)`. -/
private theorem summable_norm_chebyshevCoeff_real {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc (-1) 1)) : Summable fun k ↦ ‖chebyshevCoeff f k‖ := by
  let g (θ : ℝ) : ℂ := f (Real.cos θ)
  have hg : LipschitzWith L g := .of_dist_le_mul fun s t ↦ by
    rw [Complex.dist_of_im_eq (by simp [g])]
    simp only [g, Complex.ofReal_re]
    refine (hf.dist_le_mul _ (Real.cos_mem_Icc s) _ (Real.cos_mem_Icc t)).trans ?_
    gcongr
    simpa using Real.lipschitzWith_cos.dist_le_mul s t
  have hint : IntervalIntegrable (fun θ ↦ (f (Real.cos θ) : ℂ)) volume 0 π :=
    hg.continuous.intervalIntegrable _ _
  -- The Fourier coefficients of `g` at positive frequencies are half the Chebyshev coefficients.
  have hc {k : ℕ} (hk : k ≠ 0) :
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos g k‖ = 2⁻¹ * ‖chebyshevCoeff f k‖ := by
    have h : AddCircle.fourierCoeffOn Real.two_pi_pos g k =
        ((2⁻¹ * chebyshevCoeff f k : ℝ) : ℂ) := by
      rw [IntervalIntegrable.fourierCoeffOn_comp_cos (g := fun x ↦ (f x : ℂ)) hint,
        chebyshevCoeff_of_ne_zero f hk]
      simp only [Complex.real_smul, smul_eq_mul, Int.cast_natCast, ← Complex.ofReal_mul,
        intervalIntegral.integral_ofReal]
      congr 1
      ring
    rw [h, Complex.norm_real, norm_mul]
    norm_num
  -- Parseval's identity for the bounded derivative of `g`.
  have hP := hasSum_sq_frequency_mul_sq_fourierCoeffOn Real.two_pi_pos
    (hg.lipschitzOnWith.absolutelyContinuousOnInterval)
    (hg.ae_differentiableAt_real.mono fun t ht _ ↦ ht.hasDerivAt) (by simp [g])
    (.of_bound (measurable_deriv g).aestronglyMeasurable L
      (.of_forall fun t ↦ norm_deriv_le_of_lipschitz hg))
  have hs := hP.summable.comp_injective Nat.cast_injective
  rw [← summable_nat_add_iff 1]
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((summable_nat_add_iff 1).2 hs).add
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)))
  have hfreq : 2 * π * (((k + 1 : ℕ) : ℤ) : ℝ) / (2 * π - 0) = (k + 1 : ℕ) := by
    rw [sub_zero, Int.cast_natCast]
    field_simp
  rw [Function.comp_apply, hfreq, hc k.succ_ne_zero]
  have h := two_mul_le_add_sq (((k + 1 : ℕ) : ℝ) * (2⁻¹ * ‖chebyshevCoeff f (k + 1)‖))
    (1 / ((k + 1 : ℕ) : ℝ))
  calc ‖chebyshevCoeff f (k + 1)‖
      = 2 * (((k + 1 : ℕ) : ℝ) * (2⁻¹ * ‖chebyshevCoeff f (k + 1)‖)) *
          (1 / ((k + 1 : ℕ) : ℝ)) := by field_simp
    _ ≤ _ := h
    _ = _ := by rw [mul_pow, one_div_pow]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

/-- **The Chebyshev coefficients of a Lipschitz function are absolutely summable**, for functions
on `[-1, 1]` with values in a finite-dimensional real normed space. -/
theorem _root_.LipschitzOnWith.summable_norm_chebyshevCoeff [FiniteDimensional ℝ E] {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc (-1) 1)) : Summable fun k ↦ ‖chebyshevCoeff f k‖ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hint : IntervalIntegrable (fun θ ↦ f (Real.cos θ)) volume 0 π :=
    (hf.continuousOn.comp_continuous Real.continuous_cos Real.cos_mem_Icc).intervalIntegrable _ _
  -- Reduce to the coordinates of `f` in a basis.
  let e := (Module.finBasis ℝ E).equivFunL
  rw [summable_norm_iff, ← e.summable, Pi.summable]
  intro i
  let φ : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (φ := fun _ ↦ ℝ) i).comp (e : E →L[ℝ] _)
  exact (summable_norm_chebyshevCoeff_real (φ.lipschitzWith.comp_lipschitzOnWith hf)).of_norm.congr
    fun k ↦ (φ.map_chebyshevCoeff hint k).symm

/-- **Uniform convergence of the Chebyshev projections**: if `f` is continuous on `[-1, 1]` and its
Chebyshev coefficients are absolutely summable, then `f_n → f` uniformly on `[-1, 1]`. -/
theorem _root_.ContinuousOn.tendstoUniformlyOn_chebyshevProj_of_summable_norm [CompleteSpace E]
    (hf : ContinuousOn f (Icc (-1) 1)) (hs : Summable fun k ↦ ‖chebyshevCoeff f k‖) :
    TendstoUniformlyOn (chebyshevProj f) f atTop (Icc (-1) 1) := by
  have h : Tendsto (fun n ↦ ∑' k, ‖chebyshevCoeff f (k + (n + 1))‖) atTop (𝓝 0) :=
    (tendsto_sum_nat_add fun k ↦ ‖chebyshevCoeff f k‖).comp (tendsto_add_atTop_nat 1)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [h.eventually_lt_const hε] with n hn x hx
  rw [dist_eq_norm]
  exact (hf.norm_sub_chebyshevProj_le_tsum hs n hx).trans_lt hn

/-- **Convergence of the Chebyshev series of a Lipschitz function.** Let `f` be Lipschitz on
`[-1, 1]` with values in a finite-dimensional real normed space. Its Chebyshev coefficients `a_k`
are absolutely summable, `∑ a_k T_k(x) = f x` for every `x ∈ [-1, 1]`, and the Chebyshev
projections converge to `f` uniformly on `[-1, 1]`. -/
theorem hasSum_chebyshevCoeff_of_lipschitzOnWith [FiniteDimensional ℝ E] {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc (-1) 1)) :
    Summable (fun k ↦ ‖chebyshevCoeff f k‖) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1,
        HasSum (fun k : ℕ ↦ (Chebyshev.T ℝ k).eval x • chebyshevCoeff f k) (f x)) ∧
      TendstoUniformlyOn (chebyshevProj f) f atTop (Icc (-1) 1) :=
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hs := hf.summable_norm_chebyshevCoeff
  ⟨hs, fun _ hx ↦ hf.continuousOn.hasSum_chebyshevCoeff_of_summable_norm hs hx,
    hf.continuousOn.tendstoUniformlyOn_chebyshevProj_of_summable_norm hs⟩

/-- **Uniqueness of the Chebyshev expansion** among the absolutely summable ones: if
`∑ ‖c_k‖ < ∞` and `∑ c_k T_k(x) = f x` for almost every `x ∈ [-1, 1]`, then every `c_k` is the
Chebyshev coefficient of `f`. See `TauCeti.eq_chebyshevCoeff_of_forall_hasSum` for a series that
converges at every point. -/
theorem eq_chebyshevCoeff_of_hasSum [CompleteSpace E] {c : ℕ → E} (hc : Summable fun k ↦ ‖c k‖)
    (hfc : ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1),
      HasSum (fun k : ℕ ↦ (Chebyshev.T ℝ k).eval x • c k) (f x)) (k : ℕ) :
    c k = chebyshevCoeff f k := by
  -- Replace `f` by the sum of the series, which it equals almost everywhere.
  rw [chebyshevCoeff_congr_ae (g := fun x ↦ ∑' m : ℕ, (Chebyshev.T ℝ m).eval x • c m)
    (hfc.mono fun x hx ↦ hx.tsum_eq.symm)]
  have hT (m : ℕ) (θ : ℝ) : ‖(Chebyshev.T ℝ m).eval (Real.cos θ) • c m‖ ≤ ‖c m‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Chebyshev.abs_eval_T_real_le_one _ (Real.abs_cos_le_one θ))
  -- Integrate term by term against `cos (kθ)`.
  have hI := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := π)
    (μ := volume) (fun m _ ↦ ‖c m‖)
    (F := fun (m : ℕ) θ ↦ Real.cos (k * θ) • (Chebyshev.T ℝ m).eval (Real.cos θ) • c m)
    (f := fun θ ↦ Real.cos (k * θ) • ∑' m : ℕ, (Chebyshev.T ℝ m).eval (Real.cos θ) • c m)
    (fun m ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun m ↦ .of_forall fun θ _ ↦ by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hT m θ))
    (.of_forall fun _ _ ↦ hc) intervalIntegrable_const
    (.of_forall fun θ _ ↦ (Summable.of_norm_bounded hc fun m ↦ hT m θ).hasSum.const_smul _)
  have h := hI.const_smul ((if k = 0 then 1 else 2) / π)
  rw [chebyshevCoeff_def]
  refine HasSum.unique ?_ h
  -- By orthogonality only the term of index `k` is not zero.
  convert hasSum_ite_eq k (c k) using 1
  funext m
  have hm := chebyshevCoeff_T m k
  rw [chebyshevCoeff_def, smul_eq_mul] at hm
  simp only [← smul_assoc, intervalIntegral.integral_smul_const]
  rw [smul_eq_mul, hm]
  rcases eq_or_ne k m with rfl | hkm
  · simp
  · simp [hkm, hkm.symm]

/-- **Uniqueness of the Chebyshev expansion** in a finite-dimensional real normed space: if the
series `∑ c_k T_k(x)` converges unconditionally to `f x` for every `x ∈ [-1, 1]`, then every `c_k`
is the Chebyshev coefficient of `f`. The convergence at `x = 1` says that `∑ ‖c_k‖ < ∞`. -/
theorem eq_chebyshevCoeff_of_forall_hasSum [FiniteDimensional ℝ E] {c : ℕ → E}
    (hfc : ∀ x ∈ Icc (-1 : ℝ) 1, HasSum (fun k : ℕ ↦ (Chebyshev.T ℝ k).eval x • c k) (f x))
    (k : ℕ) : c k = chebyshevCoeff f k := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hc : Summable c := by simpa using (hfc 1 (by simp)).summable
  exact eq_chebyshevCoeff_of_hasSum (summable_norm_iff.2 hc)
    (ae_restrict_of_forall_mem measurableSet_Icc hfc) k

end TauCeti
