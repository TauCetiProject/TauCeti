/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.AbsMax
import TauCeti.Analysis.Fourier.AddCircle.VectorValued
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.Topology.Circle.AddCircle

/-!
# Approximation by positive trigonometric polynomials

A trigonometric polynomial on `AddCircle T` is written `x ↦ ∑ n ∈ s, a n * fourier n x` with
complex coefficients `a`; its real part is a real trigonometric polynomial. This file records
five approximation statements for such real parts.

* `ContinuousMap.exists_abs_re_sum_fourier_sub_lt`: every real continuous function is a uniform
  limit of real parts of trigonometric polynomials. This is the real form of
  `ContinuousMap.exists_finsupp_forall_norm_sub_sum_fourier_smul_lt`.
* `ContinuousMap.exists_abs_re_polynomial_eval_sub_lt`: the same with real parts of polynomials
  `Q z` in the circle variable `z = toCircle x`. Such a real part is the boundary value of a
  harmonic function on the disc, and of the logarithm of the modulus of `exp Q`.
* `ContinuousMap.exists_re_polynomial_eval_pos_abs_sub_lt` approximates nonnegative data by
  real parts of polynomials that have positive real part throughout the closed unit disc.
* `ContinuousOn.exists_le_exp_re_polynomial_eval_le`: nonnegative continuous data on the unit
  circle can be approximated uniformly from above by moduli of exponentials of polynomials.
* `MeasureTheory.MemLp.exists_pos_re_sum_fourier_eLpNorm_sub_lt`: for `p < ∞`, every almost
  everywhere nonnegative function in `Lᵖ` of a finite measure is an `Lᵖ` limit of everywhere
  strictly positive real trigonometric polynomials.

The last statement supplies the approximation needed to extend inequalities from strictly
positive smooth data to nonnegative `Lᵖ` data, when the inequalities are stable under the relevant
limits. One application is hypercontractivity obtained from a logarithmic Sobolev inequality.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public section

open MeasureTheory
open scoped ComplexConjugate ENNReal Polynomial

variable {T : ℝ} [Fact (0 < T)]

namespace ContinuousMap

/-- Every real continuous function on `AddCircle T` is uniformly approximated by real parts of
trigonometric polynomials. -/
theorem exists_abs_re_sum_fourier_sub_lt (g : C(AddCircle T, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (a : ℤ → ℂ),
      ∀ x, |(∑ n ∈ s, a n * AddCircle.fourier n x).re - g x| < ε := by
  obtain ⟨p, hp⟩ := exists_finsupp_forall_norm_sub_sum_fourier_smul_lt
    (⟨fun x ↦ (g x : ℂ), by fun_prop⟩ : C(AddCircle T, ℂ)) hε
  refine ⟨p.support, p, fun x ↦ ?_⟩
  have h := (Complex.abs_re_le_norm _).trans_lt (hp x)
  rw [abs_sub_comm]
  simpa only [Finsupp.sum, ContinuousMap.coe_mk, Complex.sub_re, Complex.ofReal_re, smul_eq_mul,
    mul_comm] using h

/-- Every real continuous function on `AddCircle T` is uniformly approximated by real parts of
polynomials in the variable `z = toCircle x` of the unit circle. -/
theorem exists_abs_re_polynomial_eval_sub_lt (g : C(AddCircle T, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℂ[X], ∀ x, |(Q.eval (AddCircle.toCircle x : ℂ)).re - g x| < ε := by
  obtain ⟨s, a, h⟩ := g.exists_abs_re_sum_fourier_sub_lt hε
  -- On the circle, `a z⁻ⁿ` and `conj a zⁿ` have the same real part.
  refine ⟨∑ n ∈ s, .C (if 0 ≤ n then a n else conj (a n)) * .X ^ n.natAbs, fun x ↦ ?_⟩
  convert h x using 3
  simp only [Polynomial.eval_finsetSum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    simp [AddCircle.fourier_apply, AddCircle.toCircle_nsmul]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    rw [ite_eq_right (by omega), AddCircle.fourier_neg, ← Complex.conj_re (a _ * _)]
    simp [AddCircle.fourier_apply, AddCircle.toCircle_nsmul]

open Metric Real in
/-- A nonnegative continuous function on the circle is a uniform limit of real parts of
polynomials with positive real part on the closed unit disc. -/
theorem exists_re_polynomial_eval_pos_abs_sub_lt (h : C(AddCircle T, ℝ))
    (hh : ∀ t, 0 ≤ h t) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℂ[X], (∀ z ∈ closedBall (0 : ℂ) 1, 0 < (G.eval z).re) ∧
      ∀ t, |(G.eval (AddCircle.toCircle t : ℂ)).re - h t| < ε := by
  obtain ⟨G, hG⟩ := (h + ContinuousMap.const _ (ε / 2)).exists_abs_re_polynomial_eval_sub_lt
    (ε := ε / 4) (by positivity)
  have hbound (t : AddCircle T) := abs_lt.mp (hG t)
  simp only [add_apply, ContinuousMap.const_apply] at hbound
  refine ⟨G, fun z hz ↦ lt_of_lt_of_le (by positivity : 0 < ε / 4) ?_,
    fun t ↦ abs_lt.mpr (by constructor <;> linarith [hbound t])⟩
  -- The lower bound on the boundary extends to the disc by the maximum principle.
  have hmax := Complex.norm_le_re_of_forall_mem_frontier_norm_le_re (isBounded_ball (x := (0 : ℂ)))
    (diffContOnCl_const (c := ((ε / 4 : ℝ) : ℂ))) G.differentiable.diffContOnCl
    (fun w hw ↦ ?_) (by rwa [closure_ball _ one_ne_zero])
  · rwa [Complex.norm_real, norm_of_nonneg (by positivity : 0 ≤ ε / 4)] at hmax
  · rw [frontier_ball _ one_ne_zero] at hw
    rw [Complex.norm_real, norm_of_nonneg (by positivity : 0 ≤ ε / 4)]
    obtain ⟨t, ht⟩ := AddCircle.surjective_toCircle (Fact.out : 0 < T).ne' ⟨w, hw⟩
    have hwt := hbound t
    rw [ht] at hwt
    linarith [hh t]

end ContinuousMap

open Metric Real in
/-- A nonnegative continuous function on the unit circle is dominated, up to an arbitrarily small
error, by the modulus `|exp Q|` of the exponential of a polynomial. -/
theorem ContinuousOn.exists_le_exp_re_polynomial_eval_le {F : ℂ → ℝ}
    (hF : ContinuousOn F (sphere 0 1))
    (hF0 : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ F z) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℂ[X], ∀ z ∈ sphere (0 : ℂ) 1,
      F z ≤ exp (Q.eval z).re ∧ exp (Q.eval z).re ≤ F z + ε := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hmem (x : AddCircle (2 * π)) : (AddCircle.toCircle x : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hF
  have hM0 : 0 < max M 1 := by positivity
  -- The room for the approximation: `F e^η ≤ F + ε`.
  set η := Real.log (1 + ε / max M 1)
  have hη : 0 < η := log_pos (lt_add_of_pos_right 1 (by positivity))
  have hexpη : Real.exp η = 1 + ε / max M 1 := exp_log (by positivity)
  let g : C(AddCircle (2 * π), ℝ) :=
    ⟨fun x ↦ Real.log (F (AddCircle.toCircle x) + ε) - η / 2, by
      have hc : Continuous fun x : AddCircle (2 * π) ↦ F (AddCircle.toCircle x) :=
        hF.comp_continuous (by fun_prop) hmem
      exact ((hc.add_const ε).log fun x ↦ by linarith [hF0 _ (hmem x)]).sub continuous_const⟩
  obtain ⟨Q, hQ⟩ := g.exists_abs_re_polynomial_eval_sub_lt (ε := η / 2) (by positivity)
  refine ⟨Q, fun z hz ↦ ?_⟩
  have hzx := AddCircle.toCircle_arg_of_mem_sphere hz
  have hpos : 0 < F z + ε := by linarith [hF0 z hz]
  have hQz := abs_lt.1 (hQ (Complex.arg z : AddCircle (2 * π)))
  simp only [hzx, g, ContinuousMap.coe_mk] at hQz
  constructor
  · rw [← mul_le_mul_iff_of_pos_right (exp_pos η), ← exp_add]
    calc F z * Real.exp η ≤ F z + ε := by
          have : F z ≤ max M 1 :=
            (Real.le_norm_self _).trans ((hM z hz).trans (le_max_left _ _))
          rw [hexpη, mul_add, mul_one, mul_div_left_comm]
          gcongr
          exact mul_le_of_le_one_right hε.le ((div_le_one hM0).2 this)
      _ = Real.exp (Real.log (F z + ε)) := (exp_log hpos).symm
      _ ≤ _ := by gcongr; linarith
  · rw [← le_log_iff_exp_le hpos]
    linarith

namespace MeasureTheory.MemLp

/-- For `p < ∞`, every almost everywhere nonnegative function in `Lᵖ` of a finite measure on
`AddCircle T` is approximated in `Lᵖ` by real parts of trigonometric polynomials which are
strictly positive at every point. -/
theorem exists_pos_re_sum_fourier_eLpNorm_sub_lt {μ : Measure (AddCircle T)}
    [IsFiniteMeasure μ] {f : AddCircle T → ℝ} {p : ℝ≥0∞}
    (hp : p ≠ ∞) (hf : MemLp f p μ)
    (hf0 : 0 ≤ᵐ[μ] f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (s : Finset ℤ) (a : ℤ → ℂ),
      (∀ x : AddCircle T, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re) ∧
      eLpNorm (f - fun x ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re) p
        μ < ε := by
  obtain ⟨η, hη, hηε⟩ := exists_Lp_half ℝ μ p hε
  -- A nonnegative continuous approximation `g` of `f`.
  obtain ⟨g₀, hg₀, -⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le hp hη.ne'
  let g : C(AddCircle T, ℝ) := ⟨fun x ↦ max (g₀ x) 0, by fun_prop⟩
  have hg_apply (x : AddCircle T) : g x = max (g₀ x) 0 := rfl
  have hfg : eLpNorm (f - ⇑g) p μ ≤ η := by
    refine (eLpNorm_mono_ae (hf.aestronglyMeasurable.sub g.continuous.aestronglyMeasurable)
      ?_).trans hg₀
    filter_upwards [hf0] with x hx
    have h := abs_max_sub_max_le_abs (f x) (g₀ x) 0
    rw [Pi.zero_apply] at hx
    rw [max_eq_left hx] at h
    simpa [hg_apply, Real.norm_eq_abs] using h
  -- A strictly positive trigonometric polynomial within `δ` of `g` at every point, where `δ` is
  -- small enough that `δ * μ univ ^ p.toReal⁻¹ < η`.
  obtain ⟨δ, hδ, hδη⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (measure_ne_top μ Set.univ)) hη.ne'
  obtain ⟨s, a, hsa⟩ :=
    (g + ContinuousMap.const _ ((δ : ℝ) / 2)).exists_abs_re_sum_fourier_sub_lt
      (half_pos (NNReal.coe_pos.mpr hδ))
  have hbd (x : AddCircle T) : g x < (∑ n ∈ s, a n * AddCircle.fourier n x).re ∧
      (∑ n ∈ s, a n * AddCircle.fourier n x).re < g x + δ := by
    have := abs_lt.mp (hsa x)
    simp only [add_apply, ContinuousMap.const_apply] at this
    constructor <;> linarith
  refine ⟨s, a, fun x ↦ ((le_max_right (g₀ x) 0).trans_eq (hg_apply x).symm).trans_lt (hbd x).1,
    ?_⟩
  have hgu : eLpNorm (fun x ↦ g x - (∑ n ∈ s, a n * AddCircle.fourier n x).re) p
      μ ≤ η := by
    refine (eLpNorm_le_of_ae_bound (C := (δ : ℝ)) (by fun_prop) (.of_forall fun x ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hbd x]
    · rw [ENNReal.ofReal_coe_nnreal, mul_comm]
      exact hδη.le
  have hsum := hηε _ _ hfg hgu
  rwa [show (f - ⇑g) + (fun x ↦ g x - (∑ n ∈ s, a n * AddCircle.fourier n x).re) =
    f - fun x ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re by ext x; simp] at hsum

end MeasureTheory.MemLp
