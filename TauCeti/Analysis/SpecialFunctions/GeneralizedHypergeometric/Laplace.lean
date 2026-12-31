/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Growth
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# The Laplace transform of the generalized hypergeometric function

For `0 < Re a₀`, integrating `𝐅(𝐚; 𝐛; z t)` against the Gamma weight `e^{−t} t^{a₀−1}` adds the
upper parameter `a₀` (DLMF 16.5.3):

```text
𝐅(a₀, 𝐚; 𝐛; z) = Γ(a₀)⁻¹ ∫₀^∞ e^{−t} t^{a₀−1} 𝐅(𝐚; 𝐛; z t) dt.
```

When `p = a.card < q = b.card` both sides are entire and the identity holds for every `z`; when
`p = q` the left side is the principal branch of a `ₚ₊₁F_p` function, and the identity holds on the
half-plane `Re z < 1`, which lies in the cut plane `ℂ \ [1, ∞)`.

Inside the disk of convergence and at boundary points where the majorant series converges
absolutely, the identity follows by integrating the series of
`𝐅(𝐚; 𝐛; z t)` term by term, since `∫₀^∞ e^{−t} t^{a₀+n−1} dt = Γ(a₀ + n) = (a₀)ₙ Γ(a₀)`. For
`p < q` that disk is the whole plane. For `p = q` the growth bound
`|𝐅(𝐚; 𝐛; w)| ≤ C (1 + |w|)^K e^{max(Re w, 0)}` dominates the integrand locally uniformly in `z` on
`Re z < 1`, so the right side is holomorphic there, and the identity theorem extends the identity
from the unit disk to the half-plane.

## Main results

* `TauCeti.integrableOn_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi_of_summable` proves
  absolute integrability for `p ≤ q`, `Re a₀ > 0` and `Re w > 0` if the series with extra upper
  parameter `Re a₀` converges absolutely at `z / Re w`, including `‖z‖ = Re w` when `p = q`.
* `TauCeti.hasSum_integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi` sums the integrated
  terms to the Laplace integral under the same hypothesis (DLMF 16.5.3 with complex rate).
  Both results follow the Kummer case of DLMF 13.10.5 in B. Braams, `lean-DLMF`,
  `DLMF/Confluent/Integrals/Laplace.lean` (<https://github.com/bjbraams/lean-DLMF>).
* `TauCeti.integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi`: the Laplace transform of
  Mathlib's series with a complex rate `w`,
  `∫₀^∞ t^{a₀−1} e^{−wt} 𝐅(𝐚; 𝐛; z t) dt = Γ(a₀) w^{−a₀} 𝐅(a₀, 𝐚; 𝐛; z / w)`, for `0 < Re w` and,
  when `p = q`, `‖z‖ < Re w`; `TauCeti.integrableOn_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi`
  is the integrability of its integrand.
* `Complex.regularizedHGFun_cons_eq_laplace`: the Laplace transform for Mathlib's series, inside
  the disk of convergence of `𝐅(a₀, 𝐚; 𝐛; ·)`.
* `Complex.regularizedGeneralizedHypergeometric_eq_laplace`: the Laplace transform DLMF 16.5.3 for
  `𝐅`, for every `z` when `p < q` and for `Re z < 1` when `p = q`.
* `Complex.generalizedHypergeometric_eq_laplace`: the same for `F = Γ(b₁) ⋯ Γ(b_q) 𝐅`.

## References

* D. Duverney, *An Introduction to Hypergeometric Functions*, Birkhäuser, 2024, Exercise 3.17,
  (3.64), for `a₀ = 1`.
* NIST Digital Library of Mathematical Functions, equation 16.5.3, <https://dlmf.nist.gov/16.5.E3>.
-/

public section

noncomputable section

open Set MeasureTheory Filter Topology

namespace Complex

/-- Under the hypotheses of the Laplace transform, `z` lies in the disk of convergence of the series
of `𝐅(x, 𝐚; 𝐛; ·)`, for every `x`: that disk is the plane when `a.card < b.card`, and contains the
unit disk when `a.card = b.card`. -/
private theorem mem_eball_radius_regularizedHGFunSeries_cons {a b : Multiset ℂ}
    (h : a.card ≤ b.card) {z : ℂ} (hz : a.card = b.card → ‖z‖ < 1) (x : ℂ) :
    z ∈ Metric.eball (0 : ℂ) (regularizedHGFunSeries (x ::ₘ a) b).radius := by
  rcases h.lt_or_eq with h | h
  · simp [radius_regularizedHGFunSeries_eq_top (by simpa using h : (x ::ₘ a).card ≤ b.card)]
  · rw [Metric.mem_eball, edist_zero_right]
    exact enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one (by simp [h]) (hz h)

/-- The `n`-th term of the series of `t^{a₀−1} e^{−wt} 𝐅(𝐚; 𝐛; z t)` in powers of `z`. -/
private def laplaceTerm (a₀ : ℂ) (a b : Multiset ℂ) (w z : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  regularizedHGFunCoeff a b n * z ^ n * ((t : ℂ) ^ (a₀ + n - 1) * cexp (-(w * t)))

private theorem hasSum_laplaceTerm (a₀ : ℂ) {a b : Multiset ℂ} (h : a.card ≤ b.card) (w z : ℂ)
    {t : ℝ} (ht : 0 < t) :
    HasSum (fun n => laplaceTerm a₀ a b w z n t)
      ((t : ℂ) ^ (a₀ - 1) * cexp (-(w * t)) * regularizedHGFun a b (z * t)) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  refine ((hasSum_regularizedHGFun h (z * t)).mul_left
    ((t : ℂ) ^ (a₀ - 1) * cexp (-(w * t)))).congr_fun fun n => ?_
  rw [laplaceTerm, show a₀ + n - 1 = a₀ - 1 + n by ring, cpow_add _ _ ht0, cpow_natCast, mul_pow]
  ring

private theorem integrableOn_laplaceTerm {a₀ : ℂ} (ha₀ : 0 < a₀.re) (a b : Multiset ℂ) {w : ℂ}
    (hw : 0 < w.re) (z : ℂ) (n : ℕ) : IntegrableOn (laplaceTerm a₀ a b w z n) (Ioi 0) :=
  (integrableOn_cpow_mul_exp_neg_mul_Ioi
    (by simpa using add_pos_of_pos_of_nonneg ha₀ n.cast_nonneg) hw).const_mul _

private theorem summable_laplace_majorant {a b : Multiset ℂ} (h : a.card ≤ b.card)
    (σ : ℝ) {w z : ℂ} (hw : 0 < w.re) (hz : a.card = b.card → ‖z‖ < w.re) :
    Summable fun n : ℕ => ‖regularizedHGFunCoeff ((σ : ℂ) ::ₘ a) b n * (z / w.re) ^ n‖ := by
  refine summable_norm_regularizedHGFun_of_mem_eball
    (mem_eball_radius_regularizedHGFunSeries_cons h (fun h' => ?_) σ)
  rw [norm_div, norm_real, Real.norm_of_nonneg hw.le, div_lt_one hw]
  exact hz h'

/-- With `cₙ` the coefficients of `𝐅(𝐚; 𝐛; ·)` and `σ = Re a₀`, the integral of the norm of the
`n`-th term is `‖cₙ‖ ‖z‖ⁿ (Re w)^{−σ−n} Γ(σ + n)`, the `n`-th term of `(Re w)^{−σ} Γ(σ)` times the
series of norms of the terms of `𝐅(σ, 𝐚; 𝐛; z / Re w)`. -/
private theorem summable_integral_norm_laplaceTerm {a₀ : ℂ} {a b : Multiset ℂ}
    (ha₀ : 0 < a₀.re) {w z : ℂ} (hw : 0 < w.re)
    (hz : Summable fun n : ℕ =>
      ‖regularizedHGFunCoeff ((a₀.re : ℂ) ::ₘ a) b n * (z / w.re) ^ n‖) :
    Summable fun n => ∫ t in Ioi (0 : ℝ), ‖laplaceTerm a₀ a b w z n t‖ := by
  set σ := a₀.re
  have hs (n : ℕ) : 0 < (a₀ + n).re := by
    simpa using add_pos_of_pos_of_nonneg ha₀ n.cast_nonneg
  refine (hz.mul_left ((1 / w.re) ^ σ * Real.Gamma σ)).congr fun n => ?_
  simp only [laplaceTerm, norm_mul (regularizedHGFunCoeff a b n * z ^ n), integral_const_mul]
  rw [TauCeti.integral_norm_cpow_mul_exp_neg_mul_Ioi (hs n) hw, add_re, natCast_re,
    Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul
      (fun m => by linarith [m.cast_nonneg (α := ℝ)]),
    regularizedHGFunCoeff_cons_left, Real.rpow_add (by positivity), Real.rpow_natCast]
  simp only [norm_mul, norm_pow, ← ascPochhammer_eval_ofReal, norm_real,
    Real.norm_of_nonneg (ascPochhammer_pos n σ ha₀).le, norm_div,
    Real.norm_of_nonneg hw.le]
  ring

end Complex

namespace TauCeti

open Complex

/-- For `Re a₀ > 0` and `Re w > 0`, absolute convergence of the series with extra upper
parameter `Re a₀` at `z / Re w` gives absolute convergence of the Laplace integral. -/
theorem integrableOn_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi_of_summable
    {a₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) (ha₀ : 0 < a₀.re) {w z : ℂ} (hw : 0 < w.re)
    (hz : Summable fun n : ℕ =>
      ‖regularizedHGFunCoeff ((a₀.re : ℂ) ::ₘ a) b n * (z / w.re) ^ n‖) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a₀ - 1) * cexp (-(w * t)) * regularizedHGFun a b (z * t))
      (Ioi 0) :=
  TauCeti.integrable_of_hasSum_of_summable_integral_norm
    (integrableOn_laplaceTerm ha₀ a b hw z) (summable_integral_norm_laplaceTerm ha₀ hw hz)
    ((ae_restrict_iff' measurableSet_Ioi).2 <| Eventually.of_forall fun _ ht =>
      hasSum_laplaceTerm a₀ h w z ht)

/-- For `Re a₀ > 0` and `Re w > 0`, integrating the series against `t^{a₀-1} e^{-wt}`
adds the upper parameter `a₀` and scales the argument to `z / w`, provided the series with
extra upper parameter `Re a₀` converges absolutely at `z / Re w`. -/
theorem hasSum_integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi {a₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) (ha₀ : 0 < a₀.re) {w z : ℂ} (hw : 0 < w.re)
    (hz : Summable fun n : ℕ =>
      ‖regularizedHGFunCoeff ((a₀.re : ℂ) ::ₘ a) b n * (z / w.re) ^ n‖) :
    HasSum (fun n : ℕ => Gamma a₀ * w ^ (-a₀) *
      (regularizedHGFunCoeff (a₀ ::ₘ a) b n * (z / w) ^ n))
      (∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (a₀ - 1) * cexp (-(w * t)) * regularizedHGFun a b (z * t)) := by
  have hw0 : w ≠ 0 := ne_zero_of_re_pos hw
  have hI := hasSum_integral_of_summable_integral_norm
    (integrableOn_laplaceTerm ha₀ a b hw z) (summable_integral_norm_laplaceTerm ha₀ hw hz)
  rw [setIntegral_congr_fun measurableSet_Ioi
    fun t ht => (hasSum_laplaceTerm a₀ h w z ht).tsum_eq] at hI
  -- Termwise, `cₙ zⁿ Γ(a₀ + n) w^{−a₀−n} = Γ(a₀) w^{−a₀} (a₀)ₙ cₙ (z / w)ⁿ`.
  refine hI.congr_fun fun n => ?_
  simp only [laplaceTerm, integral_const_mul]
  rw [integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos
      (by simpa using add_pos_of_pos_of_nonneg ha₀ n.cast_nonneg) hw,
    Gamma_add_natCast_eq_ascPochhammer_eval_mul (fun m => ne_neg_natCast_of_re_pos ha₀ m),
    regularizedHGFunCoeff_cons_left, neg_add, cpow_add _ _ hw0, cpow_neg w n, cpow_natCast, div_pow]
  ring

/-- The integrand of the Laplace transform with complex rate `w`,
`TauCeti.integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi`, is integrable. -/
theorem integrableOn_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi {a₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) (ha₀ : 0 < a₀.re) {w z : ℂ} (hw : 0 < w.re)
    (hz : a.card = b.card → ‖z‖ < w.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a₀ - 1) * cexp (-(w * t)) * regularizedHGFun a b (z * t))
      (Ioi 0) :=
  integrableOn_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi_of_summable h ha₀ hw
    (summable_laplace_majorant h a₀.re hw hz)

/-- **The Laplace transform of Mathlib's series with a complex rate.** When there are at most as
many upper as lower parameters (`a.card ≤ b.card`), `0 < Re a₀` and `0 < Re w`,
`∫₀^∞ t^{a₀−1} e^{−wt} 𝐅(𝐚; 𝐛; z t) dt = Γ(a₀) w^{−a₀} 𝐅(a₀, 𝐚; 𝐛; z / w)`
for every `z` when `a.card < b.card`, and for `‖z‖ < Re w` when `a.card = b.card`. -/
theorem integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi {a₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) (ha₀ : 0 < a₀.re) {w z : ℂ} (hw : 0 < w.re)
    (hz : a.card = b.card → ‖z‖ < w.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a₀ - 1) * cexp (-(w * t)) * regularizedHGFun a b (z * t) =
      Gamma a₀ * w ^ (-a₀) * regularizedHGFun (a₀ ::ₘ a) b (z / w) := by
  have hw0 : w ≠ 0 := ne_zero_of_re_pos hw
  have hzw : a.card = b.card → ‖z / w‖ < 1 := fun h' => by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hw0)]
    exact (hz h').trans_le (re_le_norm w)
  have hI := hasSum_integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi h ha₀ hw
    (summable_laplace_majorant h a₀.re hw hz)
  exact hI.unique ((hasSum_regularizedHGFun_of_mem_eball
    (mem_eball_radius_regularizedHGFunSeries_cons h hzw a₀)).mul_left (Gamma a₀ * w ^ (-a₀)))

end TauCeti

namespace Complex

/-- **The Laplace transform of Mathlib's series.** When there are at most as many upper as lower
parameters (`a.card ≤ b.card`) and `0 < Re a₀`,
`𝐅(a₀, 𝐚; 𝐛; z) = Γ(a₀)⁻¹ ∫₀^∞ e^{−t} t^{a₀−1} 𝐅(𝐚; 𝐛; z t) dt` inside the disk of convergence of
the left side: for every `z` when `a.card < b.card`, and for `‖z‖ < 1` when `a.card = b.card`. -/
theorem regularizedHGFun_cons_eq_laplace {a₀ : ℂ} {a b : Multiset ℂ} (h : a.card ≤ b.card)
    (ha₀ : 0 < a₀.re) {z : ℂ} (hz : a.card = b.card → ‖z‖ < 1) :
    regularizedHGFun (a₀ ::ₘ a) b z =
      (Gamma a₀)⁻¹ * ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a₀ - 1) * regularizedHGFun a b (z * t) := by
  have hI := TauCeti.integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi h ha₀ (w := 1) (z := z)
    (by simp) (by simpa using hz)
  rw [one_cpow, mul_one, div_one] at hI
  rw [eq_inv_mul_iff_mul_eq₀ (Gamma_ne_zero_of_re_pos ha₀), ← hI]
  congr 1 with t
  push_cast
  rw [one_mul, mul_comm (cexp _)]

/-- The bound on the Laplace integrand that dominates it locally uniformly in `y`. If `w ↦ g w`
satisfies the growth bound `‖g w‖ ≤ C (1 + ‖w‖)ᴷ e^{max(Re w, 0)}`, `‖y‖ ≤ R`, `Re y ≤ 1 − κ` and
`κ ≤ 1`, then for `t > 0`,
`‖e^{−t} t^{a₀−1} g(y t)‖ ≤ C 2ᴷ⁻¹ (t^{σ−1} e^{−κ t} + Rᴷ t^{σ−1+K} e^{−κ t})`, where
`σ = Re a₀`. -/
private theorem norm_laplaceIntegrand_le {g : ℂ → ℂ} {C R κ : ℝ} {K : ℕ}
    (hg : ∀ w, ‖g w‖ ≤ C * (1 + ‖w‖) ^ K * Real.exp (max w.re 0)) (hκ : κ ≤ 1)
    (a₀ : ℂ) {y : ℂ} (hyn : ‖y‖ ≤ R) (hyre : y.re ≤ 1 - κ) {t : ℝ} (ht : 0 < t) :
    ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (a₀ - 1) * g (y * t)‖ ≤
      C * 2 ^ (K - 1) * (t ^ (a₀.re - 1) * Real.exp (-κ * t) +
        R ^ K * (t ^ (a₀.re - 1 + K) * Real.exp (-κ * t))) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg 0)
  rw [norm_mul, norm_exp_neg_mul_cpow a₀ ht, Real.rpow_add_natCast ht.ne']
  have hyt : ‖y * t‖ ≤ R * t := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_right hyn ht.le
  have hpow : (1 + ‖y * t‖) ^ K ≤ 2 ^ (K - 1) * (1 + R ^ K * t ^ K) := by
    refine (add_pow_le zero_le_one (norm_nonneg _) K).trans ?_
    rw [one_pow, ← mul_pow]
    gcongr
  have hmax : max (y * t).re 0 ≤ (1 - κ) * t := by
    rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact max_le (mul_le_mul_of_nonneg_right hyre ht.le) (mul_nonneg (sub_nonneg.2 hκ) ht.le)
  have hexp : Real.exp (-t) * Real.exp (max (y * t).re 0) ≤ Real.exp (-κ * t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc Real.exp (-t) * t ^ (a₀.re - 1) * ‖g (y * t)‖
      ≤ Real.exp (-t) * t ^ (a₀.re - 1) *
          (C * (2 ^ (K - 1) * (1 + R ^ K * t ^ K)) * Real.exp (max (y * t).re 0)) := by
        gcongr
        exact (hg _).trans (by gcongr)
    _ = C * 2 ^ (K - 1) * (t ^ (a₀.re - 1) * (1 + R ^ K * t ^ K)) *
          (Real.exp (-t) * Real.exp (max (y * t).re 0)) := by ring
    _ ≤ C * 2 ^ (K - 1) * (t ^ (a₀.re - 1) * (1 + R ^ K * t ^ K)) * Real.exp (-κ * t) := by
        have hR := pow_nonneg ((norm_nonneg y).trans hyn) K
        gcongr
    _ = _ := by ring

/-- For `p = q` and `0 < Re a₀`, the Laplace integral `z ↦ ∫₀^∞ e^{−t} t^{a₀−1} 𝐅(𝐚; 𝐛; z t) dt`
is holomorphic on the half-plane `Re z < 1`. Near `z₀` with `Re z₀ < 1`, the growth bound of
`𝐅(𝐚; 𝐛; ·)` dominates the integrand by `C 2ᴷ⁻¹ (t^{Re a₀−1} + Rᴷ t^{Re a₀−1+K}) e^{−κ t}` for
some `R` and some `κ > 0`. -/
private theorem analyticOnNhd_laplace {a₀ : ℂ} {a b : Multiset ℂ} (h : a.card = b.card)
    (ha₀ : 0 < a₀.re) :
    AnalyticOnNhd ℂ (fun z => ∫ t in Ioi (0 : ℝ),
      (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a₀ - 1) * regularizedHGFun a b (z * t)) {z | z.re < 1} := by
  have hd := differentiable_regularizedHGFun_of_card_le h.le
  obtain ⟨C, K, -, hgrowth⟩ := TauCeti.norm_regularizedGeneralizedHypergeometric_le h
  simp only [regularizedGeneralizedHypergeometric_of_card_ne (by omega : a.card ≠ b.card + 1)]
    at hgrowth
  refine TauCeti.analyticOnNhd_integral_of_dominated (isOpen_lt continuous_re continuous_const)
    (fun z _ => ?_) (fun z₀ hz₀ => ?_) (ae_of_all _ fun t => ?_)
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_)
      (hd.continuous.comp (continuous_const.mul continuous_ofReal)).continuousOn
    exact continuous_ofReal.continuousOn.cpow_const fun t ht => ofReal_mem_slitPlane.2 ht
  swap
  · exact ((differentiable_const _).mul (hd.comp
      (differentiable_id.mul (differentiable_const _)))).differentiableOn
  -- On the ball of radius `δ = (1 − Re z₀)/2` about `z₀`, `‖y‖ ≤ ‖z₀‖ + δ` and `Re y < 1 − δ`.
  have hz₀ : z₀.re < 1 := hz₀
  set δ := (1 - z₀.re) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hκ0 : 0 < min δ 1 := lt_min hδ0 one_pos
  set σ := a₀.re
  refine ⟨Metric.ball z₀ δ, Metric.ball_mem_nhds z₀ hδ0,
    fun t => C * 2 ^ (K - 1) * (t ^ (σ - 1) * Real.exp (-min δ 1 * t) +
      (‖z₀‖ + δ) ^ K * (t ^ (σ - 1 + K) * Real.exp (-min δ 1 * t))), ?_, ?_⟩
  · have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1) (by linarith) one_pos
      hκ0
    have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1 + K)
      (by linarith [K.cast_nonneg (α := ℝ)]) one_pos hκ0
    simp only [Real.rpow_one] at h1 h2
    exact (h1.add (h2.const_mul _)).const_mul _
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) y hy => ?_)
  have hy' : ‖y - z₀‖ < δ := by rwa [← dist_eq_norm]
  have hyre : y.re ≤ 1 - min δ 1 := by
    have := (abs_lt.1 ((abs_re_le_norm (y - z₀)).trans_lt hy')).2
    simp only [sub_re] at this
    linarith [min_le_left δ 1]
  have hyn : ‖y‖ ≤ ‖z₀‖ + δ := by linarith [norm_le_norm_add_norm_sub' y z₀]
  exact norm_laplaceIntegrand_le hgrowth (min_le_right δ 1) a₀ hyn hyre ht

/-- **The Laplace transform** (DLMF 16.5.3) in regularized form: when there are at most as many
upper as lower parameters (`a.card ≤ b.card`) and `0 < Re a₀`,
`𝐅(a₀, 𝐚; 𝐛; z) = Γ(a₀)⁻¹ ∫₀^∞ e^{−t} t^{a₀−1} 𝐅(𝐚; 𝐛; z t) dt` for every `z` when
`a.card < b.card`, and for `Re z < 1` when `a.card = b.card`; then the left side is the principal
branch of a `ₚ₊₁F_p` function on the cut plane, which contains the half-plane `Re z < 1`. -/
theorem regularizedGeneralizedHypergeometric_eq_laplace {a₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) (ha₀ : 0 < a₀.re) {z : ℂ} (hz : a.card = b.card → z.re < 1) :
    regularizedGeneralizedHypergeometric (a₀ ::ₘ a) b z =
      (Gamma a₀)⁻¹ * ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a₀ - 1) *
        regularizedGeneralizedHypergeometric a b (z * t) := by
  simp only [regularizedGeneralizedHypergeometric_of_card_ne (by omega : a.card ≠ b.card + 1)]
  rcases h.lt_or_eq with h | h
  · rw [regularizedGeneralizedHypergeometric_of_card_ne (by rw [Multiset.card_cons]; omega)]
    exact regularizedHGFun_cons_eq_laplace h.le ha₀ fun h' => absurd h' h.ne
  -- For `p = q`, both sides are holomorphic on `Re z < 1` and agree on the unit disk.
  have hcard : (a₀ ::ₘ a).card = b.card + 1 := by simp [h]
  have hU : {z : ℂ | z.re < 1} ⊆ hgDomain (a₀ ::ₘ a) b := fun w hw => mem_hgDomain.2 fun _ =>
    mem_slitPlane_iff.2 (Or.inl (by simp only [sub_re, one_re]; linarith [show w.re < 1 from hw]))
  have hL : AnalyticOnNhd ℂ (regularizedGeneralizedHypergeometric (a₀ ::ₘ a) b) {z | z.re < 1} :=
    (analyticOnNhd_regularizedGeneralizedHypergeometric hcard.le).mono hU
  have hR := analyticOnNhd_const (v := (Gamma a₀)⁻¹).mul (analyticOnNhd_laplace h ha₀)
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_halfSpace_re_lt 1).isPreconnected
    (by simp : (0 : ℂ) ∈ {z : ℂ | z.re < 1}) ?_ (hz h)
  filter_upwards [regularizedGeneralizedHypergeometric_eventuallyEq (a := a₀ ::ₘ a) (b := b)
    (z := 0) (by simp), Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw hw'
  rw [hw]
  exact regularizedHGFun_cons_eq_laplace h.le ha₀ fun _ => mem_ball_zero_iff.1 hw'

/-- **The Laplace transform** (DLMF 16.5.3) for `F = Γ(b₁) ⋯ Γ(b_q) 𝐅`: when
`a.card ≤ b.card` and `0 < Re a₀`,
`F(a₀, 𝐚; 𝐛; z) = Γ(a₀)⁻¹ ∫₀^∞ e^{−t} t^{a₀−1} F(𝐚; 𝐛; z t) dt` for every `z` when
`a.card < b.card`, and for `Re z < 1` when `a.card = b.card`. -/
theorem generalizedHypergeometric_eq_laplace {a₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) (ha₀ : 0 < a₀.re) {z : ℂ} (hz : a.card = b.card → z.re < 1) :
    generalizedHypergeometric (a₀ ::ₘ a) b z =
      (Gamma a₀)⁻¹ * ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a₀ - 1) *
        generalizedHypergeometric a b (z * t) := by
  simp only [generalizedHypergeometric_def,
    regularizedGeneralizedHypergeometric_eq_laplace h ha₀ hz, ← integral_const_mul]
  congr 1 with t
  ring

end Complex
