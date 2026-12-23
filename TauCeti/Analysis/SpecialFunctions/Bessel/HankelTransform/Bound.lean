/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.Hankel

/-!
# The kernel bound and absolute convergence of the Hankel transform

For complex `ν` with `Re ν ≥ −1/2`, the function `x ↦ x^{1/2} |J_ν(x)|` is bounded on `(0, ∞)`:
near `0`, `|J_ν(x)|` is of the order `x^{Re ν}` by the power series, and near `∞`,
`J_ν(x) = O(x^{−1/2})` by the leading form of Hankel's expansion. Consequently the Hankel transform
`H_ν f(k) = ∫₀^∞ f(r) J_ν(k r) r dr` converges absolutely for every `k > 0` as soon as `r^{1/2} f`
is integrable on `(0, ∞)`, it satisfies `|H_ν f(k)| ≤ A k^{−1/2} ∫₀^∞ r^{1/2} |f(r)| dr` with `A`
depending only on `ν`, and it is continuous on `(0, ∞)`. This is the setting `r^{1/2} f ∈ L¹` of
the pointwise inversion theorem and of the Parseval relation for the Hankel transform.

## Main results

* `TauCeti.exists_sqrt_mul_norm_besselJ_le`: the kernel bound `sup_{x > 0} x^{1/2} |J_ν(x)| < ∞`.
* `TauCeti.norm_hankelTransform_le`: absolute convergence and the bound
  `|H_ν f(k)| ≤ A k^{−1/2} ∫₀^∞ r^{1/2} |f(r)| dr`.
* `TauCeti.continuousOn_hankelTransform`: continuity of `H_ν f` on `(0, ∞)`.

## References

* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, §5-2, (5-2-8), p. 301.
* *NIST Digital Library of Mathematical Functions*, 10.2.2 and 10.7.8,
  <https://dlmf.nist.gov/10.2>, <https://dlmf.nist.gov/10.7>.
* B. Braams, `lean-SFIT`, at `33d8c89`, files `SFIT/Hankel/Basic/Bessel.lean` and
  `SFIT/Hankel/Boundedness.lean`, <https://github.com/bjbraams/lean-SFIT>: an earlier
  formalization of these results.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set Topology

namespace TauCeti

/-! ### The kernel bound -/

/-- **The kernel bound** of the Hankel transform: for complex `ν` with `Re ν ≥ −1/2`, the function
`x ↦ x^{1/2} |J_ν(x)|` is bounded on `(0, ∞)` (Sneddon (5-2-8), p. 301, for real `ν`). -/
theorem exists_sqrt_mul_norm_besselJ_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ A : ℝ, ∀ x : ℝ, 0 < x → √x * ‖besselJ ν (x : ℂ)‖ ≤ A := by
  -- Beyond `X`, `|J_ν(x)| ≤ C x^{−1/2}`.
  obtain ⟨C, hC⟩ := (isBigO_besselJ_ofReal ν).bound
  obtain ⟨X, hX⟩ := eventually_atTop.1 hC
  -- On `(0, X)`, `J_ν(x) = x^ν E_ν(x²)` with the entire function `E_ν` bounded by `M`.
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (X ^ 2)).exists_bound_of_continuousOn
    (differentiable_besselJEntire ν).continuous.continuousOn
  refine ⟨max C (X ^ (ν.re + 1 / 2) * M), fun x hx ↦ ?_⟩
  rcases le_or_gt X x with hxX | hxX
  · refine le_max_of_le_left ?_
    have h := hX x hxX
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at h
    calc √x * ‖besselJ ν (x : ℂ)‖ ≤ √x * (C * x ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x)
      _ = C := by
          rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hx]
          norm_num
  · refine le_max_of_le_right ?_
    have hE : ‖besselJEntire ν ((x : ℂ) ^ 2)‖ ≤ M := by
      refine hM _ (mem_closedBall_zero_iff.2 ?_)
      rw [norm_pow, norm_real, Real.norm_of_nonneg hx.le]
      exact pow_le_pow_left₀ hx.le hxX.le 2
    rw [besselJ_eq_cpow_mul_besselJEntire, norm_mul, norm_cpow_eq_rpow_re_of_pos hx,
      ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hx, add_comm (1 / 2 : ℝ)]
    have hp : 0 ≤ ν.re + 1 / 2 := by linarith
    exact mul_le_mul (Real.rpow_le_rpow hx.le hxX.le hp) hE (norm_nonneg _)
      (Real.rpow_nonneg (hx.le.trans hxX.le) _)

/-! ### Absolute convergence -/

/-- A function `f` with `r^{1/2} f` integrable on `(0, ∞)` is a.e. strongly measurable there. -/
private theorem aestronglyMeasurable_of_integrableOn_sqrt_mul {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0)) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun r : ℝ ↦ (((√r)⁻¹ : ℝ) : ℂ) * ((√r : ℂ) * f r))
      (volume.restrict (Ioi 0)) :=
    (Measurable.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable
  refine hm.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [ofReal_inv]
  exact inv_mul_cancel_left₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne') _

/-- The weighted norm `r^{1/2} |f(r)|` is integrable on `(0, ∞)` when `r^{1/2} f` is. -/
private theorem integrableOn_sqrt_mul_norm {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0)) :
    IntegrableOn (fun r ↦ √r * ‖f r‖) (Ioi 0) := by
  refine IntegrableOn.congr_fun hf.norm (fun r _ ↦ ?_) measurableSet_Ioi
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r)]

/-- The integrand of the Hankel transform at `k > 0` is a.e. strongly measurable on `(0, ∞)` when
`f` is. -/
private theorem aestronglyMeasurable_hankelIntegrand (ν : ℂ) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) {k : ℝ} (hk : 0 < k) :
    AEStronglyMeasurable (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) (volume.restrict (Ioi 0)) := by
  refine (hf.mul (ContinuousOn.aestronglyMeasurable (fun r (hr : 0 < r) ↦ ?_)
    measurableSet_Ioi)).mul continuous_ofReal.aestronglyMeasurable
  have hz : ((k * r : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (mul_pos hk hr)
  rw [ofReal_mul] at hz
  exact ((analyticAt_besselJ ν hz).continuousAt.comp (f := fun t : ℝ ↦ (k : ℂ) * t)
    (by fun_prop)).continuousWithinAt

/-- The pointwise form of the kernel bound: `|f(r) J_ν(k r) r| ≤ A k^{−1/2} r^{1/2} |f(r)|` for
`k, r > 0`. -/
private theorem norm_hankelIntegrand_le {ν : ℂ} {A : ℝ}
    (hA : ∀ x : ℝ, 0 < x → √x * ‖besselJ ν (x : ℂ)‖ ≤ A) (f : ℝ → ℂ) {k r : ℝ} (hk : 0 < k)
    (hr : 0 < r) :
    ‖f r * besselJ ν (k * r) * r‖ ≤ A / √k * (√r * ‖f r‖) := by
  have hkr := hA (k * r) (mul_pos hk hr)
  have hsk := Real.sqrt_pos.2 hk
  have hsr := Real.sqrt_pos.2 hr
  rw [Real.sqrt_mul hk.le, ofReal_mul] at hkr
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hr.le, div_mul_eq_mul_div,
    le_div_iff₀ hsk]
  calc ‖f r‖ * ‖besselJ ν (k * r)‖ * r * √k
      = √r * ‖f r‖ * (√k * √r * ‖besselJ ν (k * r)‖) := by
        linear_combination (‖f r‖ * ‖besselJ ν (k * r)‖ * √k) * (Real.mul_self_sqrt hr.le).symm
    _ ≤ √r * ‖f r‖ * A := by gcongr
    _ = A * (√r * ‖f r‖) := mul_comm _ _

/-- **Absolute convergence and the bound** of the Hankel transform: for `Re ν ≥ −1/2` there is
`A ≥ 0` such that for every `f` with `r^{1/2} f` integrable on `(0, ∞)` and every `k > 0`, the
integrand `f(r) J_ν(k r) r` of `H_ν f(k)` is integrable on `(0, ∞)` and
`|H_ν f(k)| ≤ A k^{−1/2} ∫₀^∞ r^{1/2} |f(r)| dr` (Sneddon §5-2, p. 301). -/
theorem norm_hankelTransform_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : ℝ → ℂ, IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0) →
      ∀ k : ℝ, 0 < k →
        IntegrableOn (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) (Ioi 0) ∧
        ‖hankelTransform ν f k‖ ≤ A / √k * ∫ r in Ioi 0, √r * ‖f r‖ := by
  obtain ⟨A, hA⟩ := exists_sqrt_mul_norm_besselJ_le hν
  have hA' : ∀ x : ℝ, 0 < x → √x * ‖besselJ ν (x : ℂ)‖ ≤ max A 0 :=
    fun x hx ↦ (hA x hx).trans (le_max_left _ _)
  refine ⟨max A 0, le_max_right _ _, fun f hf k hk ↦ ?_⟩
  have hg : IntegrableOn (fun r ↦ max A 0 / √k * (√r * ‖f r‖)) (Ioi 0) :=
    (integrableOn_sqrt_mul_norm hf).const_mul _
  have hbound : ∀ᵐ r ∂volume.restrict (Ioi 0),
      ‖f r * besselJ ν (k * r) * r‖ ≤ max A 0 / √k * (√r * ‖f r‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    exact norm_hankelIntegrand_le hA' f hk hr
  refine ⟨hg.mono' (aestronglyMeasurable_hankelIntegrand ν
    (aestronglyMeasurable_of_integrableOn_sqrt_mul hf) hk) hbound, ?_⟩
  rw [hankelTransform_def, ← integral_const_mul]
  exact norm_integral_le_of_norm_le hg hbound

/-! ### Continuity -/

/-- **Continuity** of the Hankel transform: for `Re ν ≥ −1/2` and `r^{1/2} f` integrable on
`(0, ∞)`, the Hankel transform `H_ν f` is continuous on `(0, ∞)`. -/
theorem continuousOn_hankelTransform {ν : ℂ} (hν : -1 / 2 ≤ ν.re) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0)) :
    ContinuousOn (hankelTransform ν f) (Ioi 0) := by
  obtain ⟨A, hA⟩ := exists_sqrt_mul_norm_besselJ_le hν
  have hA' : ∀ x : ℝ, 0 < x → √x * ‖besselJ ν (x : ℂ)‖ ≤ max A 0 :=
    fun x hx ↦ (hA x hx).trans (le_max_left _ _)
  have hfm := aestronglyMeasurable_of_integrableOn_sqrt_mul hf
  intro k₀ (hk₀ : 0 < k₀)
  refine ContinuousAt.continuousWithinAt ?_
  rw [show hankelTransform ν f = fun k : ℝ ↦ ∫ r in Ioi (0 : ℝ), f r * besselJ ν (k * r) * r from
    funext (hankelTransform_def ν f)]
  -- Near `k₀`, `k > k₀/2`, so the integrands are dominated by `A (k₀/2)^{−1/2} r^{1/2} |f(r)|`.
  have hnear : ∀ᶠ k in 𝓝 k₀, k₀ / 2 < k := lt_mem_nhds (by linarith)
  have hk₂ : 0 < k₀ / 2 := by linarith
  refine continuousAt_of_dominated (bound := fun r ↦ max A 0 / √(k₀ / 2) * (√r * ‖f r‖))
    (hnear.mono fun k hk ↦ aestronglyMeasurable_hankelIntegrand ν hfm (hk₂.trans hk))
    (hnear.mono fun k hk ↦ ?_) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    refine (norm_hankelIntegrand_le hA' f (hk₂.trans hk) hr).trans ?_
    gcongr
  · exact (integrableOn_sqrt_mul_norm hf).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hz : ((k₀ * r : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (mul_pos hk₀ hr)
    rw [ofReal_mul] at hz
    exact (continuousAt_const.mul ((analyticAt_besselJ ν hz).continuousAt.comp
      (f := fun k : ℝ ↦ (k : ℂ) * r) (by fun_prop))).mul continuousAt_const

end TauCeti
