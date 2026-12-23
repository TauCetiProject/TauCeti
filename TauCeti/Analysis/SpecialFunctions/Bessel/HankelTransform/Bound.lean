/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.Hankel
import TauCeti.MeasureTheory.Function.L1Space.Integrable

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

* `TauCeti.exists_sqrt_mul_norm_besselJ_le`: the kernel bound `sup_{x > 0} x^{1/2} |J_ν(x)| < ∞`,
  and `TauCeti.exists_nonneg_sqrt_mul_norm_besselJ_le`, the same with a nonnegative constant.
* `TauCeti.aestronglyMeasurable_of_integrableOn_sqrt_mul`, `TauCeti.integrableOn_sqrt_mul_norm`:
  the hypothesis `r^{1/2} f ∈ L¹(0, ∞)` makes `f` measurable and `r^{1/2} |f(r)|` integrable.
* `TauCeti.aestronglyMeasurable_hankelIntegrand`, `TauCeti.norm_hankelIntegrand_le`: measurability
  of the integrand `f(r) J_ν(k r) r` and its pointwise bound `A k^{−1/2} r^{1/2} |f(r)|`.
* `TauCeti.norm_hankelTransform_le`: absolute convergence and the bound
  `|H_ν f(k)| ≤ A k^{−1/2} ∫₀^∞ r^{1/2} |f(r)| dr`.
* `TauCeti.continuousOn_hankelTransform`: continuity of `H_ν f` on `(0, ∞)`.
* `TauCeti.integral_mul_hankelTransform_comm`: the Parseval relation, by Fubini.

## References

* S. K. Upadhyay and J. S. Maurya, *The Bessel Wavelet Transform*, Springer Nature Singapore, 2025,
  Theorem 1.22, (1.77), p. 24.
* The Parseval proof is adapted from B. Braams, `lean-SFIT`, `SFIT/Hankel/Inversion.lean`.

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

/-- The kernel bound with a nonnegative constant: any bound for `x^{1/2} |J_ν(x)|` on `(0, ∞)` is
already nonnegative, being at least `1^{1/2} |J_ν(1)|`. -/
theorem exists_nonneg_sqrt_mul_norm_besselJ_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 < x → √x * ‖besselJ ν (x : ℂ)‖ ≤ A := by
  obtain ⟨A, hA⟩ := exists_sqrt_mul_norm_besselJ_le hν
  exact ⟨A, (mul_nonneg (Real.sqrt_nonneg 1) (norm_nonneg _)).trans (hA 1 one_pos), hA⟩

/-! ### The hypothesis `r^{1/2} f ∈ L¹(0, ∞)` -/

/-- If `r^{1/2} f` is integrable on `(0, ∞)`, then `f` is a.e. strongly measurable there, since
`r^{1/2} ≠ 0` for `r > 0`. -/
theorem aestronglyMeasurable_of_integrableOn_sqrt_mul {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0) μ) :
    AEStronglyMeasurable f (μ.restrict (Ioi 0)) :=
  (aestronglyMeasurable_fun_smul_iff₀
    (continuous_ofReal.comp Real.continuous_sqrt).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr ↦
      ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne')).1
    (by simpa only [smul_eq_mul, Function.comp_apply] using hf.aestronglyMeasurable)

/-- If `r^{1/2} f` is integrable on `(0, ∞)`, then so is `r ↦ r^{1/2} |f(r)|`. -/
theorem integrableOn_sqrt_mul_norm {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0) μ) :
    IntegrableOn (fun r ↦ √r * ‖f r‖) (Ioi 0) μ :=
  Integrable.mul_norm_of_smul (by simpa only [real_smul] using hf.integrable)
    (ae_of_all _ fun r ↦ Real.sqrt_nonneg r)

/-! ### Absolute convergence -/

/-- The integrand `f(r) J_ν(k r) r` of the Hankel transform is a.e. strongly measurable for every
measure on `ℝ` for which `f` is, at every real `k`. -/
theorem aestronglyMeasurable_hankelIntegrand (ν : ℂ) {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f μ) (k : ℝ) :
    AEStronglyMeasurable (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) μ :=
  (hf.mul (by fun_prop : Measurable fun r : ℝ ↦ besselJ ν (k * r)).aestronglyMeasurable).mul
    continuous_ofReal.aestronglyMeasurable

/-- The pointwise form of the kernel bound: given a bound `A` for `x^{1/2} |J_ν(x)|` on `(0, ∞)`,
`|f(r) J_ν(k r) r| ≤ A k^{−1/2} r^{1/2} |f(r)|` for `k > 0` and `r ≥ 0`. -/
theorem norm_hankelIntegrand_le {ν : ℂ} {A : ℝ}
    (hA : ∀ x : ℝ, 0 < x → √x * ‖besselJ ν (x : ℂ)‖ ≤ A) (f : ℝ → ℂ) {k r : ℝ} (hk : 0 < k)
    (hr : 0 ≤ r) :
    ‖f r * besselJ ν (k * r) * r‖ ≤ A / √k * (√r * ‖f r‖) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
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
  obtain ⟨A, hA0, hA⟩ := exists_nonneg_sqrt_mul_norm_besselJ_le hν
  refine ⟨A, hA0, fun f hf k hk ↦ ?_⟩
  have hg : IntegrableOn (fun r ↦ A / √k * (√r * ‖f r‖)) (Ioi 0) :=
    (integrableOn_sqrt_mul_norm hf).const_mul _
  have hbound : ∀ᵐ r ∂volume.restrict (Ioi 0),
      ‖f r * besselJ ν (k * r) * r‖ ≤ A / √k * (√r * ‖f r‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    exact norm_hankelIntegrand_le hA f hk hr.le
  refine ⟨hg.mono' (aestronglyMeasurable_hankelIntegrand ν
    (aestronglyMeasurable_of_integrableOn_sqrt_mul hf) k) hbound, ?_⟩
  rw [hankelTransform_def, ← integral_const_mul]
  exact norm_integral_le_of_norm_le hg hbound

/-! ### Continuity -/

/-- **Continuity** of the Hankel transform: for `Re ν ≥ −1/2` and `r^{1/2} f` integrable on
`(0, ∞)`, the Hankel transform `H_ν f` is continuous on `(0, ∞)`. -/
theorem continuousOn_hankelTransform {ν : ℂ} (hν : -1 / 2 ≤ ν.re) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0)) :
    ContinuousOn (hankelTransform ν f) (Ioi 0) := by
  obtain ⟨A, hA0, hA⟩ := exists_nonneg_sqrt_mul_norm_besselJ_le hν
  have hfm := aestronglyMeasurable_of_integrableOn_sqrt_mul hf
  intro k₀ (hk₀ : 0 < k₀)
  refine ContinuousAt.continuousWithinAt ?_
  rw [show hankelTransform ν f = fun k : ℝ ↦ ∫ r in Ioi (0 : ℝ), f r * besselJ ν (k * r) * r from
    funext (hankelTransform_def ν f)]
  -- Near `k₀`, `k > k₀/2`, so the integrands are dominated by `A (k₀/2)^{−1/2} r^{1/2} |f(r)|`.
  have hnear : ∀ᶠ k in 𝓝 k₀, k₀ / 2 < k := lt_mem_nhds (by linarith)
  have hk₂ : 0 < k₀ / 2 := by linarith
  refine continuousAt_of_dominated (bound := fun r ↦ A / √(k₀ / 2) * (√r * ‖f r‖))
    (.of_forall fun k ↦ aestronglyMeasurable_hankelIntegrand ν hfm k)
    (hnear.mono fun k hk ↦ ?_) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    refine (norm_hankelIntegrand_le hA f (hk₂.trans hk) hr.le).trans ?_
    gcongr
  · exact (integrableOn_sqrt_mul_norm hf).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hz := ofReal_mul_ofReal_mem_slitPlane (mul_pos hk₀ hr)
    exact (continuousAt_const.mul ((analyticAt_besselJ ν hz).continuousAt.comp
      (f := fun k : ℝ ↦ (k : ℂ) * r) (by fun_prop))).mul continuousAt_const

/-! ### Parseval relation -/

variable {ν : ℂ} {A : ℝ}

/-- The double Hankel integrand `f(r) g(k) J_ν(kr) k r` is integrable on `(0, ∞)²` when
`√x ‖J_ν(x)‖ ≤ A` on `(0, ∞)` and `r^{1/2} f`, `k^{1/2} g` are integrable on `(0, ∞)`. -/
private theorem integrable_mul_besselJ_mul_mul_mul
    (hA : ∀ x : ℝ, 0 < x → √x * ‖besselJ ν x‖ ≤ A) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0))
    (hg : IntegrableOn (fun k ↦ (√k : ℂ) * g k) (Ioi 0)) :
    Integrable (Function.uncurry fun r k : ℝ ↦ f r * g k * besselJ ν (k * r) * k * r)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hs : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hK : ContinuousOn (fun z : ℝ × ℝ ↦ besselJ ν (z.2 * z.1) * (√(z.2 * z.1) : ℂ))
      (Ioi 0 ×ˢ Ioi 0) := fun z hz ↦
    (((((continuous_ofReal.comp continuous_snd).mul
      (continuous_ofReal.comp continuous_fst)).continuousAt).besselJ ν
        (ofReal_mul_mem_slitPlane hz.2 (ofReal_mem_slitPlane.2 hz.1))).mul (continuous_ofReal.comp
          (Real.continuous_sqrt.comp (continuous_snd.mul continuous_fst))).continuousAt
      ).continuousWithinAt
  have hmem : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0)),
      z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem hs
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ besselJ ν (z.2 * z.1) * (√(z.2 * z.1) : ℂ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hK.aestronglyMeasurable hs
  refine ((hf.mul_prod hg).mul_bdd (c := A) hmeas ?_).congr ?_
  · filter_upwards [hmem] with z hz
    have h := hA (z.2 * z.1) (mul_pos hz.2 hz.1)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    exact_mod_cast h
  · filter_upwards [hmem] with z hz
    rw [Real.sqrt_mul hz.2.le, ofReal_mul, Function.uncurry_apply_pair]
    linear_combination (f z.1 * g z.2 * besselJ ν (z.2 * z.1)) *
      ((z.1 : ℂ) * mul_self_ofReal_sqrt hz.2.le + (√z.2 : ℂ) * √z.2 * mul_self_ofReal_sqrt hz.1.le)

/-- **The Parseval relation** for the Hankel transform: for `Re ν ≥ -1/2` and `r ↦ r^{1/2} f(r)`,
`k ↦ k^{1/2} g(k)` integrable on `(0, ∞)`,
`∫₀^∞ f(r) H_ν g(r) r dr = ∫₀^∞ H_ν f(k) g(k) k dk`. -/
theorem integral_mul_hankelTransform_comm (hν : -1 / 2 ≤ ν.re) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0))
    (hg : IntegrableOn (fun k ↦ (√k : ℂ) * g k) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), f r * hankelTransform ν g r * r =
      ∫ k in Ioi (0 : ℝ), hankelTransform ν f k * g k * k := by
  obtain ⟨A, hA⟩ := exists_sqrt_mul_norm_besselJ_le hν
  have hl (r : ℝ) : f r * hankelTransform ν g r * r =
      ∫ k in Ioi (0 : ℝ), f r * g k * besselJ ν (k * r) * k * r := by
    rw [hankelTransform_def, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    -- the kernel is symmetric: `J_ν(rk) = J_ν(kr)`
    beta_reduce
    rw [mul_comm (r : ℂ) (k : ℂ)]
    ring
  have hr (k : ℝ) : hankelTransform ν f k * g k * k =
      ∫ r in Ioi (0 : ℝ), f r * g k * besselJ ν (k * r) * k * r := by
    rw [hankelTransform_def, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    ring
  simp only [hl, hr]
  exact integral_integral_swap (integrable_mul_besselJ_mul_mul_mul hA hf hg)

end TauCeti
