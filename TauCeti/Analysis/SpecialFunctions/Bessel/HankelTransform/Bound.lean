/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
import TauCeti.Analysis.Complex.SlitPlane
public import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.Hankel
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.L1Space.Domination

/-!
# The kernel bound and absolute convergence of the Hankel transform

For complex `ν` with `Re ν ≥ −1/2`, the function `x ↦ x^{1/2} |J_ν(x)|` is bounded on `(0, ∞)`:
near `0`, `|J_ν(x)|` is of the order `x^{Re ν}` by the power series, and near `∞`,
`J_ν(x) = O(x^{−1/2})` by the leading form of Hankel's expansion. Consequently the Hankel transform
`H_ν f(k) = ∫₀^∞ f(r) J_ν(k r) r dr` converges absolutely for every `k > 0` as soon as `r^{1/2} f`
is integrable on `(0, ∞)`, it satisfies `|H_ν f(k)| ≤ A k^{−1/2} ∫₀^∞ r^{1/2} |f(r)| dr` with `A`
depending only on `ν`, and it is continuous on `(0, ∞)`. The square-root weight also gives
the Parseval relation. Inversion for smooth data compactly supported in `(0, ∞)` uses the weight
`(r ^ Re ν + 1) r`, which gives absolute convergence at every real frequency.

## Main results

* `TauCeti.aestronglyMeasurable_of_integrableOn_sqrt_mul`, `TauCeti.integrableOn_sqrt_mul_norm`:
  `r^{1/2} f ∈ L¹(0, ∞)` makes `f` a.e. strongly measurable and `r^{1/2} |f(r)|` integrable.
* `TauCeti.aestronglyMeasurable_hankelIntegrand`, `TauCeti.norm_hankelIntegrand_le`: measurability
  of the integrand `f(r) J_ν(k r) r` and its pointwise bound `A k^{−1/2} r^{1/2} |f(r)|`.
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

/-! ### Absolute convergence at every order -/

/-- The Hankel integrand is dominated by `(r ^ Re ν + 1) r |φ(r)|`, with a constant growing
at most like `|k| ^ ν.re + 1`. -/
theorem exists_norm_hankelIntegrand_le (ν : ℂ) :
    ∃ A : ℝ, ∀ (φ : ℝ → ℂ) (k r : ℝ), 0 ≤ r →
      ‖φ r * besselJ ν (k * r) * r‖ ≤
        A * (|k| ^ ν.re + 1) * ‖(((r ^ ν.re + 1) * r : ℝ) : ℂ) * φ r‖ := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_le ν
  refine ⟨A, fun φ k r hr ↦ ?_⟩
  have h := hA (k * r)
  rw [ofReal_mul, abs_mul, abs_of_nonneg hr, Real.mul_rpow (abs_nonneg k) hr] at h
  have hkν := Real.rpow_nonneg (abs_nonneg k) ν.re
  have hrν := Real.rpow_nonneg hr ν.re
  simp only [norm_mul, norm_real]
  rw [Real.norm_of_nonneg hr,
    Real.norm_of_nonneg (by positivity)]
  calc ‖φ r‖ * ‖besselJ ν (k * r)‖ * r
      ≤ ‖φ r‖ * (A * ((|k| ^ ν.re + 1) * (r ^ ν.re + 1))) * r := by
        gcongr
        exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith) hA0)
    _ = A * (|k| ^ ν.re + 1) * ((r ^ ν.re + 1) * r * ‖φ r‖) := by ring

variable {ν : ℂ} {φ : ℝ → ℂ}

/-- The Hankel transform of data integrable with weight `(r ^ Re ν + 1) r` grows at most
like `|k| ^ ν.re + 1`. -/
theorem exists_norm_hankelTransform_le
    (hφ : IntegrableOn (fun r ↦ (((r ^ ν.re + 1) * r : ℝ) : ℂ) * φ r) (Ioi 0)) :
    ∃ D : ℝ, ∀ k : ℝ, ‖hankelTransform ν φ k‖ ≤ D * (|k| ^ ν.re + 1) := by
  obtain ⟨A, hA⟩ := exists_norm_hankelIntegrand_le ν
  refine ⟨A * ∫ r in Ioi (0 : ℝ), ‖(((r ^ ν.re + 1) * r : ℝ) : ℂ) * φ r‖, fun k ↦ ?_⟩
  rw [hankelTransform_def, mul_right_comm, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hφ.norm.const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ hA φ k r (mem_Ioi.mp hr).le)

/-- Integrability with weight `(r ^ Re ν + 1) r` gives absolute convergence at every
real frequency. -/
theorem integrableOn_hankelIntegrand_of_weight {μ : Measure ℝ}
    (hφ : IntegrableOn (fun r ↦ (((r ^ ν.re + 1) * r : ℝ) : ℂ) * φ r) (Ioi 0) μ)
    (k : ℝ) :
    IntegrableOn (fun r : ℝ ↦ φ r * besselJ ν (k * r) * r) (Ioi 0) μ := by
  obtain ⟨A, hA⟩ := exists_norm_hankelIntegrand_le ν
  refine (Integrable.smul_of_norm_le_mul (p := fun r : ℝ ↦ (((r ^ ν.re + 1) * r : ℝ) : ℂ))
    (w := φ) (f := fun r : ℝ ↦ besselJ ν (k * r) * r) (C := A * (|k| ^ ν.re + 1))
    hφ (by fun_prop) (by fun_prop) ?_).congr (.of_forall fun r ↦ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simpa only [one_mul, mul_one] using hA (fun _ ↦ 1) k r (mem_Ioi.mp hr).le
  · simp only [smul_eq_mul]
    ring

/-- Continuous data compactly supported in the positive half-line are integrable with
weight `(r ^ s + 1) r` for every real exponent. -/
theorem integrableOn_weight_mul_of_hasCompactSupport (s : ℝ)
    (hφ : ContinuousOn φ (tsupport φ)) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    IntegrableOn (fun r ↦ (((r ^ s + 1) * r : ℝ) : ℂ) * φ r) (Ioi 0) := by
  have hw : ContinuousOn (fun r : ℝ ↦ (((r ^ s + 1) * r : ℝ) : ℂ)) (Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := hr
    exact (continuous_ofReal.continuousAt.comp (((Real.continuousAt_rpow_const r s
      (.inl hr0.ne')).add continuousAt_const).mul continuousAt_id)).continuousWithinAt
  simpa only [smul_eq_mul, mul_comm (φ _)] using
    ((hw.locallyIntegrableOn measurableSet_Ioi).integrable_smul_left_of_hasCompactSupport
      hφ hc hs).integrableOn (s := Ioi 0)

/-- The weight `(k ^ ν + 1) ^ 2 k` is integrable at `0` for `ν > -1`. -/
private theorem integrableOn_Ioc_rpow_add_one_sq_mul {ν : ℝ} (hν : -1 < ν) (K : ℝ) :
    IntegrableOn (fun k : ℝ ↦ (k ^ ν + 1) ^ 2 * k) (Ioc 0 K) := by
  rcases le_or_gt K 0 with hK | hK
  · simp [Ioc_eq_empty_of_le hK]
  have h (s : ℝ) (hs : -1 < s) : IntegrableOn (fun k : ℝ ↦ k ^ s) (Ioc 0 K) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hK.le).1
      (intervalIntegral.intervalIntegrable_rpow' hs)
  refine IntegrableOn.congr_fun (((h (2 * ν + 1) (by linarith)).add
    ((h (ν + 1) (by linarith)).const_mul 2)).add (h 1 (by norm_num))) (fun k hk ↦ ?_)
    measurableSet_Ioc
  simp only [Pi.add_apply, two_mul ν, Real.rpow_add hk.1, Real.rpow_one]
  ring

/-- For `ν > -1` and a.e. strongly measurable `F`, growth bounded a.e. by `D (k ^ ν + 1)`
suffices for integrability with weight `(k ^ ν + 1) k` on `(0, K]`. -/
theorem integrableOn_Ioc_weight_mul_of_norm_le {ν K D : ℝ} (hν : -1 < ν) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F (volume.restrict (Ioc 0 K)))
    (hD : ∀ᵐ k ∂volume.restrict (Ioc 0 K), ‖F k‖ ≤ D * (k ^ ν + 1)) :
    IntegrableOn (fun k ↦ (((k ^ ν + 1) * k : ℝ) : ℂ) * F k) (Ioc 0 K) := by
  have hw : IntegrableOn (fun k ↦ ((k ^ ν + 1 : ℝ) : ℂ) • (((k ^ ν + 1) * k : ℝ) : ℂ))
      (Ioc 0 K) := by
    simpa only [IntegrableOn, smul_eq_mul, ← ofReal_mul, ← mul_assoc, ← sq, ofRealCLM_apply] using
      ofRealCLM.integrable_comp (integrableOn_Ioc_rpow_add_one_sq_mul hν K)
  refine (hw.smul_of_norm_le_mul (C := D) hF (by fun_prop) ?_).congr
    (.of_forall fun k ↦ mul_comm _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hD] with k hk h
  have := hk.1
  rwa [norm_real, Real.norm_of_nonneg (by positivity)]

end TauCeti
