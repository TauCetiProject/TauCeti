/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Bound

/-!
# The Hankel transform on `r^{1/2} L¹(0, ∞)`: bound, continuity and the Parseval relation

Let `Re ν ≥ -1/2` and let `r ↦ r^{1/2} f(r)` be integrable on `(0, ∞)`. The kernel bound
`√x ‖J_ν(x)‖ ≤ A` (`Complex.exists_sqrt_mul_norm_besselJ_le`) gives
`‖f(r) J_ν(kr) r‖ ≤ A k^{-1/2} r^{1/2} ‖f(r)‖` for `k, r > 0`. Hence, for every `k > 0`, the
integral defining the Hankel transform `H_ν f(k) = ∫₀^∞ f(r) J_ν(kr) r dr` converges absolutely,
`‖H_ν f(k)‖ ≤ A k^{-1/2} ∫₀^∞ r^{1/2} ‖f(r)‖ dr`, and, by dominated convergence, `H_ν f` is
continuous on `(0, ∞)`. If also `k ↦ k^{1/2} g(k)` is integrable on `(0, ∞)`, then
`f(r) g(k) J_ν(kr) k r` is integrable on `(0, ∞)²`, and Fubini's theorem gives the Parseval
relation `∫₀^∞ f(r) H_ν g(r) r dr = ∫₀^∞ H_ν f(k) g(k) k dk`.

## Main results

* `TauCeti.norm_hankelTransform_le`: absolute convergence and the bound
  `‖H_ν f(k)‖ ≤ A k^{-1/2} ∫₀^∞ r^{1/2} ‖f(r)‖ dr`, with `A` depending only on `ν`.
* `TauCeti.continuousOn_hankelTransform`: `H_ν f` is continuous on `(0, ∞)`.
* `TauCeti.integral_mul_hankelTransform_comm`: the Parseval relation.

## References

* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, §5-2, p. 301.
* S. K. Upadhyay and J. S. Maurya, *The Bessel Wavelet Transform*, Springer Nature Singapore, 2025,
  Theorem 1.22, (1.77), p. 24.
* B. Braams, `lean-SFIT`, files `SFIT/Hankel/Boundedness.lean` (`norm_hankelTransform_le`,
  `continuousOn_hankelTransform`) and `SFIT/Hankel/Inversion.lean`
  (`integral_mul_hankelTransform_comm`), <https://github.com/bjbraams/lean-SFIT>: the proofs are
  adapted from there.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

variable {ν : ℂ} {A : ℝ}

/-- The product of two positive reals, as a complex number, lies in the slit plane. -/
private theorem ofReal_mul_mem_slitPlane {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    (k : ℂ) * r ∈ slitPlane := by
  rw [← ofReal_mul]
  exact ofReal_mem_slitPlane.2 (mul_pos hk hr)

/-- The rescaled kernel bound `‖J_ν(kr)‖ √r ≤ A/√k` for `k, r > 0`, from `√x ‖J_ν(x)‖ ≤ A`. -/
private theorem norm_besselJ_mul_mul_sqrt_le (hA : ∀ x : ℝ, 0 < x → √x * ‖besselJ ν x‖ ≤ A)
    {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ‖besselJ ν (k * r) * (√r : ℂ)‖ ≤ A / √k := by
  have h := hA (k * r) (mul_pos hk hr)
  rw [ofReal_mul, Real.sqrt_mul hk.le] at h
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r),
    le_div_iff₀ (Real.sqrt_pos.2 hk)]
  linarith

/-- The Hankel integrand as the product of `√r f(r)` and the rescaled kernel `J_ν(kr) √r`. -/
private theorem mul_besselJ_mul_eq (f : ℝ → ℂ) (k : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    f r * besselJ ν (k * r) * r = ((√r : ℂ) * f r) * (besselJ ν (k * r) * (√r : ℂ)) := by
  linear_combination -(f r * besselJ ν (k * r)) * mul_self_ofReal_sqrt hr

/-- For `k > 0`, the rescaled kernel `r ↦ J_ν(kr) √r` is continuous on `(0, ∞)`. -/
private theorem continuousOn_besselJ_mul_mul_sqrt {k : ℝ} (hk : 0 < k) :
    ContinuousOn (fun r : ℝ ↦ besselJ ν (k * r) * (√r : ℂ)) (Ioi 0) := fun _ hr ↦
  ((((continuous_const.mul continuous_ofReal).continuousAt).besselJ ν
    (ofReal_mul_mem_slitPlane hk hr)).mul
      (continuous_ofReal.comp Real.continuous_sqrt).continuousAt).continuousWithinAt

/-- For `k > 0` the Hankel integrand `f(r) J_ν(kr) r` is integrable on `(0, ∞)` when
`√x ‖J_ν(x)‖ ≤ A` on `(0, ∞)` and `r^{1/2} f` is integrable on `(0, ∞)`. -/
private theorem integrableOn_mul_besselJ_mul_mul
    (hA : ∀ x : ℝ, 0 < x → √x * ‖besselJ ν x‖ ≤ A) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0)) {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) (Ioi 0) := by
  refine IntegrableOn.congr_fun (hf.mul_bdd (c := A / √k)
    ((continuousOn_besselJ_mul_mul_sqrt hk).aestronglyMeasurable measurableSet_Ioi) ?_)
    (fun r hr ↦ (mul_besselJ_mul_eq f k (le_of_lt hr)).symm) measurableSet_Ioi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact norm_besselJ_mul_mul_sqrt_le hA hk hr

/-- **Absolute convergence and the bound** of the Hankel transform: for `Re ν ≥ -1/2` there is
`A ≥ 0` such that for every `f` with `r ↦ r^{1/2} f(r)` integrable on `(0, ∞)` and every `k > 0`
the integrand `f(r) J_ν(kr) r` is integrable on `(0, ∞)` and
`‖H_ν f(k)‖ ≤ A k^{-1/2} ∫₀^∞ r^{1/2} ‖f(r)‖ dr`. -/
theorem norm_hankelTransform_le (hν : -1 / 2 ≤ ν.re) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : ℝ → ℂ, IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0) →
      ∀ k : ℝ, 0 < k →
        IntegrableOn (fun r : ℝ ↦ f r * besselJ ν (k * r) * r) (Ioi 0) ∧
        ‖hankelTransform ν f k‖ ≤ A / √k * ∫ r in Ioi 0, √r * ‖f r‖ := by
  obtain ⟨A, hA0, hA⟩ := Complex.exists_sqrt_mul_norm_besselJ_le hν
  refine ⟨A, hA0, fun f hf k hk ↦ ⟨integrableOn_mul_besselJ_mul_mul hA hf hk, ?_⟩⟩
  rw [hankelTransform_def, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (IntegrableOn.congr_fun (hf.norm.const_mul (A / √k))
    (fun r _ ↦ ?_) measurableSet_Ioi) ?_
  · rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [mul_besselJ_mul_eq f k hr.le, norm_mul, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg r), mul_comm (A / √k)]
    gcongr
    exact norm_besselJ_mul_mul_sqrt_le hA hk hr

/-- **Continuity** of the Hankel transform: for `Re ν ≥ -1/2` and `r ↦ r^{1/2} f(r)` integrable on
`(0, ∞)`, the transform `H_ν f` is continuous on `(0, ∞)`. -/
theorem continuousOn_hankelTransform (hν : -1 / 2 ≤ ν.re) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0)) :
    ContinuousOn (hankelTransform ν f) (Ioi 0) := by
  obtain ⟨A, hA0, hA⟩ := Complex.exists_sqrt_mul_norm_besselJ_le hν
  intro k₀ hk₀
  have hk₀2 : (0 : ℝ) < k₀ / 2 := half_pos hk₀
  have hnhds : ∀ᶠ k in 𝓝 k₀, k₀ / 2 < k := lt_mem_nhds (half_lt_self hk₀)
  refine ContinuousAt.continuousWithinAt ?_
  have hH : hankelTransform ν f = fun k : ℝ ↦ ∫ r in Ioi (0 : ℝ), f r * besselJ ν (k * r) * r :=
    funext (hankelTransform_def ν f)
  rw [hH]
  refine continuousAt_of_dominated (bound := fun r ↦ A / √(k₀ / 2) * ‖(√r : ℂ) * f r‖) ?_ ?_
    (hf.norm.const_mul _) ?_
  · filter_upwards [hnhds] with k hk
    exact (integrableOn_mul_besselJ_mul_mul hA hf (hk₀2.trans hk)).aestronglyMeasurable
  · filter_upwards [hnhds] with k hk
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [mul_besselJ_mul_eq f k hr.le, norm_mul, mul_comm (A / _)]
    gcongr
    exact (norm_besselJ_mul_mul_sqrt_le hA (hk₀2.trans hk) hr).trans
      (div_le_div_of_nonneg_left hA0 (Real.sqrt_pos.2 hk₀2) (Real.sqrt_le_sqrt hk.le))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (continuousAt_const.mul (((continuous_ofReal.mul continuous_const).continuousAt).besselJ
      ν (ofReal_mul_mem_slitPlane hk₀ hr))).mul continuousAt_const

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
        (ofReal_mul_mem_slitPlane hz.2 hz.1)).mul (continuous_ofReal.comp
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
  obtain ⟨A, -, hA⟩ := Complex.exists_sqrt_mul_norm_besselJ_le hν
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
