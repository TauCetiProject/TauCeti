/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.Normed.Group.Bounded

/-!
# Mellin transforms of integral operators with improper product kernels

For a scalar kernel `h` and a function `f`, both on `(0, ∞)`, the operator
`x ↦ ∫₀^∞ h(xt) f(t) dt` has, formally, the Mellin transform `𝓜h(s) 𝓜f(1 - s)`. When `h` is Mellin
convergent at `s` this is `TauCeti.hasMellin_integral_mul_comp_mul`. Here the Mellin integral of `h`
only converges improperly at `+∞`, as for the kernels `cos`, `sin` and `J_ν` in the strips where
`y^{s-1} h(y)` is not absolutely integrable, and the conclusion is the convergence of the partial
Mellin integrals of the operator.

## Main results

* `TauCeti.tendsto_mellin_integral_kernel_mul`: if `∫₀^R y^{s-1} h(y) dy → H` as `R → ∞`, if `f` is
  Mellin convergent at `1 - s`, and if `x^{Re s - 1} ‖h(xt) f(t)‖` is integrable on
  `(0, R] × (0, ∞)` for every `R > 0`, then
  `∫₀^R x^{s-1} ∫₀^∞ h(xt) f(t) dt dx → H 𝓜f(1 - s)` as `R → ∞`.

## References

* Yu. A. Brychkov, O. I. Marichev, N. V. Savischenko, *Handbook of Mellin Transforms*, CRC Press,
  2019, Appendix I, relations 1–4, pp. 557–558, and the product-kernel formula, p. 559.
* R. B. Paris, D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University Press,
  2001, (3.1.11)–(3.1.15), pp. 83–84.

The proof is adapted from B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
`SFIT/Mellin/Relations.lean`.
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {h : ℝ → ℂ} {f : ℝ → E} {s : ℂ}
  {R t : ℝ}

/-- The kernel `x^{s-1} h(xt) f(t)` is integrable on `(0, R] × (0, ∞)` when its norm is. -/
private lemma integrable_cpow_smul_kernel_smul
    (hh : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hdouble : Integrable (Function.uncurry fun x t : ℝ ↦ x ^ (s.re - 1) * ‖h (x * t) • f t‖)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0)))) :
    Integrable (Function.uncurry fun x t : ℝ ↦ (x : ℂ) ^ (s - 1) • h (x * t) • f t)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0))) := by
  have hmul : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 * p.2)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0))) (volume.restrict (Ioi 0)) := by
    refine .prod_of_right (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (Measure.quasiMeasurePreserving_smul volume hx.1.ne').restrict fun t ht ↦ mul_pos hx.1 ht
  have hpow : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1))
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0))) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  refine hdouble.congr' (hpow.smul
    ((hh.comp_quasiMeasurePreserving hmul).smul hf.comp_snd)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp
  rw [Function.uncurry_def, Function.uncurry_def, norm_smul,
    norm_cpow_eq_rpow_re_of_pos hp.1, norm_mul, norm_norm, Real.norm_of_nonneg
    (Real.rpow_nonneg hp.1.le _), sub_re, one_re]

/-- For `t > 0`, restricting `h` to `(0, Rt]` restricts `x ↦ h(xt)` to `(0, R]`. -/
private lemma indicator_Ioc_comp_mul_right (h : ℝ → ℂ) (R : ℝ) (ht : 0 < t) :
    (fun x ↦ (Ioc 0 (R * t)).indicator h (x * t)) = (Ioc 0 R).indicator fun x ↦ h (x * t) := by
  ext x
  simp only [indicator_apply, mem_Ioc, mul_pos_iff_of_pos_right ht, mul_le_mul_iff_left₀ ht]

/-- The scaling `y = x t`: for `t > 0` and `R ≥ 0`,
`∫₀^R x^{s-1} h(xt) v dx = (t^{-s} ∫₀^{Rt} y^{s-1} h(y) dy) v`. -/
private lemma setIntegral_cpow_smul_kernel_smul [CompleteSpace E] (h : ℝ → ℂ) (s : ℂ)
    (v : E) (hR : 0 ≤ R) (ht : 0 < t) :
    ∫ x in Ioc 0 R, (x : ℂ) ^ (s - 1) • h (x * t) • v =
      ((t : ℂ) ^ (-s) * ∫ y in (0 : ℝ)..R * t, (y : ℂ) ^ (s - 1) * h y) • v := by
  have hscale := mellin_comp_mul_right ((Ioc 0 (R * t)).indicator h) s ht
  rw [indicator_Ioc_comp_mul_right h R ht,
    mellin_indicator_of_subset_Ioi _ measurableSet_Ioc Ioc_subset_Ioi_self,
    mellin_indicator_of_subset_Ioi _ measurableSet_Ioc Ioc_subset_Ioi_self] at hscale
  simp only [smul_eq_mul] at hscale
  simp only [smul_smul]
  rw [integral_smul_const, hscale, intervalIntegral.integral_of_le (mul_nonneg hR ht.le)]

/-- If `x^{s-1} h(xt)` is integrable on every `(0, R]` for one `t > 0`, and the partial integrals
`∫₀^R y^{s-1} h(y) dy` converge as `R → ∞`, then these are bounded. -/
private lemma exists_norm_partialMellin_le {H : ℂ} (ht : 0 < t)
    (hint : ∀ R : ℝ, 0 < R → IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * h (x * t)) (Ioc 0 R))
    (hH : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * h y) atTop (𝓝 H)) :
    ∃ C, ∀ R, 0 ≤ R → ‖∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * h y‖ ≤ C := by
  refine ContinuousOn.exists_forall_ge_norm_le_of_tendsto (fun R (hR : 0 ≤ R) ↦ ?_) hH
  have hR1 : 0 < R + 1 := by linarith
  -- undo the scaling `y = x t`
  have hii : IntervalIntegrable (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) * h y) volume 0 (R + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR1.le]
    have hscale : MellinConvergent (fun x ↦ (Ioc 0 (R + 1)).indicator h (x * t)) s := by
      rw [← div_mul_cancel₀ (R + 1) ht.ne', indicator_Ioc_comp_mul_right h _ ht,
        mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioc Ioc_subset_Ioi_self]
      exact hint _ (div_pos hR1 ht)
    exact (mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioc
      Ioc_subset_Ioi_self).mp ((MellinConvergent.comp_mul_left ht).mp
        (by simpa only [mul_comm t] using hscale))
  refine ((intervalIntegral.continuousOn_primitive_interval' hii left_mem_uIcc) R
    (mem_uIcc_of_le hR (lt_add_one R).le)).mono_of_mem_nhdsWithin ?_
  rw [uIcc_of_le hR1.le, ← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one R))

/-- If `x^{s-1} h(xt) f(t)` is integrable on `(0, R] × (0, ∞)` for every `R > 0`, and the partial
integrals `∫₀^R y^{s-1} h(y) dy` converge as `R → ∞`, then these are bounded wherever `f(t) ≠ 0`,
uniformly in `R` and in almost every `t`. -/
private lemma exists_ae_norm_partialMellin_mul_le {H : ℂ}
    (hint : ∀ R : ℝ, 0 < R → Integrable
      (Function.uncurry fun x t : ℝ ↦ (x : ℂ) ^ (s - 1) • h (x * t) • f t)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0))))
    (hH : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * h y) atTop (𝓝 H)) :
    ∃ C, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ R > 0,
      ‖∫ y in (0 : ℝ)..R * t, (y : ℂ) ^ (s - 1) * h y‖ * ‖f t‖ ≤ C * ‖f t‖ := by
  by_cases hf0 : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), f t = 0
  · exact ⟨0, hf0.mono fun t ht R _ ↦ by simp [ht]⟩
  -- one `t` with `f t ≠ 0` and integrable sections gives the integrability of the kernel
  have hsec : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ n : ℕ,
      IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • h (x * t) • f t) (Ioc 0 (n + 1)) :=
    ae_all_iff.mpr fun n ↦ (hint (n + 1) n.cast_add_one_pos).prod_left_ae
  obtain ⟨t, hft, hsect, ht⟩ := ((not_eventually.mp hf0).and_eventually
    (hsec.and (ae_restrict_mem measurableSet_Ioi))).exists
  obtain ⟨C, hC⟩ := exists_norm_partialMellin_le (t := t) ht (fun R _ ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine (integrable_smul_const hft).mp ?_
    simpa only [smul_smul, IntegrableOn] using
      (hsect n).mono_set (Ioc_subset_Ioc_right (by linarith))) hH
  refine ⟨C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht R hR
  exact mul_le_mul_of_nonneg_right (hC _ (mul_pos hR ht).le) (norm_nonneg _)

/-- **Improper product kernels.** Let `∫₀^R y^{s-1} h(y) dy → H` as `R → ∞`, let `f` be Mellin
convergent at `1 - s`, and let `x^{Re s - 1} ‖h(xt) f(t)‖` be integrable on `(0, R] × (0, ∞)` for
every `R > 0`. Then `∫₀^R x^{s-1} ∫₀^∞ h(xt) f(t) dt dx → H 𝓜f(1 - s)` as `R → ∞`. -/
theorem tendsto_mellin_integral_kernel_mul {H : ℂ}
    (hh : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hH : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * h y) atTop (𝓝 H))
    (hf : MellinConvergent f (1 - s))
    (hdouble : ∀ R > 0, Integrable
      (Function.uncurry fun x t : ℝ ↦ x ^ (s.re - 1) * ‖h (x * t) • f t‖)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0)))) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) • ∫ t in Ioi 0, h (x * t) • f t)
      atTop (𝓝 (H • mellin f (1 - s))) := by
  by_cases hE : CompleteSpace E
  swap
  -- integrals with values in an incomplete space are `0` by convention
  · simp [mellin, intervalIntegral, integral_of_not_completeSpace hE]
  have hfm := hf.locallyIntegrableOn.aestronglyMeasurable
  have hint (R : ℝ) (hR : 0 < R) := integrable_cpow_smul_kernel_smul hh hfm (hdouble R hR)
  obtain ⟨C, hC⟩ := exists_ae_norm_partialMellin_mul_le hint hH
  -- Fubini's theorem and the scaling `y = x t`
  have hfub (R : ℝ) (hR : 0 < R) :
      ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) • ∫ t in Ioi 0, h (x * t) • f t =
        ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ (-s) *
          ∫ y in (0 : ℝ)..R * t, (y : ℂ) ^ (s - 1) * h y) • f t := by
    simp only [intervalIntegral.integral_of_le hR.le, ← integral_smul]
    rw [integral_integral_swap (hint R hR)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      setIntegral_cpow_smul_kernel_smul h s (f t) hR.le ht
  have hlim : ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ (-s) * H) • f t = H • mellin f (1 - s) := by
    rw [mellin, ← integral_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [smul_smul, mul_comm H, sub_sub_cancel_left]
  rw [← hlim]
  refine Tendsto.congr' ((eventually_gt_atTop 0).mono fun R hR ↦ (hfub R hR).symm) ?_
  -- dominated convergence
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ ↦ C * ‖(t : ℂ) ^ (1 - s - 1) • f t‖) ?_ ?_ (hf.norm.const_mul C) ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    refine (hint R hR).integral_prod_right.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact setIntegral_cpow_smul_kernel_smul h s (f t) hR.le ht
  · filter_upwards [eventually_gt_atTop 0] with R hR
    filter_upwards [hC] with t ht
    rw [sub_sub_cancel_left, mul_smul, norm_smul, norm_smul, norm_smul, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (ht R hR) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ((hH.comp (tendsto_id.atTop_mul_const ht)).const_mul _).smul_const _

end TauCeti
