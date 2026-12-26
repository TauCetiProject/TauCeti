/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Convolution
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Almost-everywhere convergence of logarithmic Haar averages

For a bounded Haar block generator, average the shifts over the binary grid and integrate
the base scale against `dr/r` on `[1, 2]`. The limit exists almost everywhere as the two
integer cutoffs move independently. In particular this applies to Petermichl's generator,
whose logarithmic average represents the Hilbert principal value up to cutoff errors.

The uniform maximal estimate `eLpNorm_iSup_eNorm_sum_dyadic_convolution_le` controls
the whole family of windows before integration in the scale variable. As in
`exists_tendsto_eLpNorm_ae_tendsto_sum_dyadic_convolution`, this gives an integrable
majorant on almost every fibre, even for nonseparable Banach targets.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1, proof of Theorem 5.1.13.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Convolution

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} {A B : ℝ≥0} {d : ℕ} {c : ℕ → ℝ} {k : ℝ → ℝ} {f : ℝ → X}

omit [CompleteSpace X] in
/-- Joint strong measurability in position and base scale of a dyadic correlation sum.
The dilation formula is interpreted with the totalized inverse at scale zero. -/
@[fun_prop]
theorem stronglyMeasurable_sum_dyadic_convolution (hk : Measurable k)
    (hf : AEStronglyMeasurable f volume) (s : Finset ℤ) :
    StronglyMeasurable (fun z : ℝ × ℝ ↦ ∑ j ∈ s,
      ((fun t ↦ ((2 : ℝ) ^ j * z.2)⁻¹ * shiftCorrelation k
        (t / ((2 : ℝ) ^ j * z.2))) ⋆ f) z.1) := by
  refine Finset.stronglyMeasurable_fun_sum s fun j _ ↦ ?_
  have hφ := (stronglyMeasurable_shiftCorrelation hk.stronglyMeasurable).measurable
  have hm : StronglyMeasurable (fun z : (ℝ × ℝ) × ℝ ↦
      (((2 : ℝ) ^ j * z.1.2)⁻¹ * shiftCorrelation k
        (z.2 / ((2 : ℝ) ^ j * z.1.2))) • hf.mk f (z.1.1 - z.2)) :=
    (Measurable.stronglyMeasurable (by fun_prop)).smul
      (hf.stronglyMeasurable_mk.comp_measurable (by fun_prop))
  simp_rw [convolution_congr _ (ae_eq_refl _) hf.ae_eq_mk, convolution_def,
    ContinuousLinearMap.lsmul_apply]
  exact hm.integral_prod_right'

/-- Logarithmic averages of consecutive dyadic correlation convolutions converge
almost everywhere for independent fine and coarse cutoffs. The averaging uses `dr/r`,
of total mass `log 2` on the doubling interval. -/
theorem ae_exists_tendsto_integral_inv_smul_sum_dyadic_convolution
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
    (hB : UMD.RandomBound X true p B) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hf : MemLp f p volume) :
    ∀ᵐ x, ∃ y : X, Tendsto (fun q : ℤ × ℤ ↦
      ∫ r in (1 : ℝ)..2, r⁻¹ • ∑ j ∈ Finset.Ico q.1 q.2,
        ((fun t ↦ ((2 : ℝ) ^ j * r)⁻¹ * shiftCorrelation k
          (t / ((2 : ℝ) ^ j * r))) ⋆ f) x)
      (atBot ×ˢ atTop) (𝓝 y) := by
  let ν := volume.restrict (Ioc (1 : ℝ) 2)
  let S (q : ℤ × ℤ) (z : ℝ × ℝ) := ∑ j ∈ Finset.Ico q.1 q.2,
    ((fun t ↦ ((2 : ℝ) ^ j * z.2)⁻¹ * shiftCorrelation k
      (t / ((2 : ℝ) ^ j * z.2))) ⋆ f) z.1
  have hm (q) : StronglyMeasurable (S q) := stronglyMeasurable_sum_dyadic_convolution
    (measurable_of_eq_sum_haarStep hk) hf.aestronglyMeasurable _
  have hr : ∀ᵐ r ∂ν, 1 < r := (ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ h.1
  have ht : ∀ᵐ x, ∀ᵐ r ∂ν, ∃ y, Tendsto (fun q ↦ S q (x, r)) (atBot ×ˢ atTop) (𝓝 y) := by
    apply (Measure.ae_ae_comm (StronglyMeasurable.measurableSet_exists_tendsto hm)).2
    filter_upwards [hr] with r h
    obtain ⟨g, -, -, -, hg⟩ := exists_tendsto_eLpNorm_ae_tendsto_sum_dyadic_convolution
      hk hc hA hB hp hp_top hf (zero_lt_one.trans h)
    exact hg.mono fun x hx ↦ ⟨g x, hx⟩
  have hmax : ∀ᵐ x, (∫⁻ r, ⨆ q, ‖S q (x, r)‖ₑ ∂ν) < ∞ := by
    apply ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans hp).ne'
    have hb := eLpNorm_lintegral_mul_le_of_eLpNorm_le (μ := volume) (ν := ν)
      (K := fun x r ↦ ⨆ q, ‖S q (x, r)‖ₑ) (f := fun _ ↦ 1) aemeasurable_const
      (Measurable.iSup fun q ↦ (hm q).eNorm).aemeasurable hp.le
      (C := 2 * (p / (p - 1)) * (A * B : ℝ≥0) * eLpNorm f p volume)
      (hr.mono fun r h ↦ by
        simpa only [iSup_prod, S] using eLpNorm_iSup_eNorm_sum_dyadic_convolution_le
          hk hc hA hB hp hp_top hf (zero_lt_one.trans h))
    simp only [one_mul, lintegral_one] at hb
    have : p - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
    exact ne_top_of_le_ne_top (by finiteness) hb
  filter_upwards [ht, hmax] with x hx hfin
  have hsm (q) : AEStronglyMeasurable (fun r ↦ S q (x, r)) ν :=
    ((hm q).comp_measurable measurable_prodMk_left).aestronglyMeasurable
  let g (r : ℝ) := limUnder (atBot ×ˢ atTop) (fun q ↦ S q (x, r))
  refine ⟨∫ r, r⁻¹ • g r ∂ν, ?_⟩
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (F := fun q (r : ℝ) ↦ r⁻¹ • S q (x, r)) (f := fun r ↦ r⁻¹ • g r)
    (fun r ↦ (⨆ q, ‖S q (x, r)‖ₑ).toReal)
    (.of_forall fun q ↦ measurable_inv.aestronglyMeasurable.smul (hsm q))
    (.of_forall fun q ↦ by
      filter_upwards [hr, ae_norm_le_toReal_iSup_eNorm hsm hfin.ne q] with r h hb
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h.le)).trans hb)
    (integrable_toReal_iSup_eNorm hsm hfin.ne)
    (hx.mono fun r h ↦ (tendsto_nhds_limUnder h).const_smul _)
  simpa only [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hlim

end TauCeti
