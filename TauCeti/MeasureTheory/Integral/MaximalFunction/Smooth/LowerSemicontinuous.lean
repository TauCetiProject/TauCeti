/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.ConjugateExponent
import TauCeti.Analysis.Convolution.Convergence
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Lower semicontinuity of the smooth maximal function

Throughout, `μ` is an additive Haar measure on the Borel sets of a finite-dimensional real space.
This file proves that the smooth maximal function `M_φ f` of `TauCeti.smoothMaximalFunction` is
lower semicontinuous in the point, for `φ ∈ Lᵖ` and `f ∈ L^q` with conjugate exponents
`1 ≤ p, q ≤ ∞`, and, for essentially bounded `φ`, lower semicontinuous in `f` under `L¹`
convergence.

## Main results

* `MeasureTheory.MemLp.lowerSemicontinuous_smoothMaximalFunction`: `M_φ f` is lower semicontinuous
  if `φ ∈ Lᵖ` and `f ∈ L^q` for conjugate exponents `p` and `q`.
* `MeasureTheory.MemLp.measurable_smoothMaximalFunction`: hence `M_φ f` is measurable.
* `MeasureTheory.MemLp.smoothMaximalFunction_le_liminf`: `M_φ g x ≤ liminf M_φ (f i) x` for every
  `x`, if `φ` is essentially bounded, `∫⁻ ‖f i - g‖ₑ → 0` and `g` and eventually all `f i` are a.e.
  strongly measurable.
* `MeasureTheory.MemLp.lintegral_smoothMaximalFunction_le_liminf`:
  `∫⁻ M_φ g ≤ liminf ∫⁻ M_φ (f i)`, if moreover `g` is integrable.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III.
-/

public section

open MeasureTheory Module Filter ContinuousLinearMap
open scoped ENNReal Convolution Topology

namespace TauCeti

variable {E 𝕜 F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] {φ : E → 𝕜} {l : Filter ι}

/-- For an additive Haar measure `μ`, `φ ∈ Lᵖ` and `f ∈ L^q` with conjugate exponents
`1 ≤ p, q ≤ ∞`, the smooth maximal function `M_φ f` is lower semicontinuous. -/
theorem _root_.MeasureTheory.MemLp.lowerSemicontinuous_smoothMaximalFunction {p q : ℝ≥0∞}
    [p.HolderConjugate q] (hφ : MemLp φ p μ) {f : E → F} (hf : MemLp f q μ) :
    LowerSemicontinuous (smoothMaximalFunction μ φ f) := by
  rw [funext (smoothMaximalFunction_def μ φ f)]
  refine lowerSemicontinuous_biSup fun t ht ↦ ?_
  have hφt : MemLp (fun y ↦ (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • y)) p μ :=
    (hφ.comp_continuousLinearEquiv
      (ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ (inv_ne_zero ht.ne')))).const_smul _
  exact (hφt.continuous_convolution _ hf).eNorm.lowerSemicontinuous

/-- For an additive Haar measure `μ`, `φ ∈ Lᵖ` and `f ∈ L^q` with conjugate exponents
`1 ≤ p, q ≤ ∞`, the smooth maximal function `M_φ f` is measurable. -/
theorem _root_.MeasureTheory.MemLp.measurable_smoothMaximalFunction {p q : ℝ≥0∞}
    [p.HolderConjugate q] (hφ : MemLp φ p μ) {f : E → F} (hf : MemLp f q μ) :
    Measurable (smoothMaximalFunction μ φ f) :=
  (hφ.lowerSemicontinuous_smoothMaximalFunction hf).measurable

/-- **Pointwise lower semicontinuity of the smooth maximal function.** Let `μ` be an additive Haar
measure and `φ` essentially bounded. If `∫⁻ ‖f i - g‖ₑ → 0`, where `g` and eventually all `f i` are
a.e. strongly measurable, then `M_φ g x ≤ liminf M_φ (f i) x` for every `x`. -/
theorem _root_.MeasureTheory.MemLp.smoothMaximalFunction_le_liminf (hφ : MemLp φ ∞ μ)
    {f : ι → E → F} {g : E → F}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (hfg : Tendsto (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) l (𝓝 0)) (x : E) :
    smoothMaximalFunction μ φ g x ≤ liminf (fun i ↦ smoothMaximalFunction μ φ (f i) x) l := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  obtain ⟨t, ht, hat⟩ := lt_smoothMaximalFunction_iff.1 ha
  have h := ((tendstoUniformly_convolution_right_of_tendsto_lintegral (lsmul 𝕜 𝕜)
    (hφ.aestronglyMeasurable.inv_pow_finrank_smul_comp_inv_smul t)
    (ae_norm_inv_pow_finrank_smul_comp_inv_smul_le (ae_le_lpNorm_exponent_top hφ) t)
    hf hg hfg).tendsto_at x).eNorm
  exact le_liminf_of_le (by isBoundedDefault) ((h.eventually (lt_mem_nhds hat)).mono fun i hi ↦
    hi.le.trans (eNorm_convolution_le_smoothMaximalFunction μ φ (f i) x ht))

/-- **Fatou's lemma for the smooth maximal function.** Let `μ` be an additive Haar measure and `φ`
essentially bounded. If `∫⁻ ‖f i - g‖ₑ → 0` along any filter, where `g` is integrable and eventually
all `f i` are a.e. strongly measurable, then `∫⁻ M_φ g ≤ liminf ∫⁻ M_φ (f i)`. -/
theorem _root_.MeasureTheory.MemLp.lintegral_smoothMaximalFunction_le_liminf
    (hφ : MemLp φ ∞ μ) {f : ι → E → F} {g : E → F}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hg : Integrable g μ)
    (hfg : Tendsto (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) l (𝓝 0)) :
    ∫⁻ x, smoothMaximalFunction μ φ g x ∂μ ≤
      liminf (fun i ↦ ∫⁻ x, smoothMaximalFunction μ φ (f i) x ∂μ) l := by
  classical
  have hint : ∀ᶠ i in l, Integrable (f i) μ := by
    filter_upwards [hf, hfg.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hi hlt
    have hsub : Integrable (fun y ↦ f i y - g y) μ :=
      ⟨hi.fun_sub hg.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 hlt⟩
    exact (hsub.add hg).congr (.of_forall fun y ↦ by simp)
  -- Fatou's lemma needs a countably generated filter: pass from `l` to the larger filter `l'`.
  let l' := comap (fun i ↦ ∫⁻ y, ‖f i y - g y‖ₑ ∂μ) (𝓝 0) ⊓ 𝓟 {i | Integrable (f i) μ}
  have hl : l ≤ l' := le_inf hfg.le_comap (le_principal_iff.2 hint)
  refine le_trans ?_ (liminf_le_liminf_of_le hl)
  -- It also needs measurability for every `i`: replace the `f i` that are not integrable by `0`.
  let v (i : ι) : E → F := if Integrable (f i) μ then f i else 0
  have hv (i : ι) : Integrable (v i) μ := by by_cases h : Integrable (f i) μ <;> simp [v, h]
  have hvf : ∀ᶠ i in l', v i = f i :=
    mem_inf_of_right (mem_principal.2 fun i (hi : Integrable (f i) μ) ↦ by simp [v, hi])
  calc ∫⁻ x, smoothMaximalFunction μ φ g x ∂μ
      ≤ ∫⁻ x, liminf (fun i ↦ smoothMaximalFunction μ φ (v i) x) l' ∂μ :=
        lintegral_mono fun x ↦ hφ.smoothMaximalFunction_le_liminf
          (.of_forall fun i ↦ (hv i).aestronglyMeasurable) hg.aestronglyMeasurable
          ((tendsto_comap.mono_left inf_le_left).congr' (hvf.mono fun i hi ↦ by simp only [hi])) x
    _ ≤ liminf (fun i ↦ ∫⁻ x, smoothMaximalFunction μ φ (v i) x ∂μ) l' :=
        lintegral_liminf_le fun i ↦
          hφ.measurable_smoothMaximalFunction (memLp_one_iff_integrable.2 (hv i))
    _ = liminf (fun i ↦ ∫⁻ x, smoothMaximalFunction μ φ (f i) x ∂μ) l' :=
        liminf_congr (hvf.mono fun i hi ↦ by simp only [hi])

end TauCeti
