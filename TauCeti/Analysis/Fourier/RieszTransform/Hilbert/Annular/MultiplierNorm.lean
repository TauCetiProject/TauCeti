/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Annular.AlmostEverywhere
public import TauCeti.Analysis.Fourier.Multiplier.RealSchwartz.Tensor
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.MeasureTheory.Function.LpSeminorm.AeEq

/-!
# The real principal-value norm of the Hilbert transform

The Hilbert multiplier norm on the Gaussian complexification of a real UMD space is the
optimal bound for the real principal value. This identifies the Hilbert factor in real
multiplier estimates without a change of constant. The principal value uses independent
cutoffs and requires both norm and almost-everywhere convergence for every representative.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.1–5.3.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- On a real UMD space the infimum of all admissible principal-value bounds equals
the Hilbert multiplier norm on the Gaussian complexification at the same exponent. -/
theorem fourierMultiplierNorm_hilbert_gaussianComplexification_eq_iInf
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] (hp : 1 < p) (hX : UMD.beta ℝ X p ≠ ∞) :
    fourierMultiplierNorm p (fun ξ ↦ rieszSymbol (1 : ℝ) ξ •
        ContinuousLinearMap.id ℂ (GaussianComplexification p X)) =
      ⨅ (C : ℝ≥0) (_ : ∀ f : ℝ → X, MemLp f p volume →
        ∃ g : ℝ → X, MemLp g p volume ∧ eLpNorm g p volume ≤ C * eLpNorm f p volume ∧
          Tendsto (fun u : ℝ × ℝ ↦ eLpNorm ((fun x ↦
            ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t)) - g) p volume)
            (𝓝[>] 0 ×ˢ atTop) (𝓝 0) ∧
          ∀ᵐ x, Tendsto (fun u : ℝ × ℝ ↦
            ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t))
            (𝓝[>] 0 ×ˢ atTop) (𝓝 (g x))), (C : ℝ≥0∞) := by
  have ht : p ≠ ∞ := Fact.out
  have hr := (UMD.cubeBound_beta_toNNReal hX).randomBound hp.le ht
  obtain ⟨H, -, -, hH, hlim⟩ :=
    exists_real_hilbertTransform_tendsto_annularIntegralLp hp (hr false) (hr true)
  have hb := fourierMultiplierBound_hilbert_two_mul_of_randomBound
    (hr false).gaussianComplexification (hr true).gaussianComplexification ht
  rw [← H.enorm_eq_fourierMultiplierNorm_of_real_schwartz_smul
    (hb.norm_le.trans_lt ENNReal.coe_lt_top).ne
    (.of_forall fun ξ ↦ by simp [rieszSymbol_neg_right]) hH]
  have hp0 := (zero_lt_one.trans hp).ne'
  apply le_antisymm
  · refine le_iInf₂ fun C hC ↦ H.opENorm_le_bound fun f ↦ ?_
    obtain ⟨g, -, hg, hfg, -⟩ := hC f (Lp.memLp f)
    rw [Lp.eNorm_def, Lp.eNorm_def,
      eLpNorm_congr_ae (ae_eq_of_tendsto_eLpNorm_sub hp0 le_rfl (hlim f) hfg)]
    exact hg
  · refine iInf₂_le_of_le ‖H‖₊ ?_ le_rfl
    intro f hf
    have hu : Tendsto (fun u : ℝ × ℝ ↦ eLpNorm ((fun x ↦
        ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t)) -
        (H (hf.toLp f) : ℝ → X)) p volume) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
      refine (hlim (hf.toLp f)).congr fun u ↦ ?_
      apply eLpNorm_congr_ae
      refine .of_forall fun x ↦ ?_
      simp only [Pi.sub_apply]
      exact congrArg (· - H (hf.toLp f) x) (integral_congr_ae
        (Filter.EventuallyEq.rfl.smul (ae_restrict_of_ae
          ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf.coeFn_toLp))))
    refine ⟨_, Lp.memLp (H (hf.toLp f)), ?_, hu,
      ae_tendsto_integral_hilbertKernel_of_tendstoInMeasure hp ht (hr false) (hr true) hf
        (tendstoInMeasure_of_tendsto_eLpNorm hp0 hu)⟩
    have hn := H.le_opENorm (hf.toLp f)
    rw [Lp.eNorm_def, Lp.eNorm_toLp] at hn
    exact hn

end TauCeti
