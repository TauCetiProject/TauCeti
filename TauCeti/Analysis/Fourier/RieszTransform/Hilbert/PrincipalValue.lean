/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Truncation
import TauCeti.Analysis.Fourier.Multiplier.Measure
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Hilbert principal values on the inverse Fourier core

For integrable complex Banach-valued frequency data `a`, the annular Hilbert integrals of `𝓕⁻ a`
converge uniformly on the whole real line to `𝓕⁻ (fun ξ ↦ rieszSymbol 1 ξ • a ξ)`.
The inner cutoff tends to zero through positive values and the outer cutoff tends to infinity,
independently. Thus the principal value on this core has symbol `-i sign ξ`, including the
normalizing factor `1 / π` and the sign of the Hilbert transform.

No spatial integrability, UMD assumption, or bounded extension on `Lᵖ` is needed. The frequency
data multiplied by the truncated symbols converge in `L¹`; the Fourier integral then gives
uniform spatial convergence. The finite-cutoff identity is stated with the strict annulus
used in the principal value.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.1–5.2.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {a : ℝ → E}

omit [CompleteSpace E] in
/-- Every finite positive annulus gives an integrable Hilbert integrand for inverse transforms
of integrable frequency data, even when the spatial function is not integrable. -/
theorem integrableOn_hilbertKernel_fourierInv {ε R : ℝ} (hε : 0 < ε)
    (ha : Integrable a) (x : ℝ) :
    IntegrableOn (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ) • 𝓕⁻ a (x - t))
      {t | ε < |t| ∧ |t| < R} := by
  have hi : Integrable (fun t ↦ truncatedHilbertKernel ε R t • 𝓕⁻ a (x - t)) :=
    (integrable_truncatedHilbertKernel hε).smul_bdd (∫ ξ, ‖a ξ‖)
      (ha.continuous_fourierInv.comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [Real.fourierInv_eq_fourier_neg]
        exact Real.norm_fourier_le_integral_norm a _)
  apply hi.integrableOn.congr_fun
  · intro t ht
    simp [truncatedHilbertKernel_apply, ht.1.le, ht.2.le]
  · exact (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isOpen_lt continuous_abs continuous_const).measurableSet

/-- On the full inverse Fourier core, each annular Hilbert integral is multiplication by
the Fourier transform of the truncated Hilbert kernel. -/
theorem integral_hilbertKernel_fourierInv_eq {ε R : ℝ} (hε : 0 < ε)
    (ha : Integrable a) (x : ℝ) :
    (∫ t in {t | ε < |t| ∧ |t| < R}, (((Real.pi * t)⁻¹ : ℝ) : ℂ) • 𝓕⁻ a (x - t)) =
      𝓕⁻ (fun ξ ↦ 𝓕 (truncatedHilbertKernel ε R) ξ • a ξ) x := by
  have heq : (∫ t, truncatedHilbertKernel ε R t • 𝓕⁻ a (x - t)) =
      ∫ t in {t | ε < |t| ∧ |t| < R},
        (((Real.pi * t)⁻¹ : ℝ) : ℂ) • 𝓕⁻ a (x - t) := by
    calc
      _ = ∫ t, ({t | ε < |t| ∧ |t| < R}.indicator
          (fun t ↦ (((Real.pi * t)⁻¹ : ℝ) : ℂ))) t • 𝓕⁻ a (x - t) :=
        integral_congr_ae ((truncatedHilbertKernel_ae_eq_indicator ε R).mono
          fun t ht ↦ by rw [ht])
      _ = _ := by
        rw [← indicator_smul_left, integral_indicator]
        exact (isOpen_lt continuous_const continuous_abs).measurableSet.inter
          (isOpen_lt continuous_abs continuous_const).measurableSet
  rw [← heq]
  simpa only [Real.fourier_eq] using
    integral_smul_fourierInv_eq (integrable_truncatedHilbertKernel hε) ha x

omit [CompleteSpace E] in
/-- Multiplication of integrable frequency data by the truncated Hilbert symbols converges
in `L¹` to multiplication by `-i sign ξ`, with independent inner and outer cutoffs. -/
theorem tendsto_eLpNorm_fourier_truncatedHilbertKernel_smul_sub (ha : Integrable a) :
    Tendsto (fun q : ℝ × ℝ ↦ eLpNorm
      ((fun ξ ↦ 𝓕 (truncatedHilbertKernel q.1 q.2) ξ • a ξ) -
        fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ) 1 volume)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  have hpos : ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < q.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  refine tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.one_ne_top
    (hpos.mono fun q hq ↦
      (integrable_truncatedHilbertKernel hq).continuous_fourier.aestronglyMeasurable.smul ha.1)
    (memLp_one_iff_integrable.2 ha) (C := 3) (hpos.mono fun q hq ↦ ?_)
    (.of_forall fun ξ ↦ ?_)
  · filter_upwards [] with ξ
    have hnorm : ‖𝓕 (truncatedHilbertKernel q.1 q.2) ξ - rieszSymbol (1 : ℝ) ξ‖ ≤ 3 := by
      have h := norm_fourier_truncatedHilbertKernel_le (R := q.2) hq ξ
      have h' : ‖rieszSymbol (1 : ℝ) ξ‖ ≤ 1 := by
        simpa only [norm_one] using norm_rieszSymbol_le (1 : ℝ) ξ
      exact (norm_sub_le _ _).trans (by linarith)
    rw [← sub_smul, eNorm_smul]
    gcongr
    simpa using ENNReal.ofReal_le_ofReal hnorm
  · simpa only [rieszSymbol_real, one_mul] using
      (tendsto_fourier_truncatedHilbertKernel ξ).smul_const (a ξ)

/-- The principal-value Hilbert transform of an inverse transform of integrable Banach-valued
data is its multiplier with symbol `-i sign ξ`. Convergence is uniform in the spatial variable,
as the two cutoffs tend independently to zero and infinity. -/
theorem tendstoUniformly_integral_hilbertKernel_fourierInv (ha : Integrable a) :
    TendstoUniformly (fun q : ℝ × ℝ ↦ fun x : ℝ ↦
      ∫ t in {t | q.1 < |t| ∧ |t| < q.2},
        (((Real.pi * t)⁻¹ : ℝ) : ℂ) • 𝓕⁻ a (x - t))
      (𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ)) (𝓝[>] 0 ×ˢ atTop) := by
  rw [EMetric.tendstoUniformly_iff]
  intro δ hδ
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    (tendsto_eLpNorm_fourier_truncatedHilbertKernel_smul_sub ha).eventually
      (gt_mem_nhds hδ)] with q hq hδq x
  rw [integral_hilbertKernel_fourierInv_eq hq ha x, edist_comm, eDist_eq_eNorm_sub]
  have hqa : Integrable (fun ξ ↦ 𝓕 (truncatedHilbertKernel q.1 q.2) ξ • a ξ) :=
    ha.bdd_smul 2 (integrable_truncatedHilbertKernel hq).continuous_fourier.aestronglyMeasurable
      (.of_forall (norm_fourier_truncatedHilbertKernel_le (R := q.2) hq))
  exact (hqa.continuous_fourierInv.continuousAt.enorm_sub_fourierInv_apply_le_eLpNorm_sub
    Filter.EventuallyEq.rfl _).trans_lt hδq

end TauCeti
