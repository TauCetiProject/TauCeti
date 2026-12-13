/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mixed-window Moyal identity and weak STFT reconstruction

Plancherel applies to the windowed product for almost every position. Integrating over
positions gives Moyal's identity, with conjugate-linearity in the window. The resulting
bounded analysis map has a Hilbert adjoint implementing weak synthesis.
See Gröchenig, *Foundations of Time-Frequency Analysis*, Theorem 3.2.1.
-/

public section

noncomputable section

open MeasureTheory Complex TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

private def kernel (g f : H) (z : E × E) := f z.2 * conj (g (z.2 - z.1))

private theorem memLp_kernel (g f : H) : MemLp (kernel g f) 2 := by
  have hg := (Lp.memLp g).star.comp_measurePreserving volume.measurePreserving_neg
  have ht : MemLp (fun z : E × E ↦ f z.1 * star (g (-z.2))) 2 (volume.prod volume) :=
    (Lp.memLp f).mul_prod hg
  unfold kernel
  rw [Measure.volume_eq_prod E E]
  simpa only [Function.comp_def, neg_sub, starRingEnd_apply] using
    ht.comp_measurePreserving (measurePreserving_prod_sub_swap volume volume)

/-- Square integrability of the pointwise STFT for product Euclidean volume. -/
theorem memLp_stft (g f : H) : MemLp (stft g f) 2 := by
  have hm := (continuous_stft g f).aestronglyMeasurable (μ := volume)
  have hk := memLp_kernel g f
  rw [hm.memLp_two_iff_lintegral_enorm_sq_lt_top, ← eLpNorm_two_sq_eq_lintegral hm]
  apply ENNReal.pow_lt_top
  refine lt_of_eq_of_lt ?_ hk.eLpNorm_lt_top
  rw [Measure.volume_eq_prod E E, eLpNorm_prod_eq_eLpNorm_eLpNorm hm,
    eLpNorm_prod_eq_eLpNorm_eLpNorm hk.aestronglyMeasurable]
  apply eLpNorm_congr_ae
  filter_upwards [hk.ae_memLp_prod_right] with x hx
  simp_rw [stft_eq_fourier]
  exact (integrable_mul_conj_comp_sub g f x).eLpNorm_fourier_two_eq hx

private theorem integral_inner_stft_eq_kernel (h k g f : H) :
    ∫ z, ⟪stft h k z, stft g f z⟫_ℂ = ∫ z, ⟪kernel h k z, kernel g f z⟫_ℂ := by
  have h₁ := memLp_kernel h k
  have h₂ := memLp_kernel g f
  rw [Measure.volume_eq_prod E E, integral_prod _ ((memLp_stft h k).integrable_inner
    (𝕜 := ℂ) (memLp_stft g f)), integral_prod _ (h₁.integrable_inner (𝕜 := ℂ) h₂)]
  apply integral_congr_ae
  filter_upwards [h₁.ae_memLp_prod_right, h₂.ae_memLp_prod_right] with x hx hx'
  simp_rw [stft_eq_fourier]
  exact (integrable_mul_conj_comp_sub h k x).integral_inner_fourier_fourier hx
    (integrable_mul_conj_comp_sub g f x) hx'

/-- Mixed-window Moyal orthogonality. The order of the windows is reversed. -/
theorem integral_inner_stft (h k g f : H) :
    ∫ z, ⟪stft h k z, stft g f z⟫_ℂ = ⟪k, f⟫_ℂ * ⟪g, h⟫_ℂ := by
  rw [integral_inner_stft_eq_kernel]
  let F (z : E × E) := ⟪k z.1, f z.1⟫_ℂ * ⟪g (-z.2), h (-z.2)⟫_ℂ
  have hF : Integrable F := ((Lp.memLp k).integrable_inner (𝕜 := ℂ) (Lp.memLp f)).mul_prod
    (volume.measurePreserving_neg.integrable_comp_of_integrable
      ((Lp.memLp g).integrable_inner (𝕜 := ℂ) (Lp.memLp h)))
  have hm : MeasurePreserving (fun z : E × E ↦ (z.2, z.1 - z.2)) volume volume :=
    measurePreserving_prod_sub_swap volume volume
  calc
    _ = ∫ z : E × E, F (z.2, z.1 - z.2) := by
      apply integral_congr_ae
      exact .of_forall fun z ↦ by simp [F, kernel, RCLike.inner_apply]; ring
    _ = ∫ z, F z := by
      have hmeas : AEStronglyMeasurable F _ := hm.map_eq.symm ▸ hF.1
      rw [← integral_map hm.measurable.aemeasurable hmeas, hm.map_eq]
    _ = _ := by
      rw [L2.inner_def, L2.inner_def]
      rw [← integral_neg_eq_self (fun t ↦ ⟪g t, h t⟫_ℂ) volume]
      exact integral_prod_mul (μ := volume) (ν := volume) (fun t ↦ ⟪k t, f t⟫_ℂ)
        (fun t ↦ ⟪g (-t), h (-t)⟫_ℂ)

private theorem inner_toLp_stft (h k g f : H) :
    ⟪(memLp_stft h k).toLp _, (memLp_stft g f).toLp _⟫_ℂ = ⟪k, f⟫_ℂ * ⟪g, h⟫_ℂ :=
  (L2.toLp_inner_of_ae_eq (𝕜 := ℂ) (memLp_stft h k) (memLp_stft g f).coeFn_toLp).trans
    (integral_inner_stft h k g f)

private theorem norm_toLp_stft (g f : H) : ‖(memLp_stft g f).toLp _‖ = ‖g‖ * ‖f‖ := by
  have h := inner_toLp_stft g f g f
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  nlinarith [norm_nonneg ((memLp_stft g f).toLp _), mul_nonneg (norm_nonneg g) (norm_nonneg f)]

/-- STFT analysis with a fixed window, as a bounded linear map into phase-space L². -/
def analysis (g : H) : H →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_stft g f).toLp _
      map_add' := fun f k ↦ by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        exact .of_forall fun z ↦ by simp [stft_add_right]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        exact .of_forall fun z ↦ by simp }
    ‖g‖ fun f ↦ (norm_toLp_stft g f).le

/-- The analysis map is represented by the continuous pointwise coefficient. -/
theorem coeFn_analysis (g f : H) : ⇑(analysis g f) =ᵐ[volume] stft g f :=
  (memLp_stft g f).coeFn_toLp

/-- Analysis is additive in its window. -/
theorem analysis_add (g h : H) : analysis (g + h) = analysis g + analysis h := by
  ext f : 1
  apply Lp.ext
  filter_upwards [coeFn_analysis (g + h) f, Lp.coeFn_add (analysis g f) (analysis h f),
    coeFn_analysis g f, coeFn_analysis h f] with z hsum hadd hg hh
  simp only [add_apply, hsum, hadd, Pi.add_apply, hg, hh, stft_add_left]

/-- Scaling the window scales the analysis operator by the conjugate scalar. -/
@[simp] theorem analysis_smul (c : ℂ) (g : H) : analysis (c • g) = conj c • analysis g := by
  ext f : 1
  apply Lp.ext
  filter_upwards [coeFn_analysis (c • g) f, Lp.coeFn_smul (conj c) (analysis g f),
    coeFn_analysis g f] with z hscaled hsmul hg
  simp only [smul_apply, hscaled, hsmul, Pi.smul_apply, smul_eq_mul, hg,
    stft_smul_left]

/-- Analysis scales the signal norm by the window norm. -/
@[simp] theorem norm_analysis (g f : H) : ‖analysis g f‖ = ‖g‖ * ‖f‖ := norm_toLp_stft g f

/-- A unit window gives an isometric analysis operator. -/
theorem isometry_analysis {g : H} (hg : ‖g‖ = 1) : Isometry (analysis g) :=
  AddMonoidHomClass.isometry_of_norm _ fun f ↦ by simp [hg]

@[simp] theorem analysis_zero : analysis (0 : H) = 0 := by
  ext f : 1
  exact norm_eq_zero.mp (by simp)

/-- Moyal orthogonality for the bundled analysis operators. -/
theorem inner_analysis (h k g f : H) :
    ⟪analysis h k, analysis g f⟫_ℂ = ⟪k, f⟫_ℂ * ⟪g, h⟫_ℂ := inner_toLp_stft h k g f

/-- Weak synthesis against an arbitrary test signal. -/
theorem inner_adjoint_analysis (g k : H) (F : K) :
    ⟪k, (analysis g).adjoint F⟫_ℂ = ∫ z, ⟪stft g k z, F z⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact L2.toLp_inner_of_ae_eq (memLp_stft g k) (Filter.EventuallyEq.refl _ ⇑F)

/-- Mixed-window reconstruction by synthesis after analysis. -/
theorem adjoint_analysis_analysis (g h f : H) :
    (analysis h).adjoint (analysis g f) = ⟪g, h⟫_ℂ • f := by
  apply ext_inner_left ℂ
  intro k
  rw [ContinuousLinearMap.adjoint_inner_right, inner_analysis, inner_smul_right, mul_comm]

/-- A nonzero window pairing yields a left inverse for analysis after rescaling synthesis. -/
theorem inv_inner_smul_adjoint_analysis_analysis (g h f : H) (hgh : ⟪g, h⟫_ℂ ≠ 0) :
    (⟪g, h⟫_ℂ)⁻¹ • (analysis h).adjoint (analysis g f) = f := by
  simp [adjoint_analysis_analysis, smul_smul, hgh]

end TauCeti.TimeFrequencyAnalysis
