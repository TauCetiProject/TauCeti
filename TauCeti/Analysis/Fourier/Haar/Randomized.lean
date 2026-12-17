/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Localized
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Averaging
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Randomized reciprocal Haar cutoffs

The reciprocal Fourier transform of the even Haar correlation, restricted to the reference
band `(1/2, 1)`, has randomized multiplier bound at most nine times the Hilbert bound.
Each summand may have its own translation and nonzero signed dilation. The constant is
independent of the number of summands, so the estimate removes the smooth Haar factors
from randomized sharp frequency projections simultaneously on all dyadic bands.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemmas 5.3.21–5.3.23.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {ι X : Type*} [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- Independently affine copies of the reciprocal even Haar cutoff have randomized
multiplier bound `9 C` whenever the Hilbert multiplier has bound `C`. The slopes may be
negative and the bands may overlap. The estimate holds on the full inverse Fourier core,
including both endpoint exponents. -/
theorem FourierMultiplierBound.randomized_inv_fourier_shiftCorrelation_haarStep_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (c d : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo (1 / 2 : ℝ) 1).indicator (fun t ↦
        (𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ)) t)⁻¹ •
          ContinuousLinearMap.id ℂ X) (c i * ξ + d i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      (9 * C : ℝ≥0) * eLpNorm (fun z : ℝ × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  let φ : ℝ → ℂ := fun t ↦
    (𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ)) t)⁻¹
  have hd {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) : DifferentiableAt ℝ φ t :=
    differentiableAt_inv_fourier_shiftCorrelation_haarStep ht
  have hK (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) : ‖deriv φ t‖ ≤ 2 * Real.pi :=
    norm_deriv_inv_fourier_shiftCorrelation_haarStep_le ht
  have hi : IntegrableOn (deriv φ) (Icc (1 / 2 : ℝ) 1) :=
    Integrable.of_bound (aestronglyMeasurable_deriv φ _) (2 * Real.pi)
      (ae_restrict_of_forall_mem measurableSet_Icc hK)
  have hD : (∫ t in Icc (1 / 2 : ℝ) 1, ‖deriv φ t‖) ≤ Real.pi := by
    calc
      _ ≤ ∫ _t in Icc (1 / 2 : ℝ) 1, 2 * Real.pi :=
        integral_mono_ae hi.norm integrableOn_const
          (ae_restrict_of_forall_mem measurableSet_Icc hK)
      _ = Real.pi := by norm_num [setIntegral_const, Real.volume_real_Icc]; ring
  let D : ℝ≥0 := ⟨∫ t in Icc (1 / 2 : ℝ) 1, ‖deriv φ t‖,
    integral_nonneg fun _ ↦ norm_nonneg _⟩
  have hcost : ‖φ 1‖₊ + D ≤ 9 := by
    have hD' : (D : ℝ) ≤ Real.pi := hD
    have hM : ‖φ 1‖ ≤ Real.pi ^ 2 / 4 :=
      norm_inv_fourier_shiftCorrelation_haarStep_le (by norm_num)
    have hnum : ‖φ 1‖ + (D : ℝ) ≤ 9 := by
      nlinarith only [hD', hM, Real.pi_pos, Real.pi_lt_d2]
    exact_mod_cast hnum
  have hcoeff : (((‖φ 1‖₊ + D) * C : ℝ≥0) : ℝ≥0∞) ≤ (9 * C : ℝ≥0) := by
    exact_mod_cast mul_le_mul' hcost (le_refl C)
  exact (h.randomized_affine_cutoff_le (ν := ν) hp (by norm_num)
    (fun t ht ↦ (hd ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd (mem_Icc_of_Ioo ht)) hi c d hc g hg hgp).trans
      (mul_le_mul' hcoeff le_rfl)

/-- Sharp affine reference-band projections are bounded by the randomized inputs with
their even Haar factors applied. Only these cutoff inputs need belong to `Lᵖ`; the
original inverse Fourier transforms need not. -/
theorem FourierMultiplierBound.randomized_intervalProjection_le_shiftCorrelation_haarStep
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (c d : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ fun ξ ↦
      𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ))
        (c i * ξ + d i) • g i ξ) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X (1 / 2) 1 (c i * ξ + d i) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      (9 * C : ℝ≥0) * eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
        𝓕⁻ (fun ξ ↦ 𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ))
          (c i * ξ + d i) • g i ξ) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  set k : ℝ → ℂ := fun y ↦ (shiftCorrelation (E := ℝ) haarStep y : ℂ) with hk_def
  have hk : Integrable k := (integrable_shiftCorrelation integrable_haarStep).ofReal
  have hkg (i : ι) : Integrable (fun ξ ↦ 𝓕 k (c i * ξ + d i) • g i ξ) :=
    (hg i).bdd_smul (∫ y, ‖k y‖)
      ((hk.continuous_fourier.comp (by fun_prop)).aestronglyMeasurable)
      (.of_forall fun ξ ↦ Real.norm_fourier_le_integral_norm k (c i * ξ + d i))
  have heq (i : ι) (ξ : ℝ) :=
    localized_inv_fourier_shiftCorrelation_haarStep_apply_smul
      (c i * ξ + d i) (g i ξ)
  simpa only [hk_def, heq] using
    h.randomized_inv_fourier_shiftCorrelation_haarStep_le (ν := ν) hp
      c d hc (fun i ξ ↦ 𝓕 k (c i * ξ + d i) • g i ξ) hkg hgp

end TauCeti
