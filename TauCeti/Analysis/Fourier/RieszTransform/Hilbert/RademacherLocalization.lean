/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Averaging
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Randomized localization of operator-valued symbols

Rademacher bounds on operator coefficients combine with randomized interval projections.
The projections may act on the input or output space, so either Hilbert transform bound
is sufficient. Integrating operator-valued derivatives then controls localized symbols
uniformly over independently translated and dilated frequency intervals. The constants
do not depend on the number of symbols or on overlap between the intervals.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.3.18.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {C K : ℝ≥0} {ι : Type*} [Fintype ι]

/-- Rademacher-bounded operator coefficients can follow arbitrary interval projections,
with the product of the Rademacher bound and the input Hilbert bound. -/
theorem RadBound.randomized_intervalProjection_le
    {s : Set (X →L[ℂ] Y)} (hA : RadBound p.toReal s K)
    (hX : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (A : ι → X →L[ℂ] Y) (hAs : ∀ i, A i ∈ s)
    (a b : ι → ℝ) (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ A i (intervalProjectionSymbol X (a i) (b i) ξ (g i ξ))) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (K * C : ℝ≥0) * eLpNorm (fun z : ℝ × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  have hi (i : ι) :=
    (isFourierSymbol_intervalProjectionSymbol (X := X) (a i) (b i)).integrable_apply (hg i)
  simp_rw [(A _).fourierInv_comp (hi _)]
  have h := hA.eLpNorm_sum_apply_prod_le (ν := ν) (σ := volume) A hAs
    (fun i ↦ 𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X (a i) (b i) ξ (g i ξ)))
    (fun i ↦ (hi i).continuous_fourierInv.aestronglyMeasurable)
  rw [ENNReal.ofReal_toReal hp_top] at h
  exact h.trans (by
    simpa only [ENNReal.coe_mul, mul_assoc] using
      mul_le_mul_right (hX.randomized_intervalProjection_le hp a b g hg hgp) (K : ℝ≥0∞))

/-- Interval projections may instead act on the output space; only its Hilbert bound
is needed for the same randomized operator-coefficient estimate. -/
theorem RadBound.randomized_intervalProjection_le_of_codomain
    {s : Set (X →L[ℂ] Y)} (hA : RadBound p.toReal s K)
    (hY : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (A : ι → X →L[ℂ] Y) (hAs : ∀ i, A i ∈ s)
    (a b : ι → ℝ) (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ A i (intervalProjectionSymbol X (a i) (b i) ξ (g i ξ))) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (K * C : ℝ≥0) * eLpNorm (fun z : ℝ × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  have heq (i : ι) (ξ : ℝ) :
      A i (intervalProjectionSymbol X (a i) (b i) ξ (g i ξ)) =
        intervalProjectionSymbol Y (a i) (b i) ξ (A i (g i ξ)) := by
    simp only [intervalProjectionSymbol_apply]
    split_ifs <;> simp_all
  simp_rw [heq]
  have hi (i : ι) : Integrable (fun ξ ↦ A i (g i ξ)) := (A i).integrable_comp (hg i)
  have hip (i : ι) : MemLp (𝓕⁻ (fun ξ ↦ A i (g i ξ))) p volume := by
    rw [funext ((A i).fourierInv_comp (hg i))]
    exact (A i).comp_memLp' (hgp i)
  have h := hY.randomized_intervalProjection_le (ν := ν) hp a b
    (fun i ξ ↦ A i (g i ξ)) hi hip
  simp_rw [(A _).fourierInv_comp (hg _)] at h
  have hrad := hA.eLpNorm_sum_apply_prod_le (ν := ν) (σ := volume) A hAs
    (fun i ↦ 𝓕⁻ (g i)) (fun i ↦ (hg i).continuous_fourierInv.aestronglyMeasurable)
  rw [ENNReal.ofReal_toReal hp_top] at hrad
  exact h.trans (by
    simpa only [ENNReal.coe_mul, mul_left_comm, mul_assoc] using
      mul_le_mul_right hrad (C : ℝ≥0∞))

private theorem randomized_operator_interval_le
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (A : ι → X →L[ℂ] Y) (hA : RadBound p.toReal (range A) K)
    (a b : ι → ℝ) (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ A i (intervalProjectionSymbol X (a i) (b i) ξ (g i ξ))) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (K * C : ℝ≥0) * eLpNorm (fun z : ℝ × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  rcases hH with hX | hY
  · exact hA.randomized_intervalProjection_le hX hp hp_top A
      (fun i ↦ mem_range_self i) a b g hg hgp
  · exact hA.randomized_intervalProjection_le_of_codomain hY hp hp_top A
      (fun i ↦ mem_range_self i) a b g hg hgp

/-- Integrating Rademacher-bounded operator coefficients against independently varying
interval projections costs the integral of their common bound times either Hilbert bound. -/
theorem eLpNorm_sum_fourierInv_integral_operator_intervalProjection_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (a b : ι → α → ℝ) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (A : ι → α → X →L[ℂ] Y) (hA : ∀ i, StronglyMeasurable (A i))
    (B : α → ℝ≥0) (hB : Integrable (fun t ↦ (B t : ℝ)) μ)
    (hrad : ∀ᵐ t ∂μ, RadBound p.toReal (range (fun i ↦ A i t)) (B t))
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ (∫ t, (A i t).comp (intervalProjectionSymbol X (a i t) (b i t) ξ)
        ∂μ) (g i ξ)) z.1) p (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      C * (∫⁻ t, (B t : ℝ≥0∞) ∂μ) * eLpNorm (fun z : ℝ × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hAB : ∀ᵐ t ∂μ, ∀ i, ‖A i t‖ ≤ B t :=
    hrad.mono fun t ht i ↦ ht.norm_le hpos (mem_range_self i)
  have hslice := hrad.mono fun t ht ↦
    randomized_operator_interval_le (ν := ν) hH hp hp_top (fun i ↦ A i t) ht
      (fun i ↦ a i t) (fun i ↦ b i t) g hg hgp
  have hbound := eLpNorm_sum_fourierInv_integral_intervalProjection_le_of_bound
    hp a b ha hb A hA B hB hAB g hg (by simpa only [ENNReal.coe_mul, mul_assoc] using hslice)
  exact hbound.trans_eq (by ac_rfl)

/-- The endpoint Rademacher bound plus the integral of a common derivative Rademacher
bound controls independently affine copies of operator-valued localized symbols.
The derivative bound is required only almost everywhere. Either the input or output
Hilbert bound suffices. The slopes may have either sign and the bands may overlap. -/
theorem eLpNorm_sum_fourierInv_affine_operator_cutoff_le
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {a b : ℝ}
    (m : ι → ℝ → X →L[ℂ] Y)
    (hm : ∀ i, ContinuousOn (m i) (Icc a b))
    (hd : ∀ i t, t ∈ Ioo a b → DifferentiableAt ℝ (m i) t)
    {M : ℝ≥0} (hM : RadBound p.toReal (range (fun i ↦ m i b)) M)
    (B : ℝ → ℝ≥0) (hB : IntegrableOn (fun t ↦ (B t : ℝ)) (Icc a b))
    (hK : ∀ᵐ t ∂volume.restrict (Icc a b),
      RadBound p.toReal (range (fun i ↦ deriv (m i) t)) (B t))
    (c d : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator (m i) (c i * ξ + d i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (M + ∫⁻ t in Icc a b, (B t : ℝ≥0∞)) * C *
        eLpNorm (fun z : ℝ × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ ↦ ν)) := by
  let l (i : ι) (t : ℝ) := if 0 < c i then (a - d i) / c i else (t - d i) / c i
  let u (i : ι) (t : ℝ) := if 0 < c i then (t - d i) / c i else (a - d i) / c i
  have htransport (i : ι) (t ξ : ℝ) :
      intervalProjectionSymbol X a t (c i * ξ + d i) =
        intervalProjectionSymbol X (l i t) (u i t) ξ :=
    intervalProjectionSymbol_comp_affine a t (c i) (d i) ξ (hc i)
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hi (i : ι) : IntegrableOn (deriv (m i)) (Icc a b) :=
    hB.mono' (aestronglyMeasurable_deriv (m i) _)
      (hK.mono fun t ht ↦ ht.norm_le hpos (mem_range_self i))
  have hlocal (i : ι) : ∃ D, FourierMultiplierBound p ((Ioo a b).indicator (m i)) D := by
    rcases hH with hX | hY
    · exact ⟨_, FourierMultiplierBound.localized_operator
        (fun t _ ↦ hX.intervalProjection_of_hilbert hp a t) hp (hm i) (hd i) (hi i)⟩
    · exact ⟨_, FourierMultiplierBound.localized_operator_of_codomain
        (fun t _ ↦ hY.intervalProjection_of_hilbert hp a t) hp (hm i) (hd i) (hi i)⟩
  have havg := eLpNorm_sum_fourierInv_integral_operator_intervalProjection_le (ν := ν)
    (μ := volume.restrict (Icc a b)) hH hp hp_top l u
    (fun i ↦ by dsimp [l]; fun_prop) (fun i ↦ by dsimp [u]; fun_prop)
    (fun i ↦ deriv (m i)) (fun i ↦ stronglyMeasurable_deriv (m i))
    B hB hK g hg hgp
  have hproj := randomized_operator_interval_le (ν := ν) hH hp hp_top
    (fun i ↦ m i b) hM (fun i ↦ l i b) (fun i ↦ u i b) g hg hgp
  have hbound := eLpNorm_sum_fourierInv_affine_operator_cutoff_le_of_bounds hp m
    (fun i ↦ deriv (m i)) hm (fun i t ht ↦ (hd i t ht).hasDerivAt) hi hlocal c d hc g hg
    (by simpa only [htransport] using hproj)
    (by simpa only [htransport] using havg)
  refine hbound.trans_eq ?_
  push_cast
  ring

/-- A uniform derivative Rademacher bound gives the reference interval length times
that bound in the randomized operator-valued localization estimate. Empty bands are allowed. -/
theorem eLpNorm_sum_fourierInv_affine_operator_cutoff_le_of_radBound_deriv
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {a b : ℝ}
    (m : ι → ℝ → X →L[ℂ] Y)
    (hm : ∀ i, ContinuousOn (m i) (Icc a b))
    (hd : ∀ i t, t ∈ Ioo a b → DifferentiableAt ℝ (m i) t)
    {M K : ℝ≥0} (hM : RadBound p.toReal (range (fun i ↦ m i b)) M)
    (hK : ∀ t ∈ Icc a b, RadBound p.toReal (range (fun i ↦ deriv (m i) t)) K)
    (c d : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator (m i) (c i * ξ + d i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      ((M + Real.toNNReal (b - a) * K) * C : ℝ≥0) *
        eLpNorm (fun z : ℝ × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ ↦ ν)) := by
  have hlength : (∫⁻ _t in Icc a b, (K : ℝ≥0∞)) =
      (Real.toNNReal (b - a) * K : ℝ≥0) := by
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    rw [ENNReal.coe_mul]
    exact mul_comm _ _
  simpa only [hlength, ENNReal.coe_add, ENNReal.coe_mul] using
    eLpNorm_sum_fourierInv_affine_operator_cutoff_le hH hp hp_top m hm hd hM
      (fun _ ↦ K) (integrable_const _) ((ae_restrict_mem measurableSet_Icc).mono hK)
      c d hc g hg hgp

end TauCeti
