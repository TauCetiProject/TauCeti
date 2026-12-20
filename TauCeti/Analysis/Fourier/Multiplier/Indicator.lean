/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Average
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp

/-!
# Operator coefficients for randomized indicator projections

A randomized Fourier estimate for measurable frequency sets combines with Rademacher-bounded
operator coefficients on either fibre. A common slice estimate then passes to parameter
averages of jointly measurable frequency sets. These arguments generalize the interval proofs
of `RadBound.randomized_intervalProjection_le` and its codomain variant in
`TauCeti.Analysis.Fourier.RieszTransform.Hilbert.RademacherLocalization`, and
`eLpNorm_sum_fourierInv_integral_intervalProjection_le_of_bound` in
`TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Averaging`.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {ι V X Y : Type*} [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {C K : ℝ≥0}

/-- Rademacher-bounded coefficients following measurable frequency projections multiply
any randomized projection estimate by the Rademacher bound. -/
theorem RadBound.randomized_indicator_le
    {s : Set (X →L[ℂ] Y)} (hA : RadBound p.toReal s K) (hp_top : p ≠ ∞)
    (A : ι → X →L[ℂ] Y) (hAs : ∀ i, A i ∈ s)
    (S : ι → Set V) (g : ι → V → X)
    (hi : ∀ i, Integrable (fun ξ ↦ (S i).indicator (g i) ξ))
    (hproj : eLpNorm (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ (S i).indicator (g i) ξ) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      C * eLpNorm (fun z : V × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν))) :
    eLpNorm (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ A i ((S i).indicator (g i) ξ)) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (K * C : ℝ≥0) * eLpNorm (fun z : V × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  simp_rw [(A _).fourierInv_comp (hi _)]
  have h := hA.eLpNorm_sum_apply_prod_le (ν := ν) (σ := volume) A hAs
    (fun i ↦ 𝓕⁻ (fun ξ ↦ (S i).indicator (g i) ξ))
    (fun i ↦ (hi i).continuous_fourierInv.aestronglyMeasurable)
  rw [ENNReal.ofReal_toReal hp_top] at h
  exact h.trans (by
    simpa only [ENNReal.coe_mul, mul_assoc] using mul_le_mul_right hproj (K : ℝ≥0∞))

/-- A randomized projection estimate on the output fibre combines with Rademacher-bounded
coefficients, even when no projection estimate is available on the input fibre. -/
theorem RadBound.randomized_indicator_le_of_codomain
    {s : Set (X →L[ℂ] Y)} (hA : RadBound p.toReal s K) (hp_top : p ≠ ∞)
    (A : ι → X →L[ℂ] Y) (hAs : ∀ i, A i ∈ s)
    (S : ι → Set V) (g : ι → V → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume)
    (hproj : ∀ (f : ι → V → Y), (∀ i, Integrable (f i)) →
      (∀ i, MemLp (𝓕⁻ (f i)) p volume) →
      eLpNorm (fun z : V × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ (S i).indicator (f i) ξ) z.1) p
          (volume.prod (Measure.pi fun _ ↦ ν)) ≤
        C * eLpNorm (fun z : V × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (f i) z.1) p
          (volume.prod (Measure.pi fun _ ↦ ν))) :
    eLpNorm (fun z : V × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ A i ((S i).indicator (g i) ξ)) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (K * C : ℝ≥0) * eLpNorm (fun z : V × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  have hi (i : ι) : Integrable (fun ξ ↦ A i (g i ξ)) := (A i).integrable_comp (hg i)
  have hip (i : ι) : MemLp (𝓕⁻ (fun ξ ↦ A i (g i ξ))) p volume := by
    rw [funext ((A i).fourierInv_comp (hg i))]
    exact (A i).comp_memLp' (hgp i)
  have h := hproj (fun i ξ ↦ A i (g i ξ)) hi hip
  have heq (i : ι) : (S i).indicator (fun ξ ↦ A i (g i ξ)) =
      fun ξ ↦ A i ((S i).indicator (g i) ξ) := by
    ext ξ
    exact (map_indicator (A i) (S i) (g i) ξ).symm
  simp_rw [heq, (A _).fourierInv_comp (hg _)] at h
  have hrad := hA.eLpNorm_sum_apply_prod_le (ν := ν) (σ := volume) A hAs
    (fun i ↦ 𝓕⁻ (g i)) (fun i ↦ (hg i).continuous_fourierInv.aestronglyMeasurable)
  rw [ENNReal.ofReal_toReal hp_top] at hrad
  exact h.trans (by
    simpa only [ENNReal.coe_mul, mul_left_comm, mul_assoc] using
      mul_le_mul_right hrad (C : ℝ≥0∞))

omit [CompleteSpace X] [CompleteSpace Y] in
/-- A common randomized slice bound for operator-weighted, jointly measurable frequency
sets passes to their parameter average, with the integral of the common majorant as cost.
The phase law may be arbitrary and the exponent may be infinite. -/
theorem eLpNorm_sum_fourierInv_integral_indicator_le_of_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {ρ : Measure (ι → Circle)} [SFinite ρ] (hp : 1 ≤ p)
    (S : ι → α → Set V) (hS : ∀ i, MeasurableSet {z : α × V | z.2 ∈ S i z.1})
    (A : ι → α → X →L[ℂ] Y) (hA : ∀ i, StronglyMeasurable (A i))
    (B : α → ℝ≥0) (hB : Integrable (fun t ↦ (B t : ℝ)) μ)
    (hAB : ∀ᵐ t ∂μ, ∀ i, ‖A i t‖ ≤ B t)
    (g : ι → V → X) (hg : ∀ i, Integrable (g i)) {R : ℝ≥0∞}
    (hslice : ∀ᵐ t ∂μ,
      eLpNorm (fun z : V × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
        𝓕⁻ (fun ξ ↦ A i t ((S i t).indicator (g i) ξ)) z.1)
        p (volume.prod ρ) ≤ B t * R) :
    eLpNorm (fun z : V × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ (∫ t, (S i t).indicator (fun _ ↦ A i t) ξ ∂μ) (g i ξ)) z.1)
      p (volume.prod ρ) ≤ (∫⁻ t, (B t : ℝ≥0∞) ∂μ) * R := by
  classical
  let m (i : ι) (t : α) := (S i t).indicator (fun _ ↦ A i t)
  have hm (i : ι) : StronglyMeasurable (Function.uncurry (m i)) :=
    ((hA i).comp_measurable measurable_fst).indicator (hS i)
  have hmB (i : ι) : ∀ᵐ z ∂μ.prod volume, ‖m i z.1 z.2‖ ≤ B z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hAB] with z hz
    exact (norm_indicator_le_norm_self (s := S i z.1) (fun _ ↦ A i z.1) z.2).trans (hz i)
  have heq (i : ι) (t : α) (ξ : V) :
      m i t ξ (g i ξ) = A i t ((S i t).indicator (g i) ξ) := by
    by_cases hξ : ξ ∈ S i t <;> simp [m, hξ]
  have hs := hslice
  simp_rw [← heq] at hs
  refine (eLpNorm_sum_fourierInv_integral_symbol_apply_le hp m hm
    (fun _ t ↦ B t) (fun _ ↦ hB) hmB g hg hs).trans_eq ?_
  have hmeas : AEMeasurable (fun t ↦ (B t : ℝ≥0∞)) μ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hB.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  exact lintegral_mul_const'' _ hmeas

end TauCeti
