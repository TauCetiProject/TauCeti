/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.RandomizedInterval
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.OperatorLocalization
public import TauCeti.Analysis.Fourier.Multiplier.Average
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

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
  {p : ℝ≥0∞} {C K : ℝ≥0} {n : ℕ}

/-- Rademacher-bounded operator coefficients can follow arbitrary interval projections,
with the product of the Rademacher bound and the input Hilbert bound. -/
theorem RadBound.randomized_intervalProjection_le
    {s : Set (X →L[ℂ] Y)} (hA : RadBound p.toReal s K)
    (hX : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (A : Fin n → X →L[ℂ] Y) (hAs : ∀ i, A i ∈ s)
    (a b : Fin n → ℝ) (g : Fin n → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (Fin n → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ A i (intervalProjectionSymbol X (a i) (b i) ξ (g i ξ))) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (K * C : ℝ≥0) * eLpNorm (fun z : ℝ × (Fin n → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  have hi (i : Fin n) :=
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
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (A : Fin n → X →L[ℂ] Y) (hAs : ∀ i, A i ∈ s)
    (a b : Fin n → ℝ) (g : Fin n → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (Fin n → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ A i (intervalProjectionSymbol X (a i) (b i) ξ (g i ξ))) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (K * C : ℝ≥0) * eLpNorm (fun z : ℝ × (Fin n → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  have heq (i : Fin n) (ξ : ℝ) :
      A i (intervalProjectionSymbol X (a i) (b i) ξ (g i ξ)) =
        intervalProjectionSymbol Y (a i) (b i) ξ (A i (g i ξ)) := by
    simp only [intervalProjectionSymbol_apply]
    split_ifs <;> simp_all
  simp_rw [heq]
  have hi (i : Fin n) : Integrable (fun ξ ↦ A i (g i ξ)) := (A i).integrable_comp (hg i)
  have hip (i : Fin n) : MemLp (𝓕⁻ (fun ξ ↦ A i (g i ξ))) p volume := by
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
    (A : Fin n → X →L[ℂ] Y) (hA : RadBound p.toReal (range A) K)
    (a b : Fin n → ℝ) (g : Fin n → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (Fin n → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ A i (intervalProjectionSymbol X (a i) (b i) ξ (g i ξ))) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (K * C : ℝ≥0) * eLpNorm (fun z : ℝ × (Fin n → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  rcases hH with hX | hY
  · exact hA.randomized_intervalProjection_le hX hp hp_top A
      (fun i ↦ mem_range_self i) a b g hg hgp
  · exact hA.randomized_intervalProjection_le_of_codomain hY hp hp_top A
      (fun i ↦ mem_range_self i) a b g hg hgp

private theorem randomized_integral_operator_interval_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (a b : Fin n → α → ℝ) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (A : Fin n → α → X →L[ℂ] Y) (hA : ∀ i, StronglyMeasurable (A i))
    (B : α → ℝ≥0) (hB : Integrable (fun t ↦ (B t : ℝ)) μ)
    (hrad : ∀ᵐ t ∂μ, RadBound p.toReal (range (fun i ↦ A i t)) (B t))
    (g : Fin n → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (Fin n → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ (∫ t, (A i t).comp (intervalProjectionSymbol X (a i t) (b i t) ξ)
        ∂μ) (g i ξ)) z.1) p (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (∫⁻ t, (B t : ℝ≥0∞) ∂μ) * C * eLpNorm (fun z : ℝ × (Fin n → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ ↦ ν)) := by
  classical
  let m (i : Fin n) (t : α) (ξ : ℝ) := (A i t).comp (intervalProjectionSymbol X (a i t) (b i t) ξ)
  have hm (i : Fin n) : StronglyMeasurable (Function.uncurry (m i)) := by
    have hs : MeasurableSet {z : α × ℝ | a i z.1 < z.2 ∧ z.2 < b i z.1} :=
      (measurableSet_lt ((ha i).comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd ((hb i).comp measurable_fst))
    simp only [m, Function.uncurry_def, intervalProjectionSymbol_apply,
      apply_ite, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_zero]
    exact ((hA i).comp_measurable measurable_fst).ite hs stronglyMeasurable_const
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hmB (i : Fin n) : ∀ᵐ z ∂μ.prod volume, ‖m i z.1 z.2‖ ≤ B z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrad] with z hz
    have hi := hz.norm_le hpos (mem_range_self i)
    simp only [m, intervalProjectionSymbol_apply, apply_ite,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_zero]
    split_ifs
    · exact hi
    · simp
  have hslice := hrad.mono fun t ht ↦
    randomized_operator_interval_le (ν := ν) hH hp hp_top (fun i ↦ A i t) ht
      (fun i ↦ a i t) (fun i ↦ b i t) g hg hgp
  have hbound := eLpNorm_sum_fourierInv_integral_symbol_apply_le hp m hm
    (fun _ t ↦ B t) (fun _ ↦ hB) hmB g hg hslice
  have hmeas : AEMeasurable (fun t ↦ (B t : ℝ≥0∞)) μ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hB.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine hbound.trans_eq ?_
  simp only [ENNReal.coe_mul, mul_assoc]
  rw [lintegral_mul_const'' _ hmeas]

private theorem fourierInv_affine_operator_cutoff_eq
    {a b c d : ℝ} {m : ℝ → X →L[ℂ] Y} (hc : c ≠ 0)
    (hm : ContinuousOn m (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ m t)
    (hi : IntegrableOn (deriv m) (Icc a b))
    (hL : ∃ D, FourierMultiplierBound p ((Ioo a b).indicator m) D)
    {g : ℝ → X} (hg : Integrable g) :
    𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator m (c * ξ + d)) (g ξ)) =
      𝓕⁻ (fun ξ ↦ m b (intervalProjectionSymbol X a b (c * ξ + d) (g ξ))) -
      𝓕⁻ (fun ξ ↦ (∫ t in Icc a b,
        (deriv m t).comp (intervalProjectionSymbol X a t (c * ξ + d))) (g ξ)) := by
  have hid (ξ : ℝ) : (Ioo a b).indicator m ξ =
      (m b).comp (intervalProjectionSymbol X a b ξ) -
        ∫ t in Icc a b, (deriv m t).comp (intervalProjectionSymbol X a t ξ) := by
    have hstep (A : X →L[ℂ] Y) (t : ℝ) :
        (Ioo a t).indicator (fun _ ↦ A) ξ = A.comp (intervalProjectionSymbol X a t ξ) := by
      by_cases hξ : a < ξ ∧ ξ < t <;> simp [intervalProjectionSymbol_apply, hξ]
    by_cases hab : a ≤ b
    · simpa only [hstep] using indicator_eq_sub_setIntegral_indicator_of_hasDerivAt hm
        (fun t ht ↦ (hd t ht).hasDerivAt)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi) ξ
    · rw [intervalProjectionSymbol_eq_zero (le_of_not_ge hab)]
      simp [Ioo_eq_empty_of_le (le_of_not_ge hab), Icc_eq_empty_of_lt (lt_of_not_ge hab)]
  let A : ℝ ≃L[ℝ] ℝ := Units.mk0 c hc • ContinuousLinearEquiv.refl ℝ ℝ
  have hA (ξ : ℝ) : A ξ = c * ξ := by simp [A]
  obtain ⟨D, hD⟩ := hL
  have hlocal := (hD.comp_affine A d).isFourierSymbol.integrable_apply hg
  simp only [hA] at hlocal
  have hproj : Integrable (fun ξ ↦ m b (intervalProjectionSymbol X a b (c * ξ + d) (g ξ))) := by
    simp_rw [intervalProjectionSymbol_comp_affine a b c d _ hc]
    exact (m b).integrable_comp
      ((isFourierSymbol_intervalProjectionSymbol (X := X) _ _).integrable_apply hg)
  have hint : Integrable (fun ξ ↦ (∫ t in Icc a b,
      (deriv m t).comp (intervalProjectionSymbol X a t (c * ξ + d))) (g ξ)) := by
    apply (hproj.sub hlocal).congr
    exact .of_forall fun ξ ↦ by
      simp only [hid, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply]
      abel
  have heq : (fun ξ ↦ ((Ioo a b).indicator m (c * ξ + d)) (g ξ)) =
      (fun ξ ↦ m b (intervalProjectionSymbol X a b (c * ξ + d) (g ξ))) -
      (fun ξ ↦ (∫ t in Icc a b,
        (deriv m t).comp (intervalProjectionSymbol X a t (c * ξ + d))) (g ξ)) := by
    ext ξ
    simp only [hid, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply]
  rw [heq, hproj.fourierInv_sub hint]

/-- Rademacher bounds on the endpoint values and on each derivative family control
independently affine copies of operator-valued localized symbols. Either the input or
output Hilbert bound suffices. The slopes may have either sign and the bands may overlap. -/
theorem eLpNorm_sum_fourierInv_affine_operator_cutoff_le
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {a b : ℝ}
    (m : Fin n → ℝ → X →L[ℂ] Y)
    (hm : ∀ i, ContinuousOn (m i) (Icc a b))
    (hd : ∀ i t, t ∈ Ioo a b → DifferentiableAt ℝ (m i) t)
    {M K : ℝ≥0} (hM : RadBound p.toReal (range (fun i ↦ m i b)) M)
    (hK : ∀ t ∈ Icc a b, RadBound p.toReal (range (fun i ↦ deriv (m i) t)) K)
    (c d : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : Fin n → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (Fin n → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator (m i) (c i * ξ + d i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      ((M + Real.toNNReal (b - a) * K) * C : ℝ≥0) *
        eLpNorm (fun z : ℝ × (Fin n → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ ↦ ν)) := by
  let l (i : Fin n) (t : ℝ) := if 0 < c i then (a - d i) / c i else (t - d i) / c i
  let u (i : Fin n) (t : ℝ) := if 0 < c i then (t - d i) / c i else (a - d i) / c i
  have htransport (i : Fin n) (t ξ : ℝ) :
      intervalProjectionSymbol X a t (c i * ξ + d i) =
        intervalProjectionSymbol X (l i t) (u i t) ξ :=
    intervalProjectionSymbol_comp_affine a t (c i) (d i) ξ (hc i)
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hi (i : Fin n) : IntegrableOn (deriv (m i)) (Icc a b) :=
    Integrable.of_bound (aestronglyMeasurable_deriv (m i) _) K
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
        (hK t ht).norm_le hpos (mem_range_self i))
  have hlocal (i : Fin n) : ∃ D, FourierMultiplierBound p ((Ioo a b).indicator (m i)) D := by
    rcases hH with hX | hY
    · exact ⟨_, FourierMultiplierBound.localized_operator
        (fun t _ ↦ hX.intervalProjection_of_hilbert hp a t) hp (hm i) (hd i) (hi i)⟩
    · exact ⟨_, FourierMultiplierBound.localized_operator_of_codomain
        (fun t _ ↦ hY.intervalProjection_of_hilbert hp a t) hp (hm i) (hd i) (hi i)⟩
  have havg := randomized_integral_operator_interval_le (ν := ν)
    (μ := volume.restrict (Icc a b)) hH hp hp_top l u
    (fun i ↦ by dsimp [l]; fun_prop) (fun i ↦ by dsimp [u]; fun_prop)
    (fun i ↦ deriv (m i)) (fun i ↦ stronglyMeasurable_deriv (m i))
    (fun _ ↦ K) (integrable_const _) ((ae_restrict_mem measurableSet_Icc).mono hK) g hg hgp
  have hproj := randomized_operator_interval_le (ν := ν) hH hp hp_top
    (fun i ↦ m i b) hM (fun i ↦ l i b) (fun i ↦ u i b) g hg hgp
  have hlength : (∫⁻ _t in Icc a b, (K : ℝ≥0∞)) =
      (Real.toNNReal (b - a) * K : ℝ≥0) := by
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    rw [ENNReal.coe_mul]
    exact mul_comm _ _
  rw [hlength] at havg
  have heq (z : ℝ × (Fin n → Circle)) :
      (∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦
        ((Ioo a b).indicator (m i) (c i * ξ + d i)) (g i ξ)) z.1) =
      (∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦
        m i b (intervalProjectionSymbol X (l i b) (u i b) ξ (g i ξ))) z.1) -
      (∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ (∫ t in Icc a b,
        (deriv (m i) t).comp (intervalProjectionSymbol X (l i t) (u i t) ξ)) (g i ξ)) z.1) := by
    simp only [fourierInv_affine_operator_cutoff_eq (hc _) (hm _) (hd _) (hi _) (hlocal _) (hg _),
      Pi.sub_apply, htransport, smul_sub, Finset.sum_sub_distrib]
  simp_rw [heq]
  refine (eLpNorm_sub_le hp).trans ((add_le_add hproj havg).trans_eq ?_)
  push_cast
  ring

end TauCeti
