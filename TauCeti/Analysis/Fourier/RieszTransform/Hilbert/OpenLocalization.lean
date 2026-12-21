/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.RademacherLocalization
import TauCeti.Analysis.Fourier.Multiplier.Limit
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IsLUB

/-!
# Randomized localization on open frequency bands

Operator-valued symbols continuous inside a frequency band need not have prescribed boundary
values. A uniform Rademacher bound on their values and an integrable Rademacher bound on their
derivatives control the localized randomized Fourier outputs. The bands may be independently
translated, dilated and reflected. A Hilbert multiplier bound on either fibre suffices.

The derivative may fail to exist on a countable set, so continuous, piecewise smooth symbols
are included. Jumps are allowed only at the band endpoints.
The constants are independent of the number of symbols and the overlap of their bands.
These estimates allow discontinuities across the faces of frequency decompositions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.3.18.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {C M : ℝ≥0} {ι : Type*} [Fintype ι] {a b : ℝ} {s : Set ℝ}

private theorem randomized_compact_cutoff_le
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hs : s.Countable)
    (m : ι → ℝ → X →L[ℂ] Y) (hm : ∀ i, ContinuousOn (m i) (Ioo a b))
    (hd : ∀ i t, t ∈ Ioo a b \ s → DifferentiableAt ℝ (m i) t)
    (hM : ∀ t ∈ Ioo a b, RadBound p.toReal (range (fun i ↦ m i t)) M)
    (B : ℝ → ℝ≥0) (hB : IntegrableOn (fun t ↦ (B t : ℝ)) (Ioo a b))
    (hK : ∀ᵐ t ∂volume.restrict (Ioo a b),
      RadBound p.toReal (range (fun i ↦ deriv (m i) t)) (B t))
    {l u : ℝ} (hl : a < l) (hu : u < b) (hlu : l ≤ u)
    (c d : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo l u).indicator (m i) (c i * ξ + d i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (M + ∫⁻ t in Ioo a b, (B t : ℝ≥0∞)) * C *
        eLpNorm (fun z : ℝ × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ ↦ ν)) := by
  have hsub : Icc l u ⊆ Ioo a b := fun _ ht ↦ ⟨hl.trans_le ht.1, ht.2.trans_lt hu⟩
  have hbound := eLpNorm_sum_fourierInv_affine_operator_cutoff_le (ν := ν)
    hH hp hp_top hs m (fun i ↦ (hm i).mono hsub)
    (fun i t ht ↦ hd i t ⟨hsub (Ioo_subset_Icc_self ht.1), ht.2⟩)
    (hM u ⟨hl.trans_le hlu, hu⟩) B (hB.mono_set hsub)
    (ae_mono (Measure.restrict_mono hsub le_rfl) hK) c d hc g hg hgp
  exact hbound.trans (by gcongr)

/-- Uniform Rademacher bounds on the values and an integrable common derivative bound
control randomized localization on an open interval. No boundary values or limits are assumed.
Differentiability may fail on a countable set. Independent affine frequency changes and either
fibre's Hilbert multiplier bound are allowed, for every finite exponent at least one. -/
theorem eLpNorm_sum_fourierInv_open_affine_operator_cutoff_le
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hs : s.Countable)
    (m : ι → ℝ → X →L[ℂ] Y) (hm : ∀ i, ContinuousOn (m i) (Ioo a b))
    (hd : ∀ i t, t ∈ Ioo a b \ s → DifferentiableAt ℝ (m i) t)
    (hM : ∀ t ∈ Ioo a b, RadBound p.toReal (range (fun i ↦ m i t)) M)
    (B : ℝ → ℝ≥0) (hB : IntegrableOn (fun t ↦ (B t : ℝ)) (Ioo a b))
    (hK : ∀ᵐ t ∂volume.restrict (Ioo a b),
      RadBound p.toReal (range (fun i ↦ deriv (m i) t)) (B t))
    (c d : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo a b).indicator (m i) (c i * ξ + d i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (M + ∫⁻ t in Ioo a b, (B t : ℝ≥0∞)) * C *
        eLpNorm (fun z : ℝ × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ ↦ ν)) := by
  by_cases hab : a < b
  · obtain ⟨l, u, -, -, hl, hu, hlu, hla, hub⟩ :=
      exists_seq_strictAnti_strictMono_tendsto hab
    let F (n : ℕ) (i : ι) (ξ : ℝ) := (Ioo (l n) (u n)).indicator (m i) (c i * ξ + d i)
    have hsub (n : ℕ) : Ioo (l n) (u n) ⊆ Ioo a b :=
      fun _ ht ↦ ⟨(hl n).1.trans ht.1, ht.2.trans (hu n).2⟩
    have hq (i : ι) : QuasiMeasurePreserving (fun ξ : ℝ ↦ c i * ξ + d i) volume volume := by
      simpa only [smul_eq_mul, add_comm] using
        Measure.quasiMeasurePreserving_add_smul volume (d i) (hc i)
    have hmeas (n : ℕ) (i : ι) : AEStronglyMeasurable (F n i) volume :=
      ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (((hm i).mono (hsub n)).aestronglyMeasurable measurableSet_Ioo)).comp_quasiMeasurePreserving
          (hq i)
    have hbound (n : ℕ) (i : ι) : ∀ᵐ ξ ∂volume, ‖F n i ξ‖ ≤ M := by
      apply ae_of_all
      intro ξ
      by_cases ht : c i * ξ + d i ∈ Ioo (l n) (u n)
      · simpa only [F, indicator_of_mem ht] using
          (hM _ (hsub n ht)).norm_le (ENNReal.toReal_pos (by positivity) hp_top) (mem_range_self i)
      · simp [F, indicator_of_notMem ht]
    apply eLpNorm_sum_fourierInv_clm_apply_le_of_ae_tendsto
      (M := F) (B := fun _ ↦ (M : ℝ))
      (fun n i x ↦ (hmeas n i).apply_continuousLinearMap x) hbound ?_ g hg
      (fun n ↦ randomized_compact_cutoff_le hH hp hp_top hs m hm hd hM B hB hK
        (hl n).1 (hu n).2 (hlu n n).le c d hc g hg hgp)
    intro i
    apply ae_of_all
    intro ξ x
    by_cases ht : c i * ξ + d i ∈ Ioo a b
    · apply tendsto_const_nhds.congr'
      filter_upwards [hla.eventually (gt_mem_nhds ht.1),
        hub.eventually (lt_mem_nhds ht.2)] with n hn hn'
      have hmem : c i * ξ + d i ∈ Ioo (l n) (u n) := ⟨hn, hn'⟩
      simp only [F, indicator_of_mem hmem, indicator_of_mem ht]
    · have hnot (n : ℕ) : c i * ξ + d i ∉ Ioo (l n) (u n) := fun h ↦ ht (hsub n h)
      simpa only [F, indicator_of_notMem ht, indicator_of_notMem (hnot _)] using
        (tendsto_const_nhds :
          Tendsto (fun _ : ℕ ↦ (0 : X →L[ℂ] Y) x) atTop (𝓝 ((0 : X →L[ℂ] Y) x)))
  · simp [Ioo_eq_empty_of_le (le_of_not_gt hab), Real.fourierInv_eq]

/-- A uniform derivative Rademacher bound gives the open-band estimate with constant
`(M + (b - a)₊ K) C`. The hypotheses concern only interior points, and empty bands are allowed. -/
theorem eLpNorm_sum_fourierInv_open_affine_operator_cutoff_le_of_radBound_deriv
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hs : s.Countable)
    (m : ι → ℝ → X →L[ℂ] Y) (hm : ∀ i, ContinuousOn (m i) (Ioo a b))
    (hd : ∀ i t, t ∈ Ioo a b \ s → DifferentiableAt ℝ (m i) t)
    (hM : ∀ t ∈ Ioo a b, RadBound p.toReal (range (fun i ↦ m i t)) M)
    {K : ℝ≥0} (hK : ∀ᵐ t ∂volume.restrict (Ioo a b),
      RadBound p.toReal (range (fun i ↦ deriv (m i) t)) K)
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
  have hlength : (∫⁻ _t in Ioo a b, (K : ℝ≥0∞)) =
      (Real.toNNReal (b - a) * K : ℝ≥0) := by
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal, mul_comm]
  simpa only [hlength, ENNReal.coe_add, ENNReal.coe_mul] using
    eLpNorm_sum_fourierInv_open_affine_operator_cutoff_le hH hp hp_top hs m hm hd hM
      (fun _ ↦ K) (integrable_const _) hK c d hc g hg hgp

end TauCeti
