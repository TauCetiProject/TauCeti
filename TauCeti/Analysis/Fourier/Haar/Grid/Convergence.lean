/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Dilation
import TauCeti.Analysis.Fourier.Haar.Grid.Maximal
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.AverageProduct
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Convergence of dilation-grid averages of Haar shifts

The two-cutoff maximal inequality for Haar shifts remains valid jointly in space and any
probability on positive dilation-grid pairs. Consequently the shifts converge in the product
Bochner `Lᵖ` space and almost everywhere as the fine and coarse cutoffs vary independently.
The limit retains the smaller finite-window bound, without the maximal-inequality factor.

Averaging these limits is justified by an integrable maximal function on almost every spatial
fibre. No independence between dilation and grid, separability of the Banach target, or
absolute continuity of the dilation law is required. In particular logarithmic dilation
averages on `[1, 2)` are allowed.

The product-space arguments adapt the finite-window estimate
`eLpNorm_sum_randomHaarShiftGeneration_dilation_le` and the single-grid convergence proof
`exists_tendsto_eLpNorm_ae_tendsto_sum_randomHaarShiftGeneration`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (averaging dyadic shifts).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} {A B : ℝ≥0} {d : ℕ} {c : ℕ → ℝ} {k : ℝ → ℝ} {f : ℝ → X}
  {ρ : Measure (Ioi (0 : ℝ) × (ℤ → Fin 2))} [IsProbabilityMeasure ρ]
  (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
  (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
  (hB : UMD.RandomBound X true p B) (hp : 1 < p) (hp_top : p ≠ ∞)
  (hf : MemLp f p volume)

include hk hc hA hB hp hp_top hf

/-- The two-cutoff maximal inequality holds jointly in space and any probability on
positive dilation-grid pairs, with the same constant as on each individual grid. -/
theorem eLpNorm_iSup_eNorm_sum_randomHaarShiftGeneration_dilation_le :
    eLpNorm (fun z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ ↦
      ⨆ m : ℤ, ⨆ n : ℤ, ‖∑ j ∈ Finset.Ico m n,
        randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2‖ₑ) p (ρ.prod volume) ≤
      2 * (p / (p - 1)) * (A * B : ℝ≥0) * eLpNorm f p volume := by
  have hm (m n : ℤ) := Finset.stronglyMeasurable_fun_sum (Finset.Ico m n) fun j _ ↦
    stronglyMeasurable_randomHaarShiftGeneration_dilation
      (measurable_of_eq_sum_haarStep hk) hf.aestronglyMeasurable j
  have hM := Measurable.iSup fun m ↦ Measurable.iSup fun n ↦ (hm m n).eNorm
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hM.aestronglyMeasurable]
  have hbound := eLpNorm_le_of_ae_eNorm_bound (p := p)
    (hM.aestronglyMeasurable.eLpNorm_prod_right (μ := ρ) (ν := volume))
    (.of_forall fun z : Ioi (0 : ℝ) × (ℤ → Fin 2) ↦ by
      simpa only [eNorm_eq_self] using
        eLpNorm_iSup_eNorm_sum_randomHaarShiftGeneration_le hk hc hA hB hp hp_top hf
          z.1.property z.2)
  simpa only [measure_univ, ENNReal.one_rpow, smul_eq_mul, mul_one] using hbound

private theorem memLp_iSup_eNorm_sum_randomHaarShiftGeneration_dilation :
    MemLp (fun z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ ↦
      ⨆ m : ℤ, ⨆ n : ℤ, ‖∑ j ∈ Finset.Ico m n,
        randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2‖ₑ) p (ρ.prod volume) := by
  apply (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2
  refine (eLpNorm_iSup_eNorm_sum_randomHaarShiftGeneration_dilation_le
    (ρ := ρ) hk hc hA hB hp hp_top hf).trans_lt ?_
  have hp1 : p - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
  finiteness

/-- Haar block shifts converge in the product `Lᵖ` space and almost everywhere under any
probability on positive dilation-grid pairs. The fine and coarse cutoffs vary independently;
the limiting bound is the product of the two one-sided real-sign martingale bounds. -/
theorem exists_tendsto_eLpNorm_ae_tendsto_sum_randomHaarShiftGeneration_dilation :
    ∃ g : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ → X,
      MemLp g p (ρ.prod volume) ∧
      eLpNorm g p (ρ.prod volume) ≤ (A * B : ℝ≥0) * eLpNorm f p volume ∧
      Tendsto (fun q : ℤ × ℤ ↦ eLpNorm ((fun z ↦ ∑ j ∈ Finset.Ico q.1 q.2,
        randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2) - g) p (ρ.prod volume))
        (atBot ×ˢ atTop) (𝓝 0) ∧
      ∀ᵐ z ∂ρ.prod volume, Tendsto (fun q : ℤ × ℤ ↦ ∑ j ∈ Finset.Ico q.1 q.2,
        randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2) (atBot ×ˢ atTop) (𝓝 (g z)) := by
  let S := fun (q : ℤ × ℤ) (z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ) ↦
    ∑ j ∈ Finset.Ico q.1 q.2, randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2
  have hm (q) : StronglyMeasurable (S q) :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      stronglyMeasurable_randomHaarShiftGeneration_dilation
        (measurable_of_eq_sum_haarStep hk) hf.aestronglyMeasurable j
  have hex : ∀ᵐ z ∂ρ.prod volume, ∃ y, Tendsto (fun q ↦ S q z) (atBot ×ˢ atTop) (𝓝 y) := by
    apply (Measure.ae_prod_iff_ae_ae (StronglyMeasurable.measurableSet_exists_tendsto hm)).2
    refine .of_forall fun z ↦ ?_
    obtain ⟨g, -, -, hg⟩ := exists_memLp_ae_tendsto_sum_randomHaarShiftGeneration
      hk hc hA hB hp.le hp_top hf z.1.property z.2
    exact hg.mono fun x hx ↦ ⟨g x, hx⟩
  let g := fun z ↦ limUnder (atBot ×ˢ atTop) (fun q ↦ S q z)
  have hg : ∀ᵐ z ∂ρ.prod volume, Tendsto (fun q ↦ S q z) (atBot ×ˢ atTop) (𝓝 (g z)) :=
    hex.mono fun z hz ↦ tendsto_nhds_limUnder hz
  have hgm := aestronglyMeasurable_of_tendsto_ae (atBot ×ˢ atTop)
    (fun q ↦ (hm q).aestronglyMeasurable) hg
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hb : eLpNorm g p (ρ.prod volume) ≤ (A * B : ℝ≥0) * eLpNorm f p volume :=
    Lp.eLpNorm_le_of_ae_tendsto (u := atBot ×ˢ atTop)
      (.of_forall fun q ↦ eLpNorm_sum_randomHaarShiftGeneration_dilation_le
        hk hc hA hB hp_top hf q.1 q.2) (fun q ↦ (hm q).aestronglyMeasurable) hgm hg
  let M := fun z ↦ ⨆ m : ℤ, ⨆ n : ℤ, ‖S (m, n) z‖ₑ
  have hM : MemLp M p (ρ.prod volume) :=
    memLp_iSup_eNorm_sum_randomHaarShiftGeneration_dilation hk hc hA hB hp hp_top hf
  have hle (q z) : ‖S q z‖ₑ ≤ M z := le_iSup_of_le q.1 (le_iSup_of_le q.2 le_rfl)
  refine ⟨g, (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2
    (hb.trans_lt (by finiteness)), hb, ?_, hg⟩
  refine tendsto_eLpNorm_sub_of_ae_tendsto hp_top
    (.of_forall fun q ↦ (hm q).aestronglyMeasurable) hM (C := 2) ?_ hg
  exact .of_forall fun q ↦ hg.mono fun z hz ↦ by
    rw [eNorm_eq_self, ENNReal.coe_ofNat, two_mul]
    exact eNorm_sub_le.trans (add_le_add (hle q z)
      (le_of_tendsto hz.eNorm (.of_forall fun i ↦ hle i z)))

private theorem ae_tendsto_integral_sum_randomHaarShiftGeneration_dilation
    {g : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ → X}
    (hg : ∀ᵐ z ∂ρ.prod volume, Tendsto (fun q : ℤ × ℤ ↦ ∑ j ∈ Finset.Ico q.1 q.2,
      randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2) (atBot ×ˢ atTop) (𝓝 (g z))) :
    ∀ᵐ x ∂volume, Tendsto (fun q : ℤ × ℤ ↦
      ∫ z : Ioi (0 : ℝ) × (ℤ → Fin 2), ∑ j ∈ Finset.Ico q.1 q.2,
        randomHaarShiftGeneration k f z.1 j z.2 x ∂ρ)
      (atBot ×ˢ atTop) (𝓝 (∫ z, g (z, x) ∂ρ)) := by
  let S := fun (q : ℤ × ℤ) (z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ) ↦
    ∑ j ∈ Finset.Ico q.1 q.2, randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2
  have hm (q) : StronglyMeasurable (S q) :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      stronglyMeasurable_randomHaarShiftGeneration_dilation
        (measurable_of_eq_sum_haarStep hk) hf.aestronglyMeasurable j
  let M := fun z ↦ ⨆ m : ℤ, ⨆ n : ℤ, ‖S (m, n) z‖ₑ
  have hM : MemLp M p (ρ.prod volume) :=
    memLp_iSup_eNorm_sum_randomHaarShiftGeneration_dilation hk hc hA hB hp hp_top hf
  filter_upwards [(hM.comp_measurePreserving
    Measure.measurePreserving_swap).ae_memLp_prod_right,
    Measure.ae_ae_snd_of_ae_prod ρ volume hg] with x hx hlim
  have hmeas (q) : AEStronglyMeasurable (fun z ↦ S q (z, x)) ρ :=
    ((hm q).comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hmax : ∫⁻ z, ⨆ q, ‖S q (z, x)‖ₑ ∂ρ ≠ ∞ := by
    simpa only [iSup_prod, M, Function.comp_apply, Prod.swap_prod_mk, eNorm_eq_self] using
      (hasFiniteIntegral_iff_eNorm.1 (hx.integrable hp.le).hasFiniteIntegral).ne
  exact tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ (⨆ q, ‖S q (z, x)‖ₑ).toReal) (.of_forall hmeas)
    (.of_forall (ae_norm_le_toReal_iSup_eNorm hmeas hmax))
    (integrable_toReal_iSup_eNorm hmeas hmax) hlim

/-- Averaged Haar block shifts converge almost everywhere and in Bochner `Lᵖ` as both
integer cutoffs vary independently. Any probability on dilation-grid pairs is allowed,
and the averaged limit retains the product martingale bound. The returned joint limit
converges in product `Lᵖ` and almost everywhere; its fibre integral is the averaged limit. -/
theorem exists_tendsto_eLpNorm_ae_tendsto_integral_sum_randomHaarShiftGeneration_dilation :
    ∃ g : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ → X,
      MemLp g p (ρ.prod volume) ∧
      eLpNorm g p (ρ.prod volume) ≤ (A * B : ℝ≥0) * eLpNorm f p volume ∧
      Tendsto (fun q : ℤ × ℤ ↦ eLpNorm ((fun z ↦ ∑ j ∈ Finset.Ico q.1 q.2,
        randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2) - g) p (ρ.prod volume))
        (atBot ×ˢ atTop) (𝓝 0) ∧
      (∀ᵐ z ∂ρ.prod volume, Tendsto (fun q : ℤ × ℤ ↦ ∑ j ∈ Finset.Ico q.1 q.2,
        randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2) (atBot ×ˢ atTop) (𝓝 (g z))) ∧
      MemLp (fun x ↦ ∫ z, g (z, x) ∂ρ) p volume ∧
      eLpNorm (fun x ↦ ∫ z, g (z, x) ∂ρ) p volume ≤
        (A * B : ℝ≥0) * eLpNorm f p volume ∧
      Tendsto (fun q : ℤ × ℤ ↦ eLpNorm ((fun x ↦
        ∫ z : Ioi (0 : ℝ) × (ℤ → Fin 2), ∑ j ∈ Finset.Ico q.1 q.2,
          randomHaarShiftGeneration k f z.1 j z.2 x ∂ρ) -
          fun x ↦ ∫ z, g (z, x) ∂ρ) p volume)
        (atBot ×ˢ atTop) (𝓝 0) ∧
      ∀ᵐ x ∂volume, Tendsto (fun q : ℤ × ℤ ↦
        ∫ z : Ioi (0 : ℝ) × (ℤ → Fin 2), ∑ j ∈ Finset.Ico q.1 q.2,
          randomHaarShiftGeneration k f z.1 j z.2 x ∂ρ)
        (atBot ×ˢ atTop) (𝓝 (∫ z, g (z, x) ∂ρ)) := by
  obtain ⟨g, hgm, hb, hLp, hae⟩ :=
    exists_tendsto_eLpNorm_ae_tendsto_sum_randomHaarShiftGeneration_dilation
      (ρ := ρ) hk hc hA hB hp hp_top hf
  let S := fun (q : ℤ × ℤ) (z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ) ↦
    ∑ j ∈ Finset.Ico q.1 q.2, randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hS (q) : MemLp (S q) p (ρ.prod volume) :=
    memLp_sum_randomHaarShiftGeneration_dilation hk hc hA hB hp_top hf q.1 q.2
  have hg := hgm.comp_measurePreserving Measure.measurePreserving_swap
  have hnorm := (eLpNorm_integral_prod_left_le hp.le (g ∘ Prod.swap)).trans
    ((eLpNorm_comp_measurePreserving hgm.aestronglyMeasurable
      Measure.measurePreserving_swap).trans_le hb)
  refine ⟨g, hgm, hb, hLp, hae, hg.integral_prod_left hp.le, hnorm, ?_,
    ae_tendsto_integral_sum_randomHaarShiftGeneration_dilation
      hk hc hA hB hp hp_top hf hae⟩
  refine tendsto_nhds_bot_mono hLp (.of_forall fun q ↦ ?_)
  have heq : (fun x ↦ (∫ z, S q (z, x) ∂ρ) - ∫ z, g (z, x) ∂ρ) =ᵐ[volume]
      fun x ↦ ∫ z, (S q (z, x) - g (z, x)) ∂ρ := by
    filter_upwards [((hS q).comp_measurePreserving
      Measure.measurePreserving_swap).ae_memLp_prod_right, hg.ae_memLp_prod_right]
      with x hx hy
    exact (integral_sub (hx.integrable hp.le) (hy.integrable hp.le)).symm
  exact (eLpNorm_congr_ae heq).le.trans
    ((eLpNorm_integral_prod_left_le hp.le ((S q - g) ∘ Prod.swap)).trans_eq
      (eLpNorm_comp_measurePreserving ((hS q).sub hgm).aestronglyMeasurable
        Measure.measurePreserving_swap))

end TauCeti
