/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Maximal
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Maximal dyadic correlation convolutions and their limits

Averaging a Haar block shift over random dyadic grids preserves its two-cutoff maximal
inequality. Consequently the consecutive sums of convolutions of dyadic dilates of its
correlation kernel with an `Lᵖ` input converge almost everywhere and in Bochner `Lᵖ`, with
the fine and coarse cutoffs varying independently. The limit has `Lᵖ` norm at most `A B`
times the input `Lᵖ` norm, while the pointwise supremum has `Lᵖ` norm at most `2 p' A B`
times the input `Lᵖ` norm, where `p' = p / (p - 1)`. These statements apply for `1 < p < ∞`
and real Banach fibres with finite lower and upper real-sign randomized martingale bounds
`A` and `B`, respectively. They cover both the even Haar correlation and Petermichl's odd
correlation, at every positive base scale.

The maximal estimate supplies an integrable majorant in the grid variable at almost every
spatial point. This justifies passing the almost-everywhere grid limits through the Bochner
average; bounds for individual finite windows would not suffice for this passage.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (averaging dyadic shifts).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Convolution

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} {A B : ℝ≥0} {d : ℕ} {c : ℕ → ℝ} {k : ℝ → ℝ} {f : ℝ → X}
  (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
  (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
  (hB : UMD.RandomBound X true p B) (hp : 1 < p) (hp_top : p ≠ ∞)
  (hf : MemLp f p volume) {r : ℝ} (hr : 0 < r)

include hk hc hA hB hp hp_top hf hr

omit [CompleteSpace X] hc hA hB hp hp_top hf hr in
private theorem measurable_iSup_sum_randomHaarShiftGeneration
    (hf : AEStronglyMeasurable f volume) (r : ℝ) :
    Measurable (fun z : ℝ × (ℤ → Fin 2) ↦ ⨆ m : ℤ, ⨆ n : ℤ,
      ‖∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f r j z.2 z.1‖ₑ) :=
  .iSup fun m ↦ .iSup fun n ↦
    (Finset.stronglyMeasurable_fun_sum (Finset.Ico m n) fun j _ ↦
      stronglyMeasurable_randomHaarShiftGeneration (measurable_of_eq_sum_haarStep hk)
        hf r j).eNorm

private theorem eLpNorm_lintegral_iSup_sum_randomHaarShiftGeneration_le :
    eLpNorm (fun x ↦ ∫⁻ ω, ⨆ m : ℤ, ⨆ n : ℤ,
      ‖∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f r j ω x‖ₑ
        ∂randomDyadicGridLaw) p volume ≤
      2 * (p / (p - 1)) * (A * B : ℝ≥0) * eLpNorm f p volume := by
  have hm := measurable_iSup_sum_randomHaarShiftGeneration hk hf.aestronglyMeasurable r
  simpa only [one_mul, lintegral_one, measure_univ] using
    eLpNorm_lintegral_mul_le_of_eLpNorm_le (μ := volume) (ν := randomDyadicGridLaw)
      (f := fun _ ↦ 1) aemeasurable_const
      hm.aemeasurable hp.le (.of_forall fun ω ↦
        eLpNorm_iSup_eNorm_sum_randomHaarShiftGeneration_le hk hc hA hB hp hp_top hf hr ω)

/-- **Two-cutoff maximal inequality for dyadic correlation convolutions.** The `Lᵖ` norm of
the pointwise supremum over all integer windows is at most `2 p' A B` times the input `Lᵖ`
norm, uniformly in the positive base scale and in the depth of the bounded Haar block
generator. -/
theorem eLpNorm_iSup_eNorm_sum_dyadic_convolution_le :
    eLpNorm (fun x ↦ ⨆ m : ℤ, ⨆ n : ℤ, ‖∑ j ∈ Finset.Ico m n,
      ((fun t ↦ ((2 : ℝ) ^ j * r)⁻¹ * shiftCorrelation k
        (t / ((2 : ℝ) ^ j * r))) ⋆ f) x‖ₑ) p volume ≤
      2 * (p / (p - 1)) * (A * B : ℝ≥0) * eLpNorm f p volume := by
  let S (q : ℤ × ℤ) (z : ℝ × (ℤ → Fin 2)) :=
    ∑ j ∈ Finset.Ico q.1 q.2, randomHaarShiftGeneration k f r j z.2 z.1
  have heq (m n : ℤ) (x : ℝ) : (∫ ω, S (m, n) (x, ω) ∂randomDyadicGridLaw) =
      ∑ j ∈ Finset.Ico m n,
        ((fun t ↦ ((2 : ℝ) ^ j * r)⁻¹ * shiftCorrelation k
          (t / ((2 : ℝ) ^ j * r))) ⋆ f) x := by
    simpa only [one_smul] using integral_sum_randomHaarShiftGeneration hr
      (measurable_of_eq_sum_haarStep hk) (norm_le_of_eq_sum_haarStep hk)
      (support_subset_Ico_of_eq_sum_haarStep hk) (hf.locallyIntegrable hp.le)
      (Finset.Ico m n) (fun _ ↦ (1 : ℝ)) x
  have hSm (q) : StronglyMeasurable (fun x ↦ ∫ ω, S q (x, ω) ∂randomDyadicGridLaw) :=
    (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      stronglyMeasurable_randomHaarShiftGeneration (measurable_of_eq_sum_haarStep hk)
        hf.aestronglyMeasurable r j).integral_prod_right'
  simp_rw [← heq]
  refine (eLpNorm_mono_eNorm
    (Measurable.iSup fun m ↦ .iSup fun n ↦ (hSm (m, n)).eNorm).aestronglyMeasurable
    (fun x ↦ ?_)).trans
    (eLpNorm_lintegral_iSup_sum_randomHaarShiftGeneration_le hk hc hA hB hp hp_top hf hr)
  simp only [eNorm_eq_self]
  refine iSup_le fun m ↦ iSup_le fun n ↦
    (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω ↦ ?_)
  exact le_iSup_of_le m (le_iSup_of_le n le_rfl)

private theorem ae_exists_tendsto_sum_dyadic_convolution :
    ∀ᵐ x ∂volume, ∃ y : X, Tendsto (fun q : ℤ × ℤ ↦ ∑ j ∈ Finset.Ico q.1 q.2,
      ((fun t ↦ ((2 : ℝ) ^ j * r)⁻¹ * shiftCorrelation k
        (t / ((2 : ℝ) ^ j * r))) ⋆ f) x) (atBot ×ˢ atTop) (𝓝 y) := by
  let S (q : ℤ × ℤ) (z : ℝ × (ℤ → Fin 2)) :=
    ∑ j ∈ Finset.Ico q.1 q.2, randomHaarShiftGeneration k f r j z.2 z.1
  let M (z : ℝ × (ℤ → Fin 2)) := ⨆ m : ℤ, ⨆ n : ℤ, ‖S (m, n) z‖ₑ
  have hSm (q) : StronglyMeasurable (S q) :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      stronglyMeasurable_randomHaarShiftGeneration (measurable_of_eq_sum_haarStep hk)
        hf.aestronglyMeasurable r j
  have hMm : Measurable M :=
    measurable_iSup_sum_randomHaarShiftGeneration hk hf.aestronglyMeasurable r
  -- The convergence event is measurable even when the fibre is not separable.
  have hlim : ∀ᵐ x ∂volume, ∀ᵐ ω ∂randomDyadicGridLaw,
      ∃ y : X, Tendsto (fun q ↦ S q (x, ω)) (atBot ×ˢ atTop) (𝓝 y) := by
    apply (Measure.ae_ae_comm (StronglyMeasurable.measurableSet_exists_tendsto hSm)).2
    exact .of_forall fun ω ↦ (exists_memLp_ae_tendsto_sum_randomHaarShiftGeneration
      hk hc hA hB hp.le hp_top hf hr ω).choose_spec.2.2.mono fun x hx ↦ ⟨_, hx⟩
  have hW : MemLp (fun x ↦ ∫⁻ ω, M (x, ω) ∂randomDyadicGridLaw) p volume :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2
      ((eLpNorm_lintegral_iSup_sum_randomHaarShiftGeneration_le
        hk hc hA hB hp hp_top hf hr).trans_lt (by
          have : p - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
          finiteness))
  filter_upwards [hlim, ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans hp).ne'
    hW.eLpNorm_lt_top.ne]
    with x hx hWx
  have hMx : ∀ᵐ ω ∂randomDyadicGridLaw, M (x, ω) ≠ ∞ :=
    (ae_lt_top (hMm.comp measurable_prodMk_left) hWx.ne).mono fun _ h ↦ h.ne
  -- The averaged maximal bound makes the grid majorant integrable at this spatial point.
  refine ⟨∫ ω, limUnder (atBot ×ˢ atTop) (fun q ↦ S q (x, ω)) ∂randomDyadicGridLaw, ?_⟩
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun q ω ↦ S q (x, ω))
    (f := fun ω ↦ limUnder (atBot ×ˢ atTop) (fun q ↦ S q (x, ω)))
    (l := atBot ×ˢ atTop)
    (fun ω ↦ (M (x, ω)).toReal)
    (.of_forall fun q ↦ ((hSm q).comp_measurable measurable_prodMk_left).aestronglyMeasurable)
    (.of_forall fun q ↦ hMx.mono fun ω hω ↦ by
      rw [← toReal_eNorm (S q (x, ω))]
      exact ENNReal.toReal_mono hω (le_iSup_of_le q.1 (le_iSup_of_le q.2 le_rfl)))
    (integrable_toReal_of_lintegral_ne_top
      (hMm.comp measurable_prodMk_left).aemeasurable hWx.ne)
    (hx.mono fun ω hω ↦ tendsto_nhds_limUnder hω)
  apply ht.congr
  intro q
  simpa only [one_smul] using (integral_sum_randomHaarShiftGeneration hr
    (measurable_of_eq_sum_haarStep hk) (norm_le_of_eq_sum_haarStep hk)
    (support_subset_Ico_of_eq_sum_haarStep hk) (hf.locallyIntegrable hp.le)
    (Finset.Ico q.1 q.2) (fun _ ↦ (1 : ℝ)) x)

/-- Dyadic correlation convolutions of a bounded Haar block generator converge in `Lᵖ` and
almost everywhere, with independent fine and coarse cutoffs. The limit retains the bound
`A B` of the finite shifts, without the maximal-inequality factor. -/
theorem exists_tendsto_eLpNorm_ae_tendsto_sum_dyadic_convolution :
    ∃ g : ℝ → X, MemLp g p volume ∧
      eLpNorm g p volume ≤ (A * B : ℝ≥0) * eLpNorm f p volume ∧
      Tendsto (fun q : ℤ × ℤ ↦ eLpNorm ((fun x ↦ ∑ j ∈ Finset.Ico q.1 q.2,
        ((fun t ↦ ((2 : ℝ) ^ j * r)⁻¹ * shiftCorrelation k
          (t / ((2 : ℝ) ^ j * r))) ⋆ f) x) - g) p volume)
        (atBot ×ˢ atTop) (𝓝 0) ∧
      ∀ᵐ x ∂volume, Tendsto (fun q : ℤ × ℤ ↦ ∑ j ∈ Finset.Ico q.1 q.2,
        ((fun t ↦ ((2 : ℝ) ^ j * r)⁻¹ * shiftCorrelation k
          (t / ((2 : ℝ) ^ j * r))) ⋆ f) x) (atBot ×ˢ atTop) (𝓝 (g x)) := by
  let S (q : ℤ × ℤ) (x : ℝ) := ∑ j ∈ Finset.Ico q.1 q.2,
    ((fun t ↦ ((2 : ℝ) ^ j * r)⁻¹ * shiftCorrelation k
      (t / ((2 : ℝ) ^ j * r))) ⋆ f) x
  let g (x : ℝ) := limUnder (atBot ×ˢ atTop) (fun q ↦ S q x)
  have hbound (q) : eLpNorm (S q) p volume ≤ (A * B : ℝ≥0) * eLpNorm f p volume := by
    simpa only [one_smul] using
      eLpNorm_sum_dyadic_convolution_le_of_randomHaarShiftGeneration_bound hp.le hp_top hr
        (measurable_of_eq_sum_haarStep hk) (norm_le_of_eq_sum_haarStep hk)
        (support_subset_Ico_of_eq_sum_haarStep hk) (hf.locallyIntegrable hp.le)
        (Finset.Ico q.1 q.2) (fun _ ↦ (1 : ℝ)) _ (.of_forall fun ω ↦ by
          simpa only [one_smul] using
            eLpNorm_sum_randomHaarShiftGeneration_le hk hc hA hB hp.le hp_top hf hr ω q.1 q.2)
  have hSm (q) := aestronglyMeasurable_of_eLpNorm_ne_top
    (ne_top_of_le_ne_top (by finiteness) (hbound q))
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun q ↦ S q x) (atBot ×ˢ atTop) (𝓝 (g x)) :=
    (ae_exists_tendsto_sum_dyadic_convolution hk hc hA hB hp hp_top hf hr).mono
      fun x hx ↦ tendsto_nhds_limUnder hx
  have hgm := aestronglyMeasurable_of_tendsto_ae (atBot ×ˢ atTop) hSm hlim
  have hb := Lp.eLpNorm_le_of_ae_tendsto (.of_forall hbound) hSm hgm hlim
  let M (x : ℝ) := ⨆ m : ℤ, ⨆ n : ℤ, ‖S (m, n) x‖ₑ
  have hM : MemLp M p volume :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2
      ((eLpNorm_iSup_eNorm_sum_dyadic_convolution_le hk hc hA hB hp hp_top hf hr).trans_lt (by
        have : p - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
        finiteness))
  refine ⟨g, (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2
    (hb.trans_lt (by finiteness)), hb, ?_, hlim⟩
  have hle (q x) : ‖S q x‖ₑ ≤ M x := le_iSup_of_le q.1 (le_iSup_of_le q.2 le_rfl)
  refine tendsto_eLpNorm_sub_of_ae_tendsto hp_top (.of_forall hSm) hM
    (C := 2) (.of_forall fun q ↦ ?_) hlim
  filter_upwards [hlim] with x hx
  rw [eNorm_eq_self, ENNReal.coe_ofNat, two_mul]
  exact eNorm_sub_le.trans (add_le_add (hle q x)
    (le_of_tendsto hx.eNorm (.of_forall fun j ↦ hle j x)))

end TauCeti
