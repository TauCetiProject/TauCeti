/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Martingale
public import TauCeti.MeasureTheory.Measure.AtomMixture
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.StopLoss
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.StochasticOrder.Basic

/-!
# Submartingale kernels and increasing convex order

An extra atom at the bottom of each law balances the means. A martingale kernel for
these enlarged laws, applied to the original input, lands below the target in usual
stochastic order. An ordered transition completes the construction.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A common weight on two extra point masses turns increasing convex order into
convex order when the input atom bounds the input from below and the new means agree. -/
theorem IncreasingConvexOrderLE.convexOrderLE_atomMixture
    (h : IncreasingConvexOrderLE μ ν) {a b : ℝ} (ha : ∀ᵐ x ∂μ, a ≤ x) (w : unitInterval)
    (hm : (w : ℝ) * a + (1 - (w : ℝ)) * (∫ x, x ∂μ) =
      (w : ℝ) * b + (1 - (w : ℝ)) * (∫ x, x ∂ν)) :
    ConvexOrderLE (μ.atomMixture a w) (ν.atomMixture b w) := by
  have hi : Integrable (fun x ↦ x) μ := h.integrable_left
  have hj : Integrable (fun x ↦ x) ν := h.integrable_right
  refine convexOrderLE_iff_stopLoss.mpr ⟨_root_.Integrable.atomMixture hi a w,
    _root_.Integrable.atomMixture hj b w, ?_, ?_⟩
  · simpa only [Measure.integral_atomMixture μ a w (fun x ↦ x) hi,
      Measure.integral_atomMixture ν b w (fun x ↦ x) hj, smul_eq_mul] using hm
  intro t
  have hu := hi.max_sub_zero (measure_ne_top _ _) (t := t)
  have hv := hj.max_sub_zero (measure_ne_top _ _) (t := t)
  rw [Measure.integral_atomMixture μ a w _ hu, Measure.integral_atomMixture ν b w _ hv]
  simp only [smul_eq_mul]
  have hw := unitInterval.nonneg w
  have hw' := sub_nonneg.mpr (unitInterval.le_one w)
  rcases le_total a t with hat | hta
  · rw [max_eq_right (sub_nonpos.mpr hat), mul_zero]
    exact add_le_add (mul_nonneg hw (le_max_right _ _))
      (mul_le_mul_of_nonneg_left (h.integral_max_sub_zero_le t) hw')
  · have he : ∫ x, max (x - t) 0 ∂μ = (∫ x, x ∂μ) - t := by
      rw [integral_congr_ae (ha.mono fun _ hx ↦ max_eq_left (sub_nonneg.mpr (hta.trans hx))),
        integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    have hg : (∫ x, x ∂ν) - t ≤ ∫ x, max (x - t) 0 ∂ν := by
      simpa only [Pi.sub_apply, integral_sub hj (integrable_const t), integral_const, probReal_univ,
        one_smul, id_eq] using
        integral_mono (hj.sub (integrable_const t)) hv (fun x ↦ le_max_left _ _)
    rw [he, max_eq_left (sub_nonneg.mpr hta)]
    linarith only [hm, mul_le_mul_of_nonneg_left hg hw',
      mul_le_mul_of_nonneg_left (le_max_left (a := b - t) (b := 0)) hw]

/-- The usual stochastic order admits a transition supported on `[x, ∞)` for almost
every starting point `x`. -/
theorem exists_kernel_ae_ge_of_cdf_le (h : ∀ x, cdf ν x ≤ cdf μ x) :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ν = κ ∘ₘ μ ∧
      ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, x ≤ y := by
  obtain ⟨π, hπ, hle⟩ := (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le μ ν).mpr h
  have := hπ.isFiniteMeasure
  refine ⟨π.condKernel, inferInstance, hπ.condKernel_comp.symm, ?_⟩
  apply Measure.ae_ae_of_ae_compProd (p := fun p : ℝ × ℝ ↦ p.1 ≤ p.2)
  rwa [hπ.compProd_condKernel]

omit [IsProbabilityMeasure μ] in
/-- A martingale transition followed by an ordered one is a submartingale transition. -/
private theorem ae_le_integral_comp {D K : Kernel ℝ ℝ} [IsMarkovKernel K]
    (hm : ∀ᵐ x ∂μ, Integrable id (D x) ∧ ∫ y, y ∂D x = x)
    (hK : ∀ᵐ y ∂(D ∘ₘ μ), ∀ᵐ z ∂K y, y ≤ z)
    (hi : Integrable id ((K ∘ₖ D) ∘ₘ μ)) :
    ∀ᵐ x ∂μ, Integrable id ((K ∘ₖ D) x) ∧ x ≤ ∫ z, z ∂(K ∘ₖ D) x := by
  filter_upwards [hm, Measure.ae_ae_of_ae_comp hK,
    Measure.ae_integrable_of_integrable_comp hi] with x hx hle hint
  refine ⟨hint, ?_⟩
  change Integrable id (K ∘ₘ D x) at hint
  change x ≤ ∫ z, id z ∂(K ∘ₘ D x)
  rw [Measure.integral_bind K.aemeasurable hint]
  refine hx.2.symm.le.trans ?_
  refine integral_mono_ae hx.1 (Measure.integrable_integral_bind K.aemeasurable hint) ?_
  filter_upwards [hle, Measure.ae_integrable_of_integrable_comp hint] with y hy hyi
  simpa using integral_mono_ae (integrable_const y) hyi hy

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Clipping the input at any lower bound of the output preserves increasing convex order. -/
theorem IncreasingConvexOrderLE.map_max_left [IsFiniteMeasure μ]
    (h : IncreasingConvexOrderLE μ ν) {a : ℝ}
    (ha : ∀ᵐ x ∂ν, a ≤ x) : IncreasingConvexOrderLE (μ.map fun x ↦ max x a) ν := by
  have hf : Measurable (fun x ↦ max x a) := measurable_id.max measurable_const
  refine increasingConvexOrderLE_def.mpr ⟨
    (integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable).mpr
    (h.integrable_left.sup (integrable_const a)), h.integrable_right, ?_⟩
  intro φ hm hc hi hj
  have he : (φ ∘ fun x ↦ max x a) =ᵐ[ν] φ :=
    ha.mono fun _ hx ↦ congrArg φ (max_eq_left hx)
  have hc' : ConvexOn ℝ univ (φ ∘ fun x ↦ max x a) := by
    have heq : (φ ∘ fun x ↦ max x a) = φ ⊔ (fun _ ↦ φ a) :=
      funext fun _ ↦ hm.map_max
    rw [heq]
    exact hc.sup (convexOn_const _ convex_univ)
  rw [integral_map hf.aemeasurable hi.aestronglyMeasurable]
  exact (h.integral_le (hm.comp (monotone_id.sup monotone_const)) hc'
    (hi.comp_measurable hf) (hj.congr he.symm)).trans_eq (integral_congr_ae he)

/-- Removing the added atom from the input of a transition yields a law below the original
output in usual stochastic order when the added output atom is a lower bound. -/
private theorem cdf_le_comp_of_atomMixture {D : Kernel ℝ ℝ} [IsMarkovKernel D]
    {a b : ℝ} (hb : ∀ᵐ y ∂ν, b ≤ y)
    (hD : ν.atomMixture b unitInterval.half = D ∘ₘ μ.atomMixture a unitInterval.half)
    (x : ℝ) : cdf ν x ≤ cdf (D ∘ₘ μ) x := by
  rcases lt_or_ge x b with hx | hx
  · have hz : ν (Iic x) = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hb.mono fun _ hy ↦ (hx.trans_le hy).not_ge)
    refine le_trans ?_ (cdf_nonneg _ _)
    simp [cdf_eq_real, measureReal_def, hz]
  have hw : ENNReal.ofReal (unitInterval.half : ℝ) +
      ENNReal.ofReal (1 - (unitInterval.half : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_add (unitInterval.nonneg _) (sub_nonneg.mpr (unitInterval.le_one _))]
    simp
  have he := congrArg (fun ρ ↦ cdf ρ x) hD
  change cdf _ x = cdf _ x at he
  rw [Measure.atomMixture_def, Measure.atomMixture_def, Measure.comp_add,
    Measure.comp_smul, Measure.comp_smul, Measure.cdf_smul_add_smul hw,
    Measure.cdf_smul_add_smul hw, Probability.cdf_dirac, ite_eq_left hx,
    ENNReal.toReal_ofReal (unitInterval.nonneg _),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (unitInterval.le_one _)), unitInterval.coe_half] at he
  linarith only [he, cdf_le_one (D ∘ₘ Measure.dirac a) x]

private theorem IncreasingConvexOrderLE.exists_submartingale_kernel_aux
    (h : IncreasingConvexOrderLE μ ν) {a : ℝ} (ha : ∀ᵐ x ∂μ, a ≤ x)
    (ha' : ∀ᵐ y ∂ν, a ≤ y) {K : Set ℝ} (hK : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K) :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ν = κ ∘ₘ μ ∧
      ∀ᵐ x ∂μ, Integrable id (κ x) ∧ x ≤ ∫ y, y ∂κ x := by
  let b := a + (∫ x, x ∂μ) - ∫ x, x ∂ν
  have hb : b ≤ a := sub_le_iff_le_add.mpr (by linarith [h.integral_id_le])
  have hl := h.convexOrderLE_atomMixture (b := b) ha unitInterval.half (by
    rw [unitInterval.coe_half]
    dsimp [b]
    ring)
  have ht : ∀ᵐ y ∂(ν.atomMixture b unitInterval.half), y ∈ insert b K := by
    rw [ae_iff]
    change ν.atomMixture b unitInterval.half (insert b K)ᶜ = 0
    have hz : ν (insert b K)ᶜ = 0 := ae_iff.mp (hν.mono fun _ hy ↦ mem_insert_of_mem _ hy)
    rw [Measure.atomMixture_apply _ _ _ (hK.insert b).measurableSet.compl, hz]
    simp
  obtain ⟨D, hD, hcomp, hm⟩ :=
    (convexOrderLE_iff_exists_martingale_kernel_of_isCompact (hK.insert b) ht).mp hl
  have hac : μ ≪ μ.atomMixture a unitInterval.half := by
    rw [Measure.atomMixture_def]
    exact (Measure.absolutelyContinuous_smul (by norm_num [unitInterval.coe_half])).add_right' _
  obtain ⟨L, hL, he, hle⟩ := exists_kernel_ae_ge_of_cdf_le
    (cdf_le_comp_of_atomMixture (ha'.mono fun _ hy ↦ hb.trans hy) hcomp)
  rw [Measure.comp_assoc] at he
  exact ⟨L ∘ₖ D, inferInstance, he, ae_le_integral_comp (hac.ae_le hm) hle
    (he ▸ h.integrable_right)⟩

/-- **Submartingale form of Strassen's theorem on the line with compact upper law.**
The lower law can have unbounded support to the left. -/
theorem increasingConvexOrderLE_iff_exists_submartingale_kernel_of_isCompact
    (hμ : Integrable id μ) {K : Set ℝ} (hK : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K) :
    IncreasingConvexOrderLE μ ν ↔ ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ν = κ ∘ₘ μ ∧
      ∀ᵐ x ∂μ, Integrable id (κ x) ∧ x ≤ ∫ y, y ∂κ x := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hK.bddBelow
    let f := fun x ↦ max x a
    have hf : Measurable f := measurable_id.max measurable_const
    have ha' : ∀ᵐ y ∂ν, a ≤ y := hν.mono fun _ hy ↦ ha hy
    have hfa : ∀ᵐ x ∂(μ.map f), a ≤ x :=
      ae_map_iff hf.aemeasurable measurableSet_Ici |>.mpr (.of_forall fun x ↦ le_max_right x a)
    obtain ⟨D, hD, he, hm⟩ :=
      (h.map_max_left ha').exists_submartingale_kernel_aux hfa ha' hK hν
    rw [← Measure.deterministic_comp_eq_map hf, Measure.comp_assoc,
      Kernel.comp_deterministic_eq_comap] at he
    refine ⟨D.comap f hf, inferInstance, he, ?_⟩
    filter_upwards [ae_of_ae_map hf.aemeasurable hm] with x hx
    exact ⟨hx.1, (le_max_left x a).trans hx.2⟩
  · rintro ⟨D, hD, rfl, hm⟩
    refine increasingConvexOrderLE_of_submartingale_kernel (.of_forall fun _ ↦ inferInstance)
      hμ ?_ (hm.mono fun _ hx ↦ hx.2)
    rw [← Measure.restrict_eq_self_of_ae_mem hν]
    exact continuous_id.continuousOn.integrableOn_compact hK

end TauCeti
