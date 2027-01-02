/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.Action.Overlap
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Integral.Dilation.BoundedKernel

/-!
# Translation kernels between a set and its complement

Let `κ` be an integrable function on an additive commutative group with an invariant measure `μ`,
and let `s` be a measurable set of finite measure. Integrating `κ (w - z)` over `z ∈ s` and
`w ∉ s` gives half the integral of `κ u` against the measure of `s ∆ (u +ᵥ s)`. On a
finite-dimensional real normed space the same double integral over a dilate `R • s`, divided by
`R ^ n` with `n` the dimension, tends to zero as `R → ∞`. Nothing is assumed about the boundary
of `s`.

## Main results

* `MeasurableSet.memLp_top_measureReal_symmDiff_vadd` and
  `MeasureTheory.Integrable.measureReal_symmDiff_vadd_smul`: the weight `μ.real (s ∆ (u +ᵥ s))`
  is bounded and measurable, so its product with an integrable function is integrable.
* `MeasureTheory.Integrable.two_smul_setIntegral_setIntegral_compl_comp_sub`: the double integral
  as a weighted integral of the kernel.
* `MeasureTheory.Integrable.inv_abs_pow_smul_two_smul_setIntegral_setIntegral_compl_comp_sub`:
  the same identity for a dilate of the set.
* `MeasureTheory.Integrable.tendsto_inv_pow_smul_setIntegral_setIntegral_compl_comp_sub`: the
  limit under dilation.
-/

public section

open Filter Module Set
open scoped ENNReal Pointwise symmDiff Topology

namespace MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Group

variable {α G : Type*} [MeasurableSpace α] {ν : Measure α} [AddGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant]
  {s : Set G} {f : α → G}

/-- For a measurable set `s` of finite measure and an almost everywhere measurable family of
translations `f`, the measure of `s ∆ (f a +ᵥ s)` is an essentially bounded function of `a`. -/
theorem _root_.MeasurableSet.memLp_top_measureReal_symmDiff_vadd (hs : MeasurableSet s)
    (hfin : μ s ≠ ∞) (hf : AEMeasurable f ν) :
    MemLp (fun a ↦ μ.real (s ∆ (f a +ᵥ s))) ∞ ν := by
  have hm : Measurable fun v : G ↦ μ.real (s ∆ (v +ᵥ s)) :=
    (measurable_measure_symmDiff_vadd hs hs).ennreal_toReal
  refine memLp_top_of_bound (hm.comp_aemeasurable hf).aestronglyMeasurable (μ.real s + μ.real s)
    (.of_forall fun a ↦ ?_)
  have hfin' : μ (f a +ᵥ s) ≠ ∞ := by rwa [measure_vadd]
  have hr : μ.real (f a +ᵥ s) = μ.real s := by rw [measureReal_def, measure_vadd, measureReal_def]
  rw [Real.norm_of_nonneg measureReal_nonneg]
  calc μ.real (s ∆ (f a +ᵥ s)) ≤ μ.real (s ∪ (f a +ᵥ s)) :=
        measureReal_mono symmDiff_subset_union (measure_union_ne_top hfin hfin')
    _ ≤ μ.real s + μ.real s := (measureReal_union_le _ _).trans_eq (by rw [hr])

/-- For a measurable set `s` of finite measure and an almost everywhere measurable family of
translations `f`, weighting an integrable function by the measure of `s ∆ (f a +ᵥ s)` keeps it
integrable. -/
theorem Integrable.measureReal_symmDiff_vadd_smul {κ : α → V} (hκ : Integrable κ ν)
    (hs : MeasurableSet s) (hfin : μ s ≠ ∞) (hf : AEMeasurable f ν) :
    Integrable (fun a ↦ μ.real (s ∆ (f a +ᵥ s)) • κ a) ν :=
  hκ.smul_of_top_right (hs.memLp_top_measureReal_symmDiff_vadd hfin hf)

end Group

/-- Let `κ` be integrable and let `s` be a measurable set of finite measure. Twice the integral of
`κ (w - z)` over `z ∈ s` and `w ∉ s` is the integral of `κ u` weighted by the measure of
`s ∆ (u +ᵥ s)`. -/
theorem Integrable.two_smul_setIntegral_setIntegral_compl_comp_sub {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] {κ : G → V} {s : Set G} (hκ : Integrable κ μ) (hs : MeasurableSet s)
    (hfin : μ s ≠ ∞) :
    (2 : ℝ) • ∫ z in s, ∫ w in sᶜ, κ (w - z) ∂μ ∂μ = ∫ u, μ.real (s ∆ (u +ᵥ s)) • κ u ∂μ := by
  by_cases hV : CompleteSpace V; swap; · simp [integral_of_not_completeSpace hV]
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hfin
  let F (z u : G) : V := ((u +ᵥ ·) ⁻¹' sᶜ).indicator (fun _ ↦ κ u) z
  have hF_eq : Function.uncurry F =
      ((fun p : G × G ↦ p.2 + p.1) ⁻¹' sᶜ).indicator (fun p ↦ κ p.2) := by
    ext ⟨z, u⟩
    by_cases h : u + z ∈ s <;> simp [F, h]
  have hF : Integrable (Function.uncurry F) ((μ.restrict s).prod μ) := by
    rw [hF_eq]
    exact (hκ.comp_snd _).indicator ((measurable_snd.add measurable_fst) hs.compl)
  have hshift (z : G) : ∫ w in sᶜ, κ (w - z) ∂μ = ∫ u, F z u ∂μ := by
    rw [← integral_indicator hs.compl, ← integral_add_right_eq_self _ z]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    by_cases h : u + z ∈ s <;> simp [F, h]
  simp_rw [hshift]
  rw [integral_integral_swap hF, ← MeasureTheory.integral_smul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have ht : MeasurableSet (u +ᵥ s) := hs.const_vadd u
  have hμt : μ (u +ᵥ s) = μ s := measure_vadd μ u s
  have h₁ : μ.real (s \ (u +ᵥ s)) = μ.real ((u +ᵥ s) \ s) := by
    rw [measureReal_def, measureReal_def, measure_sdiff_symm hs.nullMeasurableSet
      ht.nullMeasurableSet hμt.symm (measure_ne_top_of_subset inter_subset_left hfin)]
  have h₂ : μ.real (s \ (-u +ᵥ s)) = μ.real ((u +ᵥ s) \ s) := by
    rw [measureReal_def, measureReal_def, measure_sdiff_neg_vadd]
  dsimp only [F]
  rw [setIntegral_indicator (measurable_const_vadd u hs.compl), setIntegral_const, preimage_compl,
    ← Set.sdiff_eq, preimage_vadd, h₂, measureReal_symmDiff_eq hs ht hfin (hμt.trans_ne hfin), h₁,
    ← two_mul, mul_smul]

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {κ : E → V} {s : Set E}

/-- Let `κ` be integrable, let `s` be a measurable set of finite measure and let `n` be the
dimension. Twice the integral of `κ (w - z)` over `z ∈ R • s` and `w ∉ R • s`, divided by
`|R ^ n|`, is the integral of `κ u` weighted by the measure of `s ∆ ((R⁻¹ • u) +ᵥ s)`. For `R = 0`
both sides vanish. -/
theorem Integrable.inv_abs_pow_smul_two_smul_setIntegral_setIntegral_compl_comp_sub
    (hκ : Integrable κ μ) (hs : MeasurableSet s) (hfin : μ s ≠ ∞) (R : ℝ) :
    |R ^ finrank ℝ E|⁻¹ • (2 : ℝ) • ∫ z in R • s, ∫ w in (R • s)ᶜ, κ (w - z) ∂μ ∂μ =
      ∫ u, μ.real (s ∆ ((R⁻¹ • u) +ᵥ s)) • κ u ∂μ := by
  have hRs : μ (R • s) ≠ ∞ := by
    rw [Measure.addHaar_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  rw [hκ.two_smul_setIntegral_setIntegral_compl_comp_sub (hs.const_smul₀ R) hRs,
    ← MeasureTheory.integral_smul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rcases eq_or_ne R 0 with rfl | hR
  · by_cases hd : finrank ℝ E = 0
    · have := finrank_zero_iff.mp hd
      simp [Subsingleton.elim u 0]
    · simp [hd]
  · have hu : u +ᵥ R • s = R • ((R⁻¹ • u) +ᵥ s) := by
      simp only [← image_smul, ← image_vadd, image_image, vadd_eq_add, smul_add,
        smul_inv_smul₀ hR]
    have hn : |R ^ finrank ℝ E| ≠ 0 := abs_ne_zero.mpr (pow_ne_zero _ hR)
    rw [hu, ← smul_set_symmDiff₀ hR, measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def, mul_smul, inv_smul_smul₀ hn]

/-- Let `κ` be integrable, let `s` be a measurable set of finite measure and let `n` be the
dimension. The integral of `κ (w - z)` over `z ∈ R • s` and `w ∉ R • s`, divided by `R ^ n`,
tends to zero as `R → ∞`. -/
theorem Integrable.tendsto_inv_pow_smul_setIntegral_setIntegral_compl_comp_sub
    (hκ : Integrable κ μ) (hs : MeasurableSet s) (hfin : μ s ≠ ∞) :
    Tendsto (fun R : ℝ ↦ (R ^ finrank ℝ E)⁻¹ •
      ∫ z in R • s, ∫ w in (R • s)ᶜ, κ (w - z) ∂μ ∂μ) atTop (𝓝 0) := by
  have hφ : MemLp (fun v : E ↦ μ.real (s ∆ (-v +ᵥ s))) ∞ μ :=
    hs.memLp_top_measureReal_symmDiff_vadd hfin measurable_neg.aemeasurable
  have hφc : Continuous fun v : E ↦ μ.real (s ∆ (-v +ᵥ s)) :=
    (hs.nullMeasurableSet.continuous_measureReal_symmDiff_vadd hfin s).comp continuous_neg
  have h := ((hφ.tendsto_integral_comp_sub_smul_smul hφc.continuousAt hκ).comp
    (tendsto_inv_atTop_nhdsGT_zero.prodMk tendsto_const_nhds)).const_smul (2 : ℝ)⁻¹
  simp only [Function.comp_def, zero_sub, neg_neg, neg_zero, zero_vadd, symmDiff_self,
    bot_eq_empty, measureReal_empty, zero_smul, smul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [← hκ.inv_abs_pow_smul_two_smul_setIntegral_setIntegral_compl_comp_sub hs hfin,
    abs_of_pos (pow_pos hR _), smul_comm, inv_smul_smul₀ two_ne_zero]

end Dilation

end MeasureTheory
