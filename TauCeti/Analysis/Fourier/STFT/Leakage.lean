/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.TraceDefect
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Leakage under dilation of a phase region

The energy of the self-STFT crossing from a region to its complement is a weighted
integral of the volume lost in translation. Under dilation in both position and
frequency, leakage divided by the volume scaling factor tends to zero. This holds
for every square-integrable window and every measurable region of finite volume.

For unit windows, this energy is the trace defect of the concentration operator.
Thus the number of eigenvalues in any fixed closed subinterval of `(0, 1)` grows
more slowly than the volume scaling factor. Compare Abreu–Gröchenig–Romero,
*On accumulated spectrograms* (arXiv:1404.7713v2), Proposition 1.1, p. 3, on
superlevel counts for compact regions.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Pointwise symmDiff ENNReal

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

/-- Energy crossing from a region to its complement, with product volume and
`stft g g z = ⟪π(z)g, g⟫` linear in the second slot. The shift translates before
modulating by the positive Fourier character. -/
def leakage (g : H) (Ω : Set (E × E)) : ℝ :=
  ∫ z in Ω, ∫ w in Ωᶜ, ‖stft g g (w - z)‖ ^ 2

/-- The iterated energy integral defining leakage. -/
theorem leakage_def (g : H) (Ω : Set (E × E)) :
    leakage g Ω = ∫ z in Ω, ∫ w in Ωᶜ, ‖stft g g (w - z)‖ ^ 2 := (rfl)

variable {Ω : Set (E × E)}

/-- Leakage is nonnegative for every window and region. -/
theorem leakage_nonneg (g : H) (Ω : Set (E × E)) : 0 ≤ leakage g Ω := by
  rw [leakage_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

@[simp] theorem leakage_zero (Ω : Set (E × E)) : leakage (0 : H) Ω = 0 := by
  simp [leakage_def]

@[simp] theorem leakage_of_measure_zero (g : H) (hΩ : volume Ω = 0) : leakage g Ω = 0 := by
  simp [leakage_def, hΩ]

@[simp] theorem leakage_univ (g : H) : leakage g univ = 0 := by
  simp [leakage_def]

/-- The integral defining leakage is absolutely convergent for every finite-volume
region. The windows can differ and the outer region can be paired with any set. -/
theorem integrable_norm_stft_sub_sq (g f : H) (hfin : volume Ω ≠ ∞) (S : Set (E × E)) :
    Integrable (fun p : (E × E) × (E × E) ↦ ‖stft g f (p.2 - p.1)‖ ^ 2)
      ((volume.restrict Ω).prod (volume.restrict S)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hfin
  refine Integrable.mono_measure ?_ (Measure.prod_mono le_rfl Measure.restrict_le_self)
  exact (measurePreserving_prod_sub (volume.restrict Ω) volume).integrable_comp_of_integrable
    ((memLp_stft g f).norm.integrable_sq.comp_snd (volume.restrict Ω))

/-- Twice the leakage is the integral of the symmetric difference volume against
the squared modulus of the self-STFT. -/
theorem two_mul_leakage_eq_integral (g : H) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) :
    2 * leakage g Ω = ∫ u, ‖stft g g u‖ ^ 2 * volume.real (Ω ∆ (u +ᵥ Ω)) := by
  let κ (u : E × E) := ‖stft g g u‖ ^ 2
  have hκ : Integrable κ := (memLp_stft g g).norm.integrable_sq
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hfin
  let F (z u : E × E) := ((u +ᵥ ·) ⁻¹' Ωᶜ).indicator (fun _ ↦ κ u) z
  have hF : Integrable (Function.uncurry F) ((volume.restrict Ω).prod volume) :=
    (hκ.comp_snd _).indicator ((measurable_snd.add measurable_fst) hΩ.compl)
  have hshift (z : E × E) : (∫ w in Ωᶜ, κ (w - z)) = ∫ u, F z u := by
    rw [← integral_indicator hΩ.compl, ← integral_add_right_eq_self _ z]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    by_cases hu : u + z ∈ Ω <;> simp [F, vadd_eq_add, hu]
  rw [leakage_def]
  dsimp only [κ] at hshift
  simp_rw [hshift]
  rw [integral_integral_swap hF, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have ht := hΩ.const_vadd (-u)
  have hf : volume (-u +ᵥ Ω) ≠ ∞ := by rwa [measure_vadd]
  have he : volume.real (Ω \ (-u +ᵥ Ω)) = volume.real ((-u +ᵥ Ω) \ Ω) := by
    apply add_left_cancel (a := volume.real (Ω ∩ (-u +ᵥ Ω)))
    rw [measureReal_inter_add_sdiff ht hfin, inter_comm, measureReal_inter_add_sdiff hΩ hf,
      measureReal_def, measureReal_def, measure_vadd]
  have hs : volume.real (Ω ∆ (u +ᵥ Ω)) = volume.real ((-u +ᵥ Ω) ∆ Ω) := by
    simp only [measureReal_def, measure_neg_vadd_symmDiff]
  dsimp only [F, κ]
  rw [setIntegral_indicator (measurable_const_vadd u hΩ.compl), setIntegral_const,
    preimage_compl, ← Set.sdiff_eq, preimage_vadd u Ω, smul_eq_mul]
  rw [hs, measureReal_symmDiff_eq ht hΩ hf hfin, he]
  ring

/-- In dimension zero every phase region is empty or full, so leakage vanishes. -/
@[simp] theorem leakage_of_subsingleton [Subsingleton E] (g : H) (Ω : Set (E × E)) :
    leakage g Ω = 0 := by
  rcases Ω.eq_empty_or_nonempty with rfl | h
  · simp
  · simp [Subsingleton.eq_univ_of_nonempty h]

/-- Dilation acts on both phase coordinates. Its Jacobian is the even power
`R ^ (2 * Module.finrank ℝ E)`, also for negative dilations. At zero the identity
uses the convention `x / 0 = 0` in positive dimension. -/
theorem two_mul_leakage_smul_div (g : H) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) (R : ℝ) :
    2 * leakage g (R • Ω) / R ^ (2 * Module.finrank ℝ E) =
      ∫ u, ‖stft g g u‖ ^ 2 * volume.real (Ω ∆ ((R⁻¹ • u) +ᵥ Ω)) := by
  rcases eq_or_ne R 0 with rfl | hr
  · by_cases hd : Module.finrank ℝ E = 0
    · have := Module.finrank_zero_iff.mp hd
      simp
    · simp [hd]
  have hR : volume (R • Ω) ≠ ∞ := by
    rw [Measure.addHaar_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  rw [two_mul_leakage_eq_integral g (hΩ.const_smul₀ _) hR, ← integral_div]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have hu : R • ((R⁻¹ • u) +ᵥ Ω) = u +ᵥ (R • Ω) := by
    simp only [← image_smul, ← image_vadd, image_image, vadd_eq_add, smul_add,
      smul_inv_smul₀ hr]
  have hn : 0 ≤ R ^ (2 * Module.finrank ℝ E) := by rw [pow_mul]; positivity
  dsimp only
  rw [← hu, ← smul_set_symmDiff₀ hr]
  simp only [measureReal_def, Measure.addHaar_smul, Module.finrank_prod, ← two_mul,
    abs_of_nonneg hn, ENNReal.toReal_mul, ENNReal.toReal_ofReal hn]
  field_simp

/-- Leakage is little-o of the volume scaling factor. No boundary regularity
or moment condition on the window is required. -/
theorem tendsto_leakage_div (g : H) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) :
    Tendsto (fun R : ℝ ↦ leakage g (R • Ω) / R ^ (2 * Module.finrank ℝ E)) atTop (𝓝 0) := by
  let κ (u : E × E) := ‖stft g g u‖ ^ 2
  have hκ : Integrable κ := (memLp_stft g g).norm.integrable_sq
  let F (R : ℝ) (u : E × E) := κ u * volume.real (Ω ∆ ((R⁻¹ • u) +ᵥ Ω))
  have hm : Measurable (fun v : E × E ↦ volume.real (Ω ∆ (v +ᵥ Ω))) := by
    have hs : MeasurableSet ((Prod.snd ⁻¹' Ω) ∆
        ((fun p : (E × E) × (E × E) ↦ -p.1 +ᵥ p.2) ⁻¹' Ω)) :=
      (measurable_snd hΩ).symmDiff ((measurable_fst.neg.add measurable_snd) hΩ)
    simp_rw [← preimage_vadd_neg, measureReal_def]
    exact (measurable_measure_prodMk_left (ν := volume) hs).ennreal_toReal
  have hb (R : ℝ) (u : E × E) : ‖F R u‖ ≤ κ u * (2 * volume.real Ω) := by
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have := measureReal_symmDiff_le (μ := volume) (t := ∅) ((R⁻¹ • u) +ᵥ Ω) hfin (by simp)
    simpa [Set.symmDiff_def, measureReal_def, measure_vadd, two_mul] using this
  have ht (u : E × E) : Tendsto (fun R ↦ F R u) atTop (𝓝 0) := by
    have hu : Tendsto (fun R : ℝ ↦ -(R⁻¹ • u)) atTop (𝓝 0) := by
      simpa only [zero_smul, neg_zero] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const u).neg
    have hl := (tendsto_measure_preimage_add_right_symmDiff_nhds_zero
      hΩ.nullMeasurableSet hfin).comp hu
    simpa only [F, ← preimage_vadd_neg, vadd_eq_add, add_comm _ (-(_ • u)),
      symmDiff_comm Ω, Function.comp_def, measureReal_def, ENNReal.toReal_zero, mul_zero]
      using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl).const_mul (κ u)
  have ht' := tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ ↦ 0)
    _ (.of_forall fun R ↦ hκ.aestronglyMeasurable.mul
      (hm.comp (measurable_const_smul R⁻¹)).aestronglyMeasurable)
    (.of_forall fun R ↦ .of_forall (hb R)) (hκ.mul_const _) (.of_forall ht)
  simp only [integral_zero, F, κ, ← two_mul_leakage_smul_div g hΩ hfin, mul_div_assoc] at ht'
  simpa using ht'.div_const 2

/-- The trace defect of concentration with a unit window is sublinear in the
volume scaling factor. Compare the compact-region trace formulas (21)–(22)
of Abreu–Gröchenig–Romero, *On accumulated spectrograms*, p. 9. -/
theorem tendsto_re_trace_concentration_sub_sq_div {g : H} (hg : ‖g‖ = 1)
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) :
    Tendsto (fun R : ℝ ↦
      let T := concentration g (hΩ.const_smul₀ R)
      (T - T ^ 2).trace.re / R ^ (2 * Module.finrank ℝ E)) atTop (𝓝 0) := by
  refine (tendsto_leakage_div g hΩ hfin).congr fun R ↦ ?_
  have hf : volume (R • Ω) ≠ ∞ := by
    rw [Measure.addHaar_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  dsimp only
  rw [leakage_def, re_trace_concentration_sub_sq hg _ hf]

/-- For a unit window, the number of eigenvalues in `[δ, 1 - δ]`, counted with
multiplicity, divided by the volume scaling factor tends to zero. The eigenbasis
and its index type may vary arbitrarily with the dilation. -/
theorem tendsto_ncard_concentration_mem_Icc_div {g : H} (hg : ‖g‖ = 1)
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞)
    {ι : ℝ → Type*} {b : ∀ R, HilbertBasis (ι R) ℂ H} {μ : ∀ R, ι R → ℝ}
    (he : ∀ᶠ R in atTop, ∀ i, concentration g (hΩ.const_smul₀ R) (b R i) =
      (μ R i : ℂ) • b R i) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun R : ℝ ↦ ({i | μ R i ∈ Icc δ (1 - δ)}.ncard : ℝ) /
      R ^ (2 * Module.finrank ℝ E)) atTop (𝓝 0) := by
  by_cases hd : 1 - δ < δ
  · simp [Icc_eq_empty_of_lt hd]
  have hδ' : δ < 1 := by linarith
  have hl := (tendsto_re_trace_concentration_sub_sq_div hg hΩ hfin).div_const (δ * (1 - δ))
  rw [zero_div] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    positivity
  · filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with R hR hpos
    have hf : volume (R • Ω) ≠ ∞ := by
      rw [Measure.addHaar_smul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    have hb := (finite_and_ncard_le_re_trace_concentration_sub_sq_div hg.le
      (hΩ.const_smul₀ R) hf hR hδ hδ').2
    rw [div_right_comm _ _ (δ * (1 - δ))]
    exact div_le_div_of_nonneg_right hb (by positivity)

end TauCeti.TimeFrequencyAnalysis
