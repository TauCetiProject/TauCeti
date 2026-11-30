/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Reflection
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Weak Leibniz rule for extension by zero across the real axis

For finite exponents with `1/p + 1/q ≤ 1`, the weak derivative of a bilinear product extends
by zero across the real axis if the first factor and its weak derivative already do so.
Even reflection supplies a Sobolev extension of the other factor on each disc centered on the
axis. The usual weak Leibniz rule on the full disc then gives the extensions of the two weak
derivative terms.
-/

public section

open Complex MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

/-- To extend a weak derivative by zero across the real axis, it suffices to verify the
extension on an open neighborhood of each real point of the original domain. -/
theorem HasWeakFDerivOn.indicator_im_pos_of_axis
    {Ω : Opens ℂ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {Df : ℂ → ℂ →L[ℝ] F} (hf : HasWeakFDerivOn volume Ω.upperHalf f Df)
    (haxis : ∀ x ∈ (Ω : Set ℂ), x.im = 0 → ∃ B : Opens ℂ, x ∈ B ∧
      HasWeakFDerivOn volume B ({z : ℂ | 0 < z.im}.indicator f)
        ({z : ℂ | 0 < z.im}.indicator Df)) :
    HasWeakFDerivOn volume Ω ({z : ℂ | 0 < z.im}.indicator f)
      ({z : ℂ | 0 < z.im}.indicator Df) := by
  have := hf.completeSpace
  refine hasWeakFDerivOn_iff_locally.2 fun x hx => ?_
  rcases lt_trichotomy x.im 0 with h | h | h
  · let L : Opens ℂ := ⟨{z | z.im < 0}, isOpen_lt continuous_im continuous_const⟩
    refine ⟨L, h, ?_⟩
    have hw : HasWeakFDerivOn volume L (fun _ => (0 : F)) (fun _ => 0) :=
      hasWeakFDerivOn_zero
    refine (hw.congr_ae ?_).congr_ae_deriv ?_
    all_goals
      filter_upwards [ae_restrict_mem L.isOpen.measurableSet] with z hz
      exact (indicator_of_notMem (show z ∉ {z : ℂ | 0 < z.im} from
        not_lt.2 (le_of_lt (show z.im < 0 from hz))) _).symm
  · exact haxis x hx h
  · refine ⟨Ω.upperHalf, Opens.mem_upperHalf.2 ⟨hx, h⟩, (hf.congr_ae ?_).congr_ae_deriv ?_⟩
    all_goals
      filter_upwards [ae_restrict_mem Ω.upperHalf.isOpen.measurableSet] with z hz
      exact (indicator_of_mem (Opens.mem_upperHalf.1 hz).2 _).symm


/-- A function locally in `Lᵖ` up to the real axis is locally in `Lᵖ` after extending by
zero off the open upper half-plane. -/
theorem MemLpLoc.indicator_im_pos {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    {f : ℂ → F} {U : Set ℂ} (hf : MemLpLoc p (U ∩ {z | 0 ≤ z.im}) f) :
    MemLpLoc p U ({z : ℂ | 0 < z.im}.indicator f) := by
  refine memLpLoc_iff.2 fun K hKΩ hK => ?_
  have hP : MeasurableSet {z : ℂ | 0 < z.im} :=
    measurableSet_lt measurable_const continuous_im.measurable
  rw [memLp_indicator_iff_restrict hP.nullMeasurableSet, Measure.restrict_restrict hP]
  have hsub : {z : ℂ | 0 < z.im} ∩ K ⊆ K ∩ {z | 0 ≤ z.im} :=
    fun z hz => ⟨hz.2, show 0 ≤ z.im from (show 0 < z.im from hz.1).le⟩
  exact (memLpLoc_iff.1 hf (K ∩ {z | 0 ≤ z.im}) (inter_subset_inter_left _ hKΩ)
    (hK.inter_right (isClosed_le continuous_const continuous_im))).mono_measure
      (Measure.restrict_mono hsub le_rfl)

section Bilinear

variable {Ω : Opens ℂ} {p q : ℝ≥0∞}
  {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private theorem bilin_indicator_im_pos_on_conj_stable (B : F →L[ℝ] G →L[ℝ] H)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    {f : ℂ → F} {Df : ℂ → ℂ →L[ℝ] F} {g : ℂ → G} {Dg : ℂ → ℂ →L[ℝ] G}
    (hf : HasWeakFDerivOn volume Ω ({z : ℂ | 0 < z.im}.indicator f)
      ({z : ℂ | 0 < z.im}.indicator Df))
    (hfp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) f)
    (hDfp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) Df)
    (hg : HasWeakFDerivOn volume Ω.upperHalf g Dg)
    (hgq : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) g)
    (hDgq : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) Dg)
    (hΩ : ∀ z ∈ Ω, z.im < 0 → star z ∈ Ω) :
    HasWeakFDerivOn volume Ω ({z : ℂ | 0 < z.im}.indicator fun z => B (f z) (g z))
      ({z : ℂ | 0 < z.im}.indicator fun z => B.precompL ℂ (Df z) (g z) +
        B.precompR ℂ (f z) (Dg z)) := by
  let d : Fin 1 → ℝ := fun _ => 1
  have hs := imDilation_higherReflectionNode_fin_one_mem hΩ
  have hg' := HasWeakFDerivOn.planarReflection hs
    (by rwa [Opens.interior_inter_setOf_im_nonneg_eq_upperHalf])
    (hgq.mono_exponent Fact.out) (hDgq.mono_exponent Fact.out) (d := d) (by simp [d])
  have hw := HasWeakFDerivOn.bilin_of_memLp B hp hp hq hq hpq hpq hpq hf hg'
    (fun K hK hKΩ => memLpLoc_iff.1 (hfp.indicator_im_pos) K hKΩ hK)
    (fun K hK hKΩ => memLpLoc_iff.1 (hDfp.indicator_im_pos) K hKΩ hK)
    (fun K hK hKΩ => memLpLoc_iff.1 (hgq.planarReflection hs d) K hKΩ hK)
    (fun K hK hKΩ => memLpLoc_iff.1 (hDgq.planarReflectionFDeriv hs d) K hKΩ hK)
  convert hw using 1
  · funext z
    by_cases hz : z ∈ {z : ℂ | 0 < z.im}
    · simp [hz, planarReflection_of_nonneg _ _ (show 0 ≤ z.im from le_of_lt hz)]
    · simp [hz]
  · funext z
    by_cases hz : z ∈ {z : ℂ | 0 < z.im}
    · have hz' : 0 ≤ z.im := le_of_lt hz
      simp [hz, planarReflection_of_nonneg _ _ hz', planarReflectionFDeriv_of_nonneg _ _ hz']
    · ext v
      simp [hz]

/-- The weak Leibniz rule commutes with extension by zero when the first factor and its
derivative already extend by zero. The second factor needs no boundary condition. -/
theorem HasWeakFDerivOn.bilin_indicator_im_pos (B : F →L[ℝ] G →L[ℝ] H)
    (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    {f : ℂ → F} {Df : ℂ → ℂ →L[ℝ] F} {g : ℂ → G} {Dg : ℂ → ℂ →L[ℝ] G}
    (hf₀ : HasWeakFDerivOn volume Ω ({z : ℂ | 0 < z.im}.indicator f)
      ({z : ℂ | 0 < z.im}.indicator Df))
    (hfp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) f)
    (hDfp : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) Df)
    (hg : HasWeakFDerivOn volume Ω.upperHalf g Dg)
    (hgq : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) g)
    (hDgq : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) Dg) :
    HasWeakFDerivOn volume Ω ({z : ℂ | 0 < z.im}.indicator fun z => B (f z) (g z))
      ({z : ℂ | 0 < z.im}.indicator fun z => B.precompL ℂ (Df z) (g z) +
        B.precompR ℂ (f z) (Dg z)) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.inv_le_one.1 (le_self_add.trans hpq)⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.inv_le_one.1 (le_add_self.trans hpq)⟩
  have hsub : Ω.upperHalf ≤ Ω := fun _ hz => (Opens.mem_upperHalf.1 hz).1
  have hf : HasWeakFDerivOn volume Ω.upperHalf f Df := by
    refine ((hf₀.mono hsub).congr_ae ?_).congr_ae_deriv ?_
    all_goals
      filter_upwards [ae_restrict_mem Ω.upperHalf.isOpen.measurableSet] with z hz
      exact indicator_of_mem (Opens.mem_upperHalf.1 hz).2 _
  have hU := Ω.coe_upperHalf_subset
  have hw := HasWeakFDerivOn.bilin_of_memLp B hp hp hq hq hpq hpq hpq hf hg
    (fun K hK hKΩ => memLpLoc_iff.1 hfp K (hKΩ.trans hU) hK)
    (fun K hK hKΩ => memLpLoc_iff.1 hDfp K (hKΩ.trans hU) hK)
    (fun K hK hKΩ => memLpLoc_iff.1 hgq K (hKΩ.trans hU) hK)
    (fun K hK hKΩ => memLpLoc_iff.1 hDgq K (hKΩ.trans hU) hK)
  refine hw.indicator_im_pos_of_axis fun x hx hx₀ => ?_
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  let V : Opens ℂ := ⟨ball x r, isOpen_ball⟩
  have hV : V ≤ Ω := hrΩ
  have hVU : (V : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :=
    inter_subset_inter_left _ hV
  have hV' : V.upperHalf ≤ Ω.upperHalf := fun _ hz =>
    by
      obtain ⟨hzV, hzH⟩ := Opens.mem_upperHalf.1 hz
      exact Opens.mem_upperHalf.2 ⟨hV hzV, hzH⟩
  refine ⟨V, mem_ball_self hr, bilin_indicator_im_pos_on_conj_stable B hp hq hpq
    (hf₀.mono hV) (hfp.mono_set hVU) (hDfp.mono_set hVU) (hg.mono hV')
    (hgq.mono_set hVU) (hDgq.mono_set hVU)
    (fun z hz _ => conj_mem_ball_of_im_eq_zero hx₀ hz)⟩

end Bilinear

end TauCeti
