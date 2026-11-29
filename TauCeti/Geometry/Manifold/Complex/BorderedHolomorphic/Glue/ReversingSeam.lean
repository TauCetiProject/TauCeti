/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Complexification.Chart
public import Mathlib.Geometry.Manifold.IsManifold.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Holomorphic extension of a reversing seam chart

An orientation-reversing analytic change of real boundary coordinates and its inverse extend to
a biholomorphic partial homeomorphism of the plane. A negative real derivative gives the strict
half-plane reversal on an entire neighbourhood by applying the mean value theorem on vertical
intervals. Holomorphic branches agreeing as real germs give a holomorphic overlap across the
seam.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold

namespace TauCeti.BorderedHolomorphicGlue

private theorem vertical_mem_ball {a r : ℝ} {z : ℂ} (hz : z ∈ ball (a : ℂ) r)
    {t : ℝ} (ht : t ∈ Icc (min 0 z.im) (max 0 z.im)) :
    (z.re : ℂ) + (t : ℂ) * I ∈ ball (a : ℂ) r := by
  have h₁ : |t| ≤ |z.im| := by
    rcases le_total 0 z.im with him | him
    · rw [min_eq_left him, max_eq_right him] at ht
      simpa only [abs_of_nonneg ht.1, abs_of_nonneg him] using ht.2
    · rw [min_eq_right him, max_eq_left him] at ht
      simpa only [abs_of_nonpos ht.2, abs_of_nonpos him, neg_le_neg_iff] using ht.1
  have h₂ : ‖(z.re : ℂ) + (t : ℂ) * I - a‖ ≤ ‖z - a‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
      add_zero, sub_im, add_im, mul_im, mul_one, zero_add]
    have ht₂ := (sq_le_sq).2 h₁
    nlinarith
  rw [mem_ball, dist_eq_norm] at hz ⊢
  exact h₂.trans_lt hz

private theorem hasDerivAt_im_vertical {F : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hF : DifferentiableAt ℂ F ((z.re : ℂ) + (t : ℂ) * I)) :
    HasDerivAt (fun s : ℝ ↦ (F ((z.re : ℂ) + (s : ℂ) * I)).im)
      (deriv F ((z.re : ℂ) + (t : ℂ) * I)).re t := by
  have hline : HasDerivAt (fun w : ℂ ↦ (z.re : ℂ) + w * I) I (t : ℂ) := by
    simpa using (((hasDerivAt_id (t : ℂ)).mul_const I).const_add (z.re : ℂ))
  have h := (hF.hasDerivAt.comp (t : ℂ) hline).comp_ofReal
  simpa only [Function.comp_def, Complex.imCLM_apply, mul_im, I_im, I_re, mul_one, mul_zero,
    add_zero] using (imCLM.hasFDerivAt.comp_hasDerivAt t h)

/-- A local holomorphic map with real seam values and negative real derivative reverses both
strict half-planes on a neighborhood of the seam point. -/
theorem eventually_reverses_im_of_analyticAt {F : ℂ → ℂ} {a : ℝ}
    (hF : AnalyticAt ℂ F (a : ℂ)) (hneg : (deriv F (a : ℂ)).re < 0)
    (hreal : ∀ᶠ (x : ℝ) in 𝓝 a, (F (x : ℂ)).im = 0) :
    ∀ᶠ z in 𝓝 (a : ℂ),
      (0 < (F z).im ↔ z.im < 0) ∧ ((F z).im = 0 ↔ z.im = 0) ∧
        ((F z).im < 0 ↔ 0 < z.im) := by
  have hsign : ∀ᶠ z in 𝓝 (a : ℂ),
      DifferentiableAt ℂ F z ∧ (deriv F z).re < 0 ∧ (F (z.re : ℂ)).im = 0 := by
    have hd := hF.eventually_analyticAt.mono fun _ hz => hz.differentiableAt
    have hre : ContinuousAt (fun z : ℂ ↦ (deriv F z).re) (a : ℂ) :=
      continuous_re.continuousAt.comp hF.deriv.continuousAt
    have hRe : Tendsto re (𝓝 (a : ℂ)) (𝓝 a) := by
      simpa only [ofReal_re] using (continuous_re.continuousAt (x := (a : ℂ))).tendsto
    have hzero := hRe.eventually hreal
    filter_upwards [hd, hre.eventually_lt continuousAt_const hneg, hzero] with _ hz hlt h0
    exact ⟨hz, hlt, h0⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hsign
  filter_upwards [ball_mem_nhds (a : ℂ) hr] with z hz
  let A := Icc (min 0 z.im) (max 0 z.im)
  let g : ℝ → ℝ := fun t ↦ (F ((z.re : ℂ) + (t : ℂ) * I)).im
  have hgd (t : ℝ) (ht : t ∈ A) :
      HasDerivAt g (deriv F ((z.re : ℂ) + (t : ℂ) * I)).re t :=
    hasDerivAt_im_vertical (hrsub (vertical_mem_ball hz ht)).1
  have hg : StrictAntiOn g A := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t ht ↦ (hgd t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      have ht' := interior_subset ht
      rw [(hgd t ht').deriv]
      exact (hrsub (vertical_mem_ball hz ht')).2.1
  have hzero : g 0 = 0 := by simpa only [g, ofReal_zero, zero_mul, add_zero] using
    (hrsub hz).2.2
  have hzim : g z.im = (F z).im := by simp only [g, re_add_im]
  have h₀ : 0 ∈ A := ⟨min_le_left .., le_max_left ..⟩
  have hz' : z.im ∈ A := ⟨min_le_right .., le_max_right ..⟩
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h' : 0 < (F z).im := by simpa only [hzero, hzim] using hg hz' h₀ h
    simp [h, h', h.ne, h'.ne', h.not_gt, h'.not_gt]
  · have h' : (F z).im = 0 := hzim.symm.trans (congrArg g h) |>.trans hzero
    simp [h, h']
  · have h' : (F z).im < 0 := by simpa only [hzero, hzim] using hg h₀ hz' h
    simp [h, h', h.ne', h'.ne, h.not_gt, h'.not_gt]

private theorem exists_scalar_chart_complexification (e : OpenPartialHomeomorph ℝ ℝ)
    {a : ℝ} (ha : a ∈ e.source) (he : AnalyticAt ℝ e a)
    (he' : AnalyticAt ℝ e.symm (e a)) :
    ∃ E : OpenPartialHomeomorph ℂ ℂ,
      (a : ℂ) ∈ E.source ∧
      AnalyticOnNhd ℂ E E.source ∧ AnalyticOnNhd ℂ E.symm E.target ∧
      (∀ᶠ (x : ℝ) in 𝓝 a, E (x : ℂ) = (e x : ℂ)) ∧
      (∀ᶠ (y : ℝ) in 𝓝 (e a), E.symm (y : ℂ) = (e.symm y : ℂ)) ∧
      (∀ z, E (star z) = star (E z)) ∧ (∀ z, E.symm (star z) = star (E.symm z)) := by
  let R := ContinuousLinearEquiv.funUnique Unit ℝ ℝ
  let C := ContinuousLinearEquiv.funUnique Unit ℂ ℂ
  let κ := R.toHomeomorph.toOpenPartialHomeomorph ≫ₕ e ≫ₕ
    R.symm.toHomeomorph.toOpenPartialHomeomorph
  let ar : Unit → ℝ := fun _ ↦ a
  have hκar : ar ∈ κ.source := by
    simpa [κ, R, ar, OpenPartialHomeomorph.trans_source] using ha
  have hκ : AnalyticAt ℝ κ ar :=
    (R.symm.toContinuousLinearMap.analyticAt _).comp
      (he.comp (R.toContinuousLinearMap.analyticAt _))
  have hκ' : AnalyticAt ℝ κ.symm (κ ar) := by
    change AnalyticAt ℝ (fun v ↦ R.symm (e.symm (R v))) (R.symm (e a))
    exact (R.symm.toContinuousLinearMap.analyticAt _).comp
      (he'.comp_of_eq (R.toContinuousLinearMap.analyticAt _) (R.apply_symm_apply _))
  obtain ⟨K, hak, hK, hK', hx, hy, hKstar, hKstar'⟩ := κ.exists_complexification hκar hκ hκ'
  let E := C.symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ K ≫ₕ
    C.toHomeomorph.toOpenPartialHomeomorph
  have hEa : (a : ℂ) ∈ E.source := by
    have haC : C.symm (a : ℂ) ∈ K.source := hak
    simpa [E, OpenPartialHomeomorph.trans_source] using haC
  have hEs : ∀ z, z ∈ E.source → C.symm z ∈ K.source := by
    intro z hz
    simpa [E, OpenPartialHomeomorph.trans_source] using hz
  have hEt : ∀ z, z ∈ E.target → C.symm z ∈ K.target := by
    intro z hz
    simpa [E, OpenPartialHomeomorph.trans_target] using hz
  have hE : AnalyticOnNhd ℂ E E.source := fun z hz ↦
    (C.toContinuousLinearMap.analyticAt _).comp
      ((hK _ (hEs z hz)).comp (C.symm.toContinuousLinearMap.analyticAt z))
  have hE' : AnalyticOnNhd ℂ E.symm E.target := fun z hz ↦
    (C.toContinuousLinearMap.analyticAt _).comp
      ((hK' _ (hEt z hz)).comp (C.symm.toContinuousLinearMap.analyticAt z))
  refine ⟨E, hEa, hE, hE', ?_, ?_, ?_, ?_⟩
  · have hR : Tendsto R.symm (𝓝 a) (𝓝 ar) := R.symm.continuous.continuousAt
    filter_upwards [hR.eventually hx] with x hx'
    exact congrFun hx' ()
  · have hR : Tendsto R.symm (𝓝 (e a)) (𝓝 (κ ar)) := R.symm.continuous.continuousAt
    filter_upwards [hR.eventually hy] with y hy'
    exact congrFun hy' ()
  · intro z
    exact congrFun (hKstar (C.symm z)) ()
  · intro z
    exact congrFun (hKstar' (C.symm z)) ()

/-- A real analytic orientation-reversing seam reading and its real analytic inverse extend to
one biholomorphic chart. The chart interchanges the strict half-planes and identifies the real
seam on its whole source. -/
theorem exists_biholomorphic_reversing_seam_chart (e : OpenPartialHomeomorph ℝ ℝ)
    {a : ℝ} (ha : a ∈ e.source) (he : AnalyticAt ℝ e a)
    (hneg : deriv e a < 0) :
    ∃ E : OpenPartialHomeomorph ℂ ℂ,
      (a : ℂ) ∈ E.source ∧ E (a : ℂ) = (e a : ℂ) ∧
      E ∈ contDiffGroupoid ω 𝓘(ℂ) ∧
      (∀ᶠ (x : ℝ) in 𝓝 a, E (x : ℂ) = (e x : ℂ)) ∧
      (∀ᶠ (y : ℝ) in 𝓝 (e a), E.symm (y : ℂ) = (e.symm y : ℂ)) ∧
      (∀ z, E (star z) = star (E z)) ∧ (∀ z, E.symm (star z) = star (E.symm z)) ∧
      (∀ z ∈ E.source,
        (0 < (E z).im ↔ z.im < 0) ∧ ((E z).im = 0 ↔ z.im = 0) ∧
          ((E z).im < 0 ↔ 0 < z.im)) := by
  let L : ℝ ≃L[ℝ] ℝ := .unitsEquivAut ℝ (.mk0 _ hneg.ne)
  have hd : HasStrictFDerivAt e L.toContinuousLinearMap a := he.hasStrictDerivAt
  have he' : AnalyticAt ℝ e.symm (e a) :=
    e.analyticAt_symm' ha he hd.hasFDerivAt.fderiv
  obtain ⟨E, hEa, hE, hE', hreal, hreal', hstar, hstar'⟩ :=
    exists_scalar_chart_complexification e ha he he'
  have hderiv : deriv E (a : ℂ) = Complex.ofReal (deriv (e : ℝ → ℝ) a) :=
    (((he.differentiableAt.hasDerivAt.ofReal_comp).congr_of_eventuallyEq hreal).unique
      (hE _ hEa).differentiableAt.hasDerivAt.comp_ofReal).symm
  have hsign := eventually_reverses_im_of_analyticAt (hE _ hEa)
    (by rwa [hderiv, ofReal_re]) (hreal.mono fun _ hx ↦ by rw [hx, ofReal_im])
  obtain ⟨U, hU, hoU, haU⟩ := _root_.eventually_nhds_iff.1 hsign
  let G := E.restrOpen U hoU
  refine ⟨G, ⟨hEa, haU⟩, hreal.self_of_nhds, ?_, hreal, hreal', hstar, hstar', ?_⟩
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
    have hsrc : G.source ⊆ E.source := fun _ hz ↦ hz.1
    have htgt : G.target ⊆ E.target := by
      intro z hz
      have hz' := E.map_source (G.map_target hz).1
      change G (G.symm z) ∈ E.target at hz'
      simpa only [G.right_inv hz] using hz'
    exact ⟨(hE.mono hsrc).contDiffOn G.open_source.uniqueDiffOn,
      (hE'.mono htgt).contDiffOn G.open_target.uniqueDiffOn⟩
  · exact fun z hz ↦ hU z hz.2

/-- The local transition using the upper-sheet formula on the positive side and the lower-sheet
formula on the negative side is holomorphic across the seam, provided their boundary readings
agree. This applies to transitions between any two sewn interior charts. -/
theorem analyticAt_sewn_overlap {F G : ℂ → ℂ} {a : ℝ}
    (hF : AnalyticAt ℂ F (a : ℂ)) (hG : AnalyticAt ℂ G (a : ℂ))
    (hFG : ∀ᶠ (x : ℝ) in 𝓝 a, F (x : ℂ) = G (x : ℂ)) :
    AnalyticAt ℂ (fun z ↦ if 0 ≤ z.im then F z else G z) (a : ℂ) := by
  have hEq : F =ᶠ[𝓝 (a : ℂ)] G := by
    let R := ContinuousLinearEquiv.funUnique Unit ℝ ℝ
    let C := ContinuousLinearEquiv.funUnique Unit ℂ ℂ
    let ar : Unit → ℝ := fun _ ↦ a
    have hR : Tendsto R (𝓝 ar) (𝓝 a) := R.continuous.continuousAt
    have hC : Tendsto C.symm (𝓝 (a : ℂ)) (𝓝 fun _ : Unit ↦ (a : ℂ)) :=
      C.symm.continuous.continuousAt
    let ac : Unit → ℂ := fun _ ↦ (a : ℂ)
    have hCa : C ac = (a : ℂ) := rfl
    have hFC : AnalyticAt ℂ (F ∘ C) ac := hF.comp_of_eq (C.toContinuousLinearMap.analyticAt ac) hCa
    have hGC : AnalyticAt ℂ (G ∘ C) ac := hG.comp_of_eq (C.toContinuousLinearMap.analyticAt ac) hCa
    have hAgree : (F ∘ C) =ᶠ[𝓝 ac] (G ∘ C) :=
      hFC.eventuallyEq_of_eventually_real (a := ar) hGC (hR.eventually hFG)
    filter_upwards [hC.eventually hAgree] with w hw
    simpa only [Function.comp_apply, C.apply_symm_apply] using hw
  apply hF.congr
  filter_upwards [hEq] with z hz
  simp [hz]

end TauCeti.BorderedHolomorphicGlue
