/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Similarity
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp

/-!
# Local holomorphic gauges for a complex-linear Cauchy–Riemann equation

An invertible integrating factor on a disc removes the zeroth-order coefficient of a
complex-linear Cauchy–Riemann equation by a change of frame. The Cauchy integral equation
supplies the factor in local Sobolev regularity, and smooth coefficients make it smooth
by interior elliptic regularity. The fibre may have any finite complex dimension.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

local notation "A" => E →L[ℂ] E

/-- A locally `Lᵖ` complex-linear coefficient has an invertible right integrating factor
with local `W^{1,p}` regularity on a disc about any point. -/
theorem exists_memWkpLoc_holomorphicGauge {Ω : Opens ℂ} {B : ℂ → A} {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) (hB : MemLpLoc p Ω B) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ r, 0 < r ∧ ball z₀ r ⊆ Ω ∧ ∃ ψ : ℂ → A,
      ContinuousOn ψ (ball z₀ r) ∧ MemWkpLoc p (ball z₀ r) 1 ψ ∧
      (∀ z ∈ ball z₀ r, IsUnit (ψ z)) ∧
      HasWeakConjWirtingerDerivOn volume (⟨ball z₀ r, isOpen_ball⟩ : Opens ℂ) ψ
        (fun z ↦ ψ z * B z) := by
  have := FiniteDimensional.completeSpace ℂ E
  have h_two : 1 < p := (by norm_num : (1 : ℝ≥0∞) < 2).trans hp
  obtain ⟨r, hr, hsub, g, hg, hgs, hTg, heq, hsmall⟩ :=
    exists_closedBall_cauchyTransform_eq_of_memLpLoc hp hp_top (hB.clm_comp (lsmul ℝ ℂ (2 : ℂ))) hz₀
  let U : Opens ℂ := ⟨ball z₀ r, isOpen_ball⟩
  let ψ : ℂ → A := (fun _ ↦ 1) + cauchyTransform g
  have hW : MemWkpLoc p (ball z₀ r) 1 ψ := (memWkpLoc_const 1).add
    (memWkpLoc_one_cauchyTransform_of_memLp_of_finiteDimensional h_two hp_top hg hgs _)
  have hconj := hasWeakConjWirtingerDerivOn_cauchyTransform_of_memLp h_two.le
    (r := ⟨r, hr.le⟩) (hg.mono_measure Measure.restrict_le_self) hgs U
  have hconst : HasWeakConjWirtingerDerivOn volume U (fun _ : ℂ ↦ (1 : A)) 0 :=
    (differentiableOn_const (c := (1 : A))).hasWeakConjWirtingerDerivOn_zero
  refine ⟨r, hr, ball_subset_closedBall.trans hsub, ψ,
    (continuous_const.add hTg).continuousOn, hW, ?_, ?_⟩
  · intro z hz
    by_contra h
    refine nonunits.subset_compl_ball h ?_
    rw [mem_ball_iff_norm]
    simpa only [ψ, Pi.add_apply, add_sub_cancel_left] using hsmall z (ball_subset_closedBall hz)
  · have h₁ : HasWeakConjWirtingerDerivOn volume U ψ g := by
      simpa only [zero_add] using hconst.add hconj
    apply h₁.congr_ae_deriv
    apply (ae_restrict_iff' isOpen_ball.measurableSet).2
    exact ae_of_all _ fun z hz ↦ by
      rw [heq z (ball_subset_closedBall hz), lsmul_apply, ← mul_def, mul_smul_comm,
        smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
      simp only [ψ, Pi.add_apply]

private theorem contDiffOn_of_weak_holomorphicGauge {U : Opens ℂ} {B ψ : ℂ → A}
    {p : ℝ≥0∞} (hp : 2 < p)
    (hB : ContDiffOn ℝ ∞ B U) (hψ : ContinuousOn ψ U) (hW : MemWkpLoc p U 1 ψ)
    (hweak : HasWeakConjWirtingerDerivOn volume U ψ (fun z ↦ ψ z * B z)) :
    ContDiffOn ℝ ∞ ψ U := by
  let J : A →L[ℝ] A := lsmul ℝ ℂ I
  let η (z : ℂ) (x : A) := (2 : ℂ) • (x * B z)
  have hη : ContDiffOn ℝ ∞ (fun x : ℂ × A ↦ η x.1 x.2) ((U : Set ℂ) ×ˢ (univ : Set A)) :=
    (contDiffOn_const (c := (2 : ℂ))).smul (contDiff_snd.contDiffOn.mul
      (hB.comp contDiff_fst.contDiffOn (fun x (hx : x ∈ (U : Set ℂ) ×ˢ univ) ↦ hx.1)))
  obtain ⟨D, hD, hDmem⟩ := hW.exists_weakFDeriv_of_isOpen
  have heq := hD.hasWeakConjWirtingerDerivOn.ae_eq hweak
  have hCR : IsWeakCauchyRiemannOn p (U : Set ℂ) (fun _ _ ↦ J) η ψ := by
    refine isWeakCauchyRiemannOn_iff_of_isOpen.2 ⟨hψ, hψ.memLpLoc, D, hD, ?_, ?_⟩
    · simpa only [memWkpLoc_zero_iff] using hDmem
    · filter_upwards [heq] with z hz
      have ht := congrArg (fun x : A ↦ (2 : ℂ) • x) hz
      simpa only [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, J,
        lsmul_apply, η] using ht
  have hJ : J * J = -1 := by
    ext x
    simp [J, smul_smul, Complex.I_mul_I]
  have : FiniteDimensional ℝ A := FiniteDimensional.trans ℝ ℂ A
  exact contDiffOn_of_isWeakCauchyRiemannOn hp (U.isOpen.prod isOpen_univ)
    contDiffOn_const hη (fun z hz ↦ ⟨hz, mem_univ _⟩) (ae_of_all _ fun _ ↦ hJ) hCR

/-- A smooth complex-linear coefficient admits a smooth invertible right integrating factor
on a disc around every point. This gives a smooth change of frame for the local
complex-linear Cauchy–Riemann operator. -/
theorem exists_contDiffOn_holomorphicGauge {Ω : Opens ℂ} {B : ℂ → A}
    (hB : ContDiffOn ℝ ∞ B Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ r, 0 < r ∧ ball z₀ r ⊆ Ω ∧ ∃ ψ : ℂ → A,
      ContDiffOn ℝ ∞ ψ (ball z₀ r) ∧ (∀ z ∈ ball z₀ r, IsUnit (ψ z)) ∧
      ∀ z ∈ ball z₀ r, conjWirtingerDeriv ψ z 1 = ψ z * B z := by
  have := FiniteDimensional.completeSpace ℂ E
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨r, hr, hsub, ψ, hcont, hW, hunit, heq⟩ :=
    exists_memWkpLoc_holomorphicGauge hp (by simp) hB.continuousOn.memLpLoc hz₀
  let U : Opens ℂ := ⟨ball z₀ r, isOpen_ball⟩
  have hBC : ContDiffOn ℝ ∞ B U := hB.mono hsub
  have hC : ContDiffOn ℝ ∞ ψ U := contDiffOn_of_weak_holomorphicGauge hp hBC hcont hW heq
  have hC₁ : ContDiffOn ℝ 1 ψ U := hC.of_le (by simp)
  have h₁ := hC₁.continuousOn_fderiv_of_isOpen U.isOpen le_rfl
  have hd : ContinuousOn (fun z ↦ conjWirtingerDeriv ψ z 1) U := by
    simp only [conjWirtingerDeriv_apply_eq_complexAntilinearPartL]
    exact (ContinuousLinearMap.apply ℝ A (1 : ℂ)).continuous.comp_continuousOn
      (complexAntilinearPartL.continuous.comp_continuousOn h₁)
  exact ⟨r, hr, hsub, ψ, hC, hunit, fun z hz ↦
    Measure.eqOn_open_of_ae_eq ((hasWeakConjWirtingerDerivOn_of_contDiffOn hC₁).ae_eq heq)
      U.isOpen hd (hcont.mul hBC.continuousOn) hz⟩

/-- A smooth complex-linear Cauchy–Riemann equation admits an invertible smooth matrix
of solutions near every point. Applying this matrix to a constant complex basis gives a
local frame of solutions of `bar∂ ξ + B ξ = 0`. -/
theorem exists_contDiffOn_holomorphicFrame {Ω : Opens ℂ} {B : ℂ → A}
    (hB : ContDiffOn ℝ ∞ B Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ r, 0 < r ∧ ball z₀ r ⊆ Ω ∧ ∃ Φ : ℂ → A,
      ContDiffOn ℝ ∞ Φ (ball z₀ r) ∧ (∀ z ∈ ball z₀ r, IsUnit (Φ z)) ∧
      ∀ z ∈ ball z₀ r, conjWirtingerDeriv Φ z 1 + B z * Φ z = 0 := by
  have := FiniteDimensional.completeSpace ℂ E
  obtain ⟨r, hr, hsub, ψ, hψ, hψu, heq⟩ := exists_contDiffOn_holomorphicGauge hB hz₀
  refine ⟨r, hr, hsub, Ring.inverse ∘ ψ, ?_, ?_, ?_⟩
  · intro z hz
    have hinv : ContDiffAt ℝ ∞ Ring.inverse (ψ z) :=
      (hψu z hz).unit_spec ▸ contDiffAt_ringInverse ℝ (hψu z hz).unit
    exact (hinv.comp z (hψ.contDiffAt (isOpen_ball.mem_nhds hz))).contDiffWithinAt
  · intro z hz
    have hu := hψu z hz
    rw [Function.comp_apply, ← hu.unit_spec, Ring.inverse_unit]
    exact Units.isUnit _
  · intro z hz
    have hu := hψu z hz
    have hinv := hasFDerivAt_ringInverse (𝕜 := ℂ) hu.unit
    have hdiff := (hψ.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)
    have hval : (↑(hu.unit⁻¹) : A) = Ring.inverse (ψ z) :=
      (Ring.inverse_unit hu.unit).symm.trans (congrArg Ring.inverse hu.unit_spec)
    rw [hu.unit_spec, hval] at hinv
    rw [conjWirtingerDeriv_comp hinv.differentiableAt hdiff,
      ContinuousLinearMap.comp_apply, hinv.fderiv, neg_apply, mulLeftRight_apply, heq z hz,
      ← mul_assoc (Ring.inverse (ψ z)) (ψ z) (B z), Ring.inverse_mul_cancel _ hu, one_mul,
      Function.comp_apply, neg_add_cancel]

end TauCeti
