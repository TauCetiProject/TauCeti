/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.HolomorphicGauge
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Kernel sections in an integrating frame

A complex-linear integrating factor makes the kernel equation holomorphic.
For a real-linear equation this still applies to a section if it and its
multiple by the imaginary unit both solve the equation.
-/

public section

open Complex ContinuousLinearMap Filter Metric Set TopologicalSpace
open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The conjugate Wirtinger derivative obeys the Leibniz rule for evaluation of
a varying complex-linear map on a varying vector. -/
theorem conjWirtingerDeriv_clm_apply {T : ℂ → E →L[ℂ] F} {u : ℂ → E} {z w : ℂ}
    (hT : DifferentiableAt ℝ T z) (hu : DifferentiableAt ℝ u z) :
    conjWirtingerDeriv (fun y ↦ T y (u y)) z w =
      T z (conjWirtingerDeriv u z w) + conjWirtingerDeriv T z w (u z) := by
  let R := (restrictScalarsL ℂ E F ℝ ℂ).restrictScalars ℝ
  have hR (L : E →L[ℂ] F) (v : E) : R L v = L v := rfl
  have hRT : DifferentiableAt ℝ (R ∘ T) z := R.differentiableAt.comp z hT
  have hEq : (fun y ↦ T y (u y)) = fun y ↦ (R ∘ T) y (u y) := rfl
  rw [hEq, conjWirtingerDeriv_apply, fderiv_clm_apply hRT hu,
    fderiv_comp z R.differentiableAt hT, R.fderiv]
  simp only [conjWirtingerDeriv_apply, add_apply, comp_apply, flip_apply, Function.comp_apply,
    hR, smul_apply, map_add, map_smul, smul_add]
  abel

/-- If a section and its imaginary multiple solve a real-linear Cauchy–Riemann equation,
the real-linear coefficient acts on that section through its complex-linear part. -/
theorem conjWirtingerDeriv_add_complexLinearPart_eq_zero {C : ℂ → E →L[ℝ] E}
    {u : ℂ → E} {z : ℂ}
    (h : conjWirtingerDeriv u z 1 + C z (u z) = 0)
    (hI : conjWirtingerDeriv (Complex.I • u) z 1 + C z (Complex.I • u z) = 0) :
    conjWirtingerDeriv u z 1 + (C z).complexLinearPart (u z) = 0 := by
  rw [conjWirtingerDeriv_const_smul, smul_apply] at hI
  have h₂ := congrArg (fun x : E ↦ Complex.I • x) hI
  simp only [smul_add, smul_smul, I_mul_I, neg_one_smul, smul_zero] at h₂
  have hC : (C z).complexLinearPart (u z) = -conjWirtingerDeriv u z 1 := by
    have hh : I • C z (I • u z) = conjWirtingerDeriv u z 1 :=
      (eq_of_neg_add_eq_zero h₂).symm
    rw [ContinuousLinearMap.complexLinearPart_apply,
      eq_neg_of_add_eq_zero_right h, hh, sub_eq_add_neg, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  rw [hC, add_neg_cancel]

variable [FiniteDimensional ℂ E]

/-- The kernel of a smooth complex-linear Cauchy–Riemann equation has holomorphic coordinates
in an invertible smooth local integrating frame. -/
theorem exists_holomorphicCoordinates_of_conjWirtingerDeriv_add_eq_zero
    {Ω : Opens ℂ} {B : ℂ → E →L[ℂ] E} {u : ℂ → E} {a : ℂ}
    (hB : ContDiffOn ℝ ∞ B Ω) (hu : DifferentiableOn ℝ u Ω)
    (heq : ∀ z ∈ Ω, conjWirtingerDeriv u z 1 + B z (u z) = 0) (ha : a ∈ Ω) :
    ∃ r, 0 < r ∧ ball a r ⊆ Ω ∧ ∃ ψ : ℂ → E →L[ℂ] E,
      ContDiffOn ℝ ∞ ψ (ball a r) ∧ (∀ z ∈ ball a r, IsUnit (ψ z)) ∧
      DifferentiableOn ℂ (fun z ↦ ψ z (u z)) (ball a r) := by
  obtain ⟨r, hr, hsub, ψ, hψ, hunits, hψ_eq⟩ := exists_contDiffOn_holomorphicGauge hB ha
  refine ⟨r, hr, hsub, ψ, hψ, hunits, fun z hz ↦ ?_⟩
  have hψd := (hψ.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)
  have hud := (hu z (hsub hz)).differentiableAt (Ω.isOpen.mem_nhds (hsub hz))
  apply DifferentiableAt.differentiableWithinAt
  apply (differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero _).2
  · rw [conjWirtingerDeriv_clm_apply hψd hud, hψ_eq z hz, mul_def, comp_apply, ← map_add,
      heq z (hsub hz), map_zero]
  · let R := (restrictScalarsL ℂ E E ℝ ℂ).restrictScalars ℝ
    exact (R.differentiableAt.comp z hψd).clm_apply hud

end TauCeti
