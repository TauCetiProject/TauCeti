/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.HolomorphicGauge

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
