/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.Glue.SeamChart
public import TauCeti.Topology.Category.TopCat.Pushout
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! A nonlinear analytic gluing of the two closed upper half-planes. -/

public noncomputable section

open CategoryTheory Complex Filter Function Limits Set Topology TauCeti
open scoped ContDiff Manifold

namespace TauCeti.BorderedHolomorphicGlue.Examples

open ClosedUpperHalfPlane

private def sinhReading : OpenPartialHomeomorph ℝ ℝ :=
  (Real.sinhHomeomorph.trans (Homeomorph.neg ℝ)).toOpenPartialHomeomorph

private theorem sinh_read_apply (x : ℝ) : sinhReading x = -Real.sinh x := rfl

private theorem continuous_real_boundary : Continuous ClosedUpperHalfPlane.ofReal := by
  apply continuous_induced_rng.2
  simpa only [Function.comp_def, coe_ofReal] using continuous_ofReal

private theorem injective_real_boundary : Injective ClosedUpperHalfPlane.ofReal :=
  fun _ _ h ↦ Complex.ofReal_injective (by
    simpa only [coe_ofReal] using congrArg Subtype.val h)

local notation "UpperObject" => TopCat.of ClosedUpperHalfPlane
local notation "RealObject" => TopCat.of ℝ

/-- Attach the real seam to the first sheet using the reversing map `x ↦ -sinh x`. -/
def leftNonlinearAttach : RealObject ⟶ UpperObject :=
  TopCat.ofHom ⟨ClosedUpperHalfPlane.ofReal ∘ sinhReading,
    continuous_real_boundary.comp ((Real.sinhHomeomorph.trans (Homeomorph.neg ℝ)).continuous)⟩

/-- Attach the same real seam to the second sheet by its original real coordinate. -/
def rightNonlinearAttach : RealObject ⟶ UpperObject :=
  TopCat.ofHom ⟨ClosedUpperHalfPlane.ofReal, continuous_real_boundary⟩

/-- The pushout of the two half-planes with the nonlinear seam identification. -/
abbrev NonlinearPushout := pushout leftNonlinearAttach rightNonlinearAttach

local notation "j₁" => pushout.inl leftNonlinearAttach rightNonlinearAttach
local notation "j₂" => pushout.inr leftNonlinearAttach rightNonlinearAttach

/-- On the pushout of two upper half-planes by `x ↦ -sinh x`, one chart reads both sides. -/
theorem nonlinear_seam_pushout_chart :
    ∃ (c : OpenPartialHomeomorph NonlinearPushout ℂ) (E : OpenPartialHomeomorph ℂ ℂ),
      E ∈ contDiffGroupoid ω 𝓘(ℂ) ∧ 0 ∈ c.target ∧
      c.symm 0 = j₁ (ClosedUpperHalfPlane.ofReal 0) ∧
      (∀ z ∈ c.target, 0 ≤ z.im → c.symm z = j₁ (fold z)) ∧
      (∀ z ∈ c.target, z.im ≤ 0 → c.symm z = j₂ (fold (E.symm z))) ∧
      (∀ᶠ (x : ℝ) in 𝓝 0, E (x : ℂ) = Complex.ofReal (-Real.sinh x)) := by
  have p : IsPushout leftNonlinearAttach rightNonlinearAttach j₁ j₂ := IsPushout.of_hasPushout _ _
  have h₁ : Injective leftNonlinearAttach := injective_real_boundary.comp
    (Real.sinhHomeomorph.trans (Homeomorph.neg ℝ)).injective
  have h₂ : Injective rightNonlinearAttach := injective_real_boundary
  have p' := (forget TopCat).map_isPushout p
  have hj₁ : Injective j₁ := Types.pushoutCocone_inr_injective_of_isColimit p'.flip.isColimit h₂
  have hj₂ : Injective j₂ := Types.pushoutCocone_inr_injective_of_isColimit p'.isColimit h₁
  have hCross (u v : ClosedUpperHalfPlane) : j₁ u = j₂ v ↔
      ∃ x : ℝ, leftNonlinearAttach x = u ∧ rightNonlinearAttach x = v :=
    Types.pushoutCocone_inl_eq_inr_iff_of_isColimit p'.isColimit h₁ u v
  have hL (u : ClosedUpperHalfPlane) : j₁ u ∈ range j₂ ↔ (u : ℂ).im = 0 := by
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨x, rfl, -⟩ := (hCross u v).1 hv.symm
      change (↑(ClosedUpperHalfPlane.ofReal (sinhReading x)) : ℂ).im = 0
      simp
    · intro hu
      obtain ⟨x, hx⟩ := (Real.sinhHomeomorph.trans (Homeomorph.neg ℝ)).surjective (u : ℂ).re
      refine ⟨rightNonlinearAttach x, ((hCross _ _).2 ⟨x, ?_, rfl⟩).symm⟩
      apply Subtype.ext
      change (ClosedUpperHalfPlane.ofReal (sinhReading x) : ℂ) = (u : ℂ)
      rw [coe_ofReal]
      refine Complex.ext ?_ (by simp [hu])
      rw [Complex.ofReal_re, sinh_read_apply]
      exact hx
  have hR (u : ClosedUpperHalfPlane) : j₂ u ∈ range j₁ ↔ (u : ℂ).im = 0 := by
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨x, -, rfl⟩ := (hCross v u).1 hv
      change (↑(ClosedUpperHalfPlane.ofReal x) : ℂ).im = 0
      simp
    · intro hu
      refine ⟨leftNonlinearAttach (u : ℂ).re, (hCross _ _).2 ⟨_, rfl, ?_⟩⟩
      apply Subtype.ext
      change (ClosedUpperHalfPlane.ofReal (u : ℂ).re : ℂ) = (u : ℂ)
      rw [coe_ofReal]
      exact Complex.ext (by simp) (by simp [hu])
  have h₀ : sinhReading 0 = 0 := by simp [sinh_read_apply]
  have hd : deriv sinhReading 0 < 0 := by
    change deriv (-Real.sinh) 0 < 0
    rw [((Real.hasDerivAt_sinh 0).neg).deriv]
    simp
  have hAnalytic : AnalyticAt ℝ sinhReading 0 := Real.analyticAt_sinh.neg
  let φ := OpenPartialHomeomorph.refl ClosedUpperHalfPlane
  have hreal (x : ℝ) : j₁ (φ.symm (ClosedUpperHalfPlane.ofReal (sinhReading x))) =
      j₂ (φ.symm (ClosedUpperHalfPlane.ofReal x)) := p.w_apply x
  obtain ⟨c, E, hE, hzc, -, hval, hcl, hcr, hEread, -⟩ :=
    exists_analyticSeamChart p hj₁ hj₂ φ φ sinhReading (a := 0) (mem_univ _) hAnalytic hd
      (mem_univ _) (mem_univ _) (.of_forall hL) (.of_forall hR) (.of_forall hreal)
  exact ⟨c, E, hE, by simpa [h₀] using hzc, by simpa [φ, h₀] using hval, hcl, hcr, hEread⟩

end TauCeti.BorderedHolomorphicGlue.Examples
