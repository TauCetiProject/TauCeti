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

private def sinhHomeomorph : ℝ ≃ₜ ℝ :=
  Real.sinhHomeomorph.trans (Homeomorph.neg ℝ)

private def sinhReading : OpenPartialHomeomorph ℝ ℝ :=
  sinhHomeomorph.toOpenPartialHomeomorph

private theorem coe_sinhReading : ⇑sinhReading = fun x ↦ -Real.sinh x := rfl

local notation "UpperObject" => TopCat.of ClosedUpperHalfPlane
local notation "RealObject" => TopCat.of ℝ

/-- Attach the real seam to the first sheet using the reversing map `x ↦ -sinh x`. -/
def leftNonlinearAttach : RealObject ⟶ UpperObject :=
  TopCat.ofHom ⟨ClosedUpperHalfPlane.ofReal ∘ sinhReading,
    ClosedUpperHalfPlane.continuous_ofReal.comp sinhHomeomorph.continuous⟩

/-- Attach the same real seam to the second sheet by its original real coordinate. -/
def rightNonlinearAttach : RealObject ⟶ UpperObject :=
  TopCat.ofHom ⟨ClosedUpperHalfPlane.ofReal, ClosedUpperHalfPlane.continuous_ofReal⟩

/-- The pushout of the two half-planes with the nonlinear seam identification. -/
abbrev NonlinearPushout := pushout leftNonlinearAttach rightNonlinearAttach

local notation "j₁" => pushout.inl leftNonlinearAttach rightNonlinearAttach
local notation "j₂" => pushout.inr leftNonlinearAttach rightNonlinearAttach

@[simp] private theorem leftNonlinearAttach_apply (x : ℝ) :
    leftNonlinearAttach x = ClosedUpperHalfPlane.ofReal (sinhReading x) := rfl

@[simp] private theorem rightNonlinearAttach_apply (x : ℝ) :
    rightNonlinearAttach x = ClosedUpperHalfPlane.ofReal x := rfl

private theorem injective_leftNonlinearAttach : Injective leftNonlinearAttach :=
  ClosedUpperHalfPlane.injective_ofReal.comp sinhHomeomorph.injective

private theorem injective_rightNonlinearAttach : Injective rightNonlinearAttach :=
  ClosedUpperHalfPlane.injective_ofReal

private theorem nonlinearPushout_cross_eq_iff (u v : ClosedUpperHalfPlane) :
    j₁ u = j₂ v ↔ ∃ x : ℝ, leftNonlinearAttach x = u ∧ rightNonlinearAttach x = v :=
  Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
    ((forget TopCat).map_isPushout
      (IsPushout.of_hasPushout leftNonlinearAttach rightNonlinearAttach)).isColimit
    injective_leftNonlinearAttach u v

private theorem nonlinearPushout_inl_mem_range_inr (u : ClosedUpperHalfPlane) :
    j₁ u ∈ range j₂ ↔ (u : ℂ).im = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨x, rfl, -⟩ := (nonlinearPushout_cross_eq_iff u v).1 hv.symm
    rw [show (ConcreteCategory.hom leftNonlinearAttach) x = _ from leftNonlinearAttach_apply x,
      coe_ofReal, Complex.ofReal_im]
  · intro hu
    obtain ⟨x, hx⟩ := sinhHomeomorph.surjective (u : ℂ).re
    refine ⟨rightNonlinearAttach x, ((nonlinearPushout_cross_eq_iff _ _).2 ⟨x, ?_, rfl⟩).symm⟩
    apply Subtype.ext
    rw [leftNonlinearAttach_apply, coe_ofReal]
    have hx' : sinhReading x = (u : ℂ).re := hx
    exact Complex.ext (by simpa only [Complex.ofReal_re] using hx') (by simp [hu])

private theorem nonlinearPushout_inr_mem_range_inl (u : ClosedUpperHalfPlane) :
    j₂ u ∈ range j₁ ↔ (u : ℂ).im = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨x, -, rfl⟩ := (nonlinearPushout_cross_eq_iff v u).1 hv
    rw [show (ConcreteCategory.hom rightNonlinearAttach) x = _ from rightNonlinearAttach_apply x,
      coe_ofReal, Complex.ofReal_im]
  · intro hu
    refine ⟨leftNonlinearAttach (u : ℂ).re, (nonlinearPushout_cross_eq_iff _ _).2 ⟨_, rfl, ?_⟩⟩
    apply Subtype.ext
    rw [rightNonlinearAttach_apply, coe_ofReal]
    exact Complex.ext (by simp) (by simp [hu])

/-- The pushout by `x ↦ -sinh x` admits a seam chart with the true holomorphic lower reading. -/
theorem exists_nonlinearPushout_seam_chart :
    ∃ (c : OpenPartialHomeomorph NonlinearPushout ℂ) (E : OpenPartialHomeomorph ℂ ℂ),
      E ∈ contDiffGroupoid ω 𝓘(ℂ) ∧ 0 ∈ c.target ∧ c.target ⊆ E.target ∧
      c.symm 0 = j₁ (ClosedUpperHalfPlane.ofReal 0) ∧
      (∀ z ∈ c.target, 0 ≤ z.im → c.symm z = j₁ (fold z)) ∧
      (∀ z ∈ c.target, z.im ≤ 0 → ∃ h : 0 ≤ (E.symm z).im, c.symm z = j₂ ⟨E.symm z, h⟩) ∧
      (∀ᶠ (x : ℝ) in 𝓝 0, E (x : ℂ) = Complex.ofReal (-Real.sinh x)) := by
  have p : IsPushout leftNonlinearAttach rightNonlinearAttach j₁ j₂ := IsPushout.of_hasPushout _ _
  have p' := (forget TopCat).map_isPushout p
  have h₁ := Types.pushoutCocone_inr_injective_of_isColimit p'.flip.isColimit
    injective_rightNonlinearAttach
  have h₂ := Types.pushoutCocone_inr_injective_of_isColimit p'.isColimit
    injective_leftNonlinearAttach
  have h₀ : sinhReading 0 = 0 := by simp [coe_sinhReading]
  have hd : deriv sinhReading 0 < 0 := by
    have hd' : deriv (fun x ↦ -Real.sinh x) 0 = -Real.cosh 0 :=
      ((Real.hasDerivAt_sinh 0).neg).deriv
    rw [coe_sinhReading, hd']
    simp
  have hAnalytic : AnalyticAt ℝ sinhReading 0 := by
    rw [coe_sinhReading]
    exact Real.analyticAt_sinh.neg
  let φ := OpenPartialHomeomorph.refl ClosedUpperHalfPlane
  have hreal (x : ℝ) : j₁ (φ.symm (ClosedUpperHalfPlane.ofReal (sinhReading x))) =
      j₂ (φ.symm (ClosedUpperHalfPlane.ofReal x)) := p.w_apply x
  obtain ⟨c, E, hE, hz, hsub, hval, hcl, hcr, hEread, -⟩ :=
    exists_analytic_seam_chart p h₁ h₂ φ φ sinhReading (a := 0) (mem_univ _) hAnalytic hd
      (mem_univ _) (mem_univ _) (.of_forall nonlinearPushout_inl_mem_range_inr)
      (.of_forall nonlinearPushout_inr_mem_range_inl) (.of_forall hreal)
  refine ⟨c, E, hE, by simpa only [h₀, Complex.ofReal_zero] using hz, hsub, ?_, hcl, hcr, ?_⟩
  · simpa [φ, h₀] using hval
  · simpa only [coe_sinhReading] using hEread

end TauCeti.BorderedHolomorphicGlue.Examples
