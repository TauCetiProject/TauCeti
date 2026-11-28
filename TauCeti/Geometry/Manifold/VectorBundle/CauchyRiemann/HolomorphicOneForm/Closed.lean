/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Closed
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.HolomorphicOneForm
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff

/-!
# Closed complex-antilinear one-forms on Riemann surfaces

A `C¹` complex-valued `(0,1)`-form is antiholomorphic exactly when it is closed. Coefficient
conjugation turns it into a complex-linear one-form, preserves regularity and commutes with the
exterior derivative. Thus the characterization reduces to the Cauchy–Riemann equation for a
complex-linear one-form.
-/

public noncomputable section

open Bundle
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.RiemannSurface

open SmoothAlmostComplexStructure

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X]

omit [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] in
private theorem ofSubsingleton_conjZeroOne (ω : OneForm X) :
    (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, ℂ) x) ℂ (0 : Fin 1)
      (ω.conjZeroOne x)) = ω.toRoughForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  ext x v
  rw [RoughForm.mapCoeff_apply, OneForm.toRoughForm_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, OneForm.conjZeroOne_apply]
  rfl

/-- An antiholomorphic `(0,1)`-form is a smooth section of the bundle of real linear maps. -/
theorem contMDiff_of_mem_antiholomorphicZeroOneForms
    {η : Π x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ}
    (hη : η ∈ antiholomorphicZeroOneForms X) {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) n
      (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ) x (η x)) := by
  obtain ⟨ω, hω, rfl⟩ := mem_antiholomorphicZeroOneForms.1 hη
  apply isSmoothForm_ofSubsingleton_iff.1
  rw [ofSubsingleton_conjZeroOne]
  exact (ω.isSmoothForm_toRoughForm (mem_holomorphicOneForms.1 hω)).mapCoeff _

/-- A complex-valued `(0,1)`-form is antiholomorphic exactly when its real form is `C¹` and
closed. -/
theorem mem_antiholomorphicZeroOneForms_iff_closed
    {η : Π x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ}
    (hη : ∀ x, (ofComplexManifold ℂ X).IsZeroOneForm (V := Trivial X ℂ) (η x)) :
    let α : RoughForm 𝓘(ℝ, ℂ) X ℂ 1 := fun x ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, ℂ) x) ℂ (0 : Fin 1) (η x)
    η ∈ antiholomorphicZeroOneForms X ↔
      IsSmoothForm 𝓘(ℝ, ℂ) 1 α ∧ mextDeriv α = 0 := by
  classical
  obtain ⟨ω, hω⟩ : ∃ ω : OneForm X, ω.conjZeroOne = η := by
    choose ω hω using fun x ↦ (isZeroOneForm_iff_existsUnique_conjCovector.1 (hη x)).exists
    refine ⟨ω, funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
    rw [OneForm.conjZeroOne_apply]
    exact (conjCovector_apply (E := ℂ) (ω x) (v : ℂ)).symm.trans
      (DFunLike.congr_fun (hω x) (v : ℂ))
  subst η
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE
  let α : RoughForm 𝓘(ℝ, ℂ) X ℂ 1 := fun x ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, ℂ) x) ℂ (0 : Fin 1)
      (ω.conjZeroOne x)
  change ω.conjZeroOne ∈ antiholomorphicZeroOneForms X ↔
    IsSmoothForm 𝓘(ℝ, ℂ) 1 α ∧ mextDeriv α = 0
  have hα : α = ω.toRoughForm.mapCoeff L := ofSubsingleton_conjZeroOne ω
  constructor
  · intro hmem
    obtain ⟨θ, hθ, heq⟩ := mem_antiholomorphicZeroOneForms.1 hmem
    have hmem : ω ∈ holomorphicOneForms X := OneForm.conjZeroOne_injective heq ▸ hθ
    have hh := mem_holomorphicOneForms.1 hmem
    have hs : IsSmoothForm 𝓘(ℝ, ℂ) 1 ω.toRoughForm := ω.isSmoothForm_toRoughForm hh
    rw [hα, mextDeriv_mapCoeff L hs, ω.mextDeriv_toRoughForm hh, RoughForm.mapCoeff_zero]
    exact ⟨hs.mapCoeff L, rfl⟩
  · rintro ⟨hs, hc⟩
    have hωα : ω.toRoughForm = α.mapCoeff L := by
      ext x v
      rw [hα]
      simp [L]
    have hωs : IsSmoothForm 𝓘(ℝ, ℂ) 1 ω.toRoughForm := by
      rw [hωα]
      exact hs.mapCoeff L
    have hωc : mextDeriv ω.toRoughForm = 0 := by
      rw [hωα, mextDeriv_mapCoeff L hs, hc, RoughForm.mapCoeff_zero]
    exact conjZeroOne_mem_antiholomorphicZeroOneForms
      (mem_holomorphicOneForms.2 (ω.holomorphicAt_of_mextDeriv_toRoughForm_eq_zero hωs hωc))

end TauCeti.RiemannSurface
