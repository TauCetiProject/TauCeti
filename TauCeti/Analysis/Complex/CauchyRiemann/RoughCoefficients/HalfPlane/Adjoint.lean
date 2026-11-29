/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Adjoint
public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HalfPlane.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables

/-!
# The tangentially reflected adjoint equation on the upper half-plane

The reflection `z ↦ -conj z` changes the sign of the tangential derivative. It preserves
the upper half-plane and carries the test functions with boundary values in a fixed real
subspace to tests with boundary values in that same subspace. The weak annihilation equation for
a real Cauchy–Riemann operator therefore becomes the homogeneous weak Cauchy–Riemann equation
with reflected adjoint coefficients.
-/

public section

open MeasureTheory TopologicalSpace Complex Set
open scoped InnerProductSpace ComplexConjugate Distributions ENNReal

namespace TauCeti

private abbrev upperHalfPlane : Set ℂ := {z | 0 < z.im}

private theorem upperHalfPlane_pairing_comp_negConj (g : ℂ → ℝ) :
    (IntegrableOn (fun z ↦ g (-conj z)) upperHalfPlane ∧
      (∫ z in upperHalfPlane, g (-conj z)) = 0) ↔
    (IntegrableOn g upperHalfPlane ∧ (∫ z in upperHalfPlane, g z) = 0) := by
  let ρ := Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ (E := ℂ))
  have hρ (z : ℂ) : ρ z = -conj z := by simp [ρ]
  have hhalf : ρ ⁻¹' upperHalfPlane = upperHalfPlane := by
    ext z
    simp [upperHalfPlane, hρ]
  have he := ρ.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hi := ρ.measurePreserving.integrableOn_comp_preimage he (f := g) (s := upperHalfPlane)
  have hI := ρ.measurePreserving.setIntegral_preimage_emb he g upperHalfPlane
  simpa only [hhalf, Function.comp_def, hρ] using and_congr hi
    (Iff.of_eq (congrArg (· = 0) hI))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω Ω' : Opens ℂ} {q : ℝ≥0∞}
  {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V}

private theorem upperHalfPlane_pairing_crReflectedAdjoint_iff (φ : ℂ → V) (η : ℂ → V) :
    let g : ℂ → ℝ := fun z ↦
      ⟪crFormalAdjoint (crReflectedAdjointCoeff J) (crReflectedAdjointDeriv DJ)
        (crReflectedAdjointZeroth DJ S) (fun w ↦ φ (-conj w)) z, η (-conj z)⟫_ℝ
    let g' : ℂ → ℝ := fun z ↦ ⟪fderiv ℝ φ z 1 + J z (fderiv ℝ φ z I) + S z (φ z), η z⟫_ℝ
    (IntegrableOn g upperHalfPlane ∧ (∫ z in upperHalfPlane, g z) = 0) ↔
      (IntegrableOn g' upperHalfPlane ∧ (∫ z in upperHalfPlane, g' z) = 0) := by
  dsimp only
  simp only [crFormalAdjoint_crReflectedAdjoint]
  exact upperHalfPlane_pairing_comp_negConj fun z ↦
    ⟪fderiv ℝ φ z 1 + J z (fderiv ℝ φ z I) + S z (φ z), η z⟫_ℝ

/-- A field annihilates the upper half-plane pairings with Cauchy–Riemann derivatives of tests
taking boundary values in `Λ` exactly when its tangential reflection solves the homogeneous
weak equation for the reflected adjoint coefficients. The local `L^q` assumption holds up to
the real axis, and each test pairing must be integrable. -/
theorem forall_setIntegral_inner_eq_zero_iff_isWeakCRSolutionHalf_crReflectedAdjoint
    (Λ : Submodule ℝ V) (hΩ : ∀ z, z ∈ Ω' ↔ -conj z ∈ Ω) {η : ℂ → V}
    (hη : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) η) :
    (∀ φ : 𝓓(Ω, V), (∀ s : ℝ, φ s ∈ Λ) →
      let g : ℂ → ℝ := fun z ↦ ⟪fderiv ℝ (φ : ℂ → V) z 1 +
        J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z), η z⟫_ℝ
      IntegrableOn g {z | 0 < z.im} ∧ (∫ z in {z | 0 < z.im}, g z) = 0) ↔
      IsWeakCRSolutionHalf q Ω' Λ (crReflectedAdjointCoeff J) (crReflectedAdjointDeriv DJ)
        (crReflectedAdjointZeroth DJ S) (fun z ↦ η (-conj z)) 0 := by
  let ρ := Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)
  have hρ (z : ℂ) : ρ z = -conj z := by simp [ρ]
  have hρ' (z : ℂ) : ρ.symm z = -conj z := by
    rw [ContinuousLinearEquiv.symm_apply_eq, hρ, map_neg, conj_conj, neg_neg]
  have hmaps : MapsTo ρ Ω' Ω := fun z hz ↦ by
    change ρ z ∈ Ω
    rw [hρ]
    exact (hΩ z).1 hz
  have hmaps' : MapsTo ρ.symm Ω Ω' := fun z hz ↦ by
    change ρ.symm z ∈ Ω'
    rw [hρ', hΩ, map_neg, conj_conj, neg_neg]
    exact hz
  have hclosed : MapsTo (fun z : ℂ ↦ ρ z + 0) ((Ω' : Set ℂ) ∩ {z | 0 ≤ z.im})
      ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
    rintro z ⟨hz, him⟩
    simpa [hρ, ← hΩ] using And.intro hz him
  have hηρ : MemLpLoc q ((Ω' : Set ℂ) ∩ {z | 0 ≤ z.im}) (fun z ↦ η (-conj z)) := by
    simpa [hρ, Function.comp_def] using hη.comp_continuousLinearEquiv_add ρ 0 hclosed
  have hz : LocallyIntegrableOn (0 : ℂ → V) ((Ω' : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
    simpa only [Pi.zero_def] using locallyIntegrableOn_zero
  simp only [isWeakCRSolutionHalf_iff, hηρ, hz, true_and, Pi.zero_apply,
    inner_zero_right, integral_zero]
  constructor
  · intro h ψ hψ
    let φ := ρ.transportTestFunction ℝ hmaps ψ
    have hφ : ∀ s : ℝ, φ s ∈ Λ := by simpa [φ, hρ'] using fun s : ℝ ↦ hψ (-s)
    have hval : (ψ : ℂ → V) = fun z ↦ φ (-conj z) := by
      funext z
      simp [φ, hρ']
    rw [hval]
    exact (upperHalfPlane_pairing_crReflectedAdjoint_iff φ η).2 (h φ hφ)
  · intro h φ hφ
    let ψ := ρ.symm.transportTestFunction ℝ hmaps' φ
    have hψ : ∀ s : ℝ, ψ s ∈ Λ := by simpa [ψ, hρ] using fun s : ℝ ↦ hφ (-s)
    have hval : (ψ : ℂ → V) = fun z ↦ φ (-conj z) := by
      funext z
      simp [ψ, hρ]
    have hh := h ψ hψ
    rw [hval] at hh
    exact (upperHalfPlane_pairing_crReflectedAdjoint_iff φ η).1 hh

end TauCeti
