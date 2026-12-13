/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Adjoint
public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HalfPlane.Basic
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The tangentially reflected adjoint equation on the upper half-plane

The reflection `z ↦ -conj z` changes the sign of the tangential derivative. It preserves
upper half-plane measure and carries tests with boundary values in a fixed real subspace
to tests with the same boundary condition. The weak adjoint equation becomes a weak
Cauchy–Riemann equation with reflected coefficients and reflected forcing. The homogeneous
case identifies the annihilator of the range on boundary-constrained tests.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 and the proof of Theorem C.2.3, boundary case.
-/

public section

open MeasureTheory TopologicalSpace Complex Set
open scoped InnerProductSpace ComplexConjugate Distributions ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω Ω' : Opens ℂ} {q : ℝ≥0∞}
  {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V}

local notation "ρ" => Complex.negConjLIE.toContinuousLinearEquiv

private theorem upperHalfPlane_pairing_crReflectedAdjoint_iff (φ η ζ : ℂ → V) :
    let g : ℂ → ℝ := fun z ↦
      ⟪crFormalAdjoint (crReflectedAdjointCoeff J) (crReflectedAdjointDeriv DJ)
        (crReflectedAdjointZeroth DJ S) (fun w ↦ φ (-conj w)) z, η (-conj z)⟫_ℝ
    let g' : ℂ → ℝ := fun z ↦ ⟪fderiv ℝ φ z 1 + J z (fderiv ℝ φ z I) + S z (φ z), η z⟫_ℝ
    (IntegrableOn g {z | 0 < z.im} ∧
        ∫ z in {z | 0 < z.im}, g z = ∫ z in {z | 0 < z.im}, ⟪φ (-conj z), ζ (-conj z)⟫_ℝ) ↔
      (IntegrableOn g' {z | 0 < z.im} ∧
        ∫ z in {z | 0 < z.im}, g' z = ∫ z in {z | 0 < z.im}, ⟪φ z, ζ z⟫_ℝ) := by
  intro g g'
  have hH : (Complex.negConjLIE : ℂ → ℂ) ⁻¹' {z | 0 < z.im} = {z | 0 < z.im} := by
    ext z
    simp
  have hg : g = fun z ↦ g' (-conj z) := by
    funext z
    dsimp only [g, g']
    rw [crFormalAdjoint_crReflectedAdjoint]
  have hi := Complex.integrableOn_comp_negConj_preimage g' {z | 0 < z.im}
  have hleft := Complex.setIntegral_preimage_negConj g' {z | 0 < z.im}
  have hright := Complex.setIntegral_preimage_negConj (fun z ↦ ⟪φ z, ζ z⟫_ℝ) {z | 0 < z.im}
  rw [hH] at hi hleft hright
  rw [hg, hi, hleft, hright]

/-- The upper half-plane adjoint pairing with forcing `ζ` is equivalent to the weak
Cauchy–Riemann equation for the tangentially reflected fields and adjoint coefficients.
The tests take values in `Λ` at the real axis. The paired field `η` is locally `L^q` and
the forcing `ζ` is locally integrable up to the axis. Each adjoint test pairing must be
integrable. -/
theorem forall_setIntegral_inner_eq_iff_isWeakCRSolutionHalf_crReflectedAdjoint
    (Λ : Submodule ℝ V) (hΩ : ∀ z, z ∈ Ω' ↔ -conj z ∈ Ω) {η ζ : ℂ → V}
    (hη : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) η)
    (hζ : LocallyIntegrableOn ζ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) :
    (∀ φ : 𝓓(Ω, V), (∀ s : ℝ, φ s ∈ Λ) →
      let g : ℂ → ℝ := fun z ↦ ⟪fderiv ℝ (φ : ℂ → V) z 1 +
        J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z), η z⟫_ℝ
      IntegrableOn g {z | 0 < z.im} ∧
        ∫ z in {z | 0 < z.im}, g z = ∫ z in {z | 0 < z.im}, ⟪φ z, ζ z⟫_ℝ) ↔
      IsWeakCRSolutionHalf q Ω' Λ (crReflectedAdjointCoeff J) (crReflectedAdjointDeriv DJ)
        (crReflectedAdjointZeroth DJ S) (fun z ↦ η (-conj z)) (fun z ↦ ζ (-conj z)) := by
  have hmaps : MapsTo ρ Ω' Ω := fun z hz ↦ by simpa using (hΩ z).1 hz
  have hmaps' : MapsTo (ρ).symm Ω Ω' := fun z hz ↦ (hΩ ((ρ).symm z)).2 (by simpa using hz)
  have hclosed : MapsTo ρ ((Ω' : Set ℂ) ∩ {z | 0 ≤ z.im}) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
    rintro z ⟨hz, him⟩
    exact ⟨hmaps hz, by simpa using him⟩
  have hηρ : MemLpLoc q ((Ω' : Set ℂ) ∩ {z | 0 ≤ z.im}) (fun z ↦ η (-conj z)) := by
    simpa using hη.comp_continuousLinearEquiv_add ρ 0
      (fun z hz ↦ by simpa only [add_zero] using hclosed hz)
  have hζρ : LocallyIntegrableOn (fun z ↦ ζ (-conj z)) ((Ω' : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
    simpa [Function.comp_def] using hζ.comp_continuousLinearEquiv_of_mapsTo ρ hclosed
  simp only [isWeakCRSolutionHalf_iff, hηρ, hζρ, true_and]
  constructor
  · intro h ψ hψ
    let φ := (ρ).transportTestFunction ℝ hmaps ψ
    have hφ : ∀ s : ℝ, φ s ∈ Λ := by simpa [φ] using fun s : ℝ ↦ hψ (-s)
    have hval : (ψ : ℂ → V) = fun z ↦ φ (-conj z) := by
      funext z
      simp [φ]
    rw [hval]
    exact (upperHalfPlane_pairing_crReflectedAdjoint_iff φ η ζ).2 (h φ hφ)
  · intro h φ hφ
    let ψ := (ρ).symm.transportTestFunction ℝ hmaps' φ
    have hψ : ∀ s : ℝ, ψ s ∈ Λ := by simpa [ψ] using fun s : ℝ ↦ hφ (-s)
    have hval : (ψ : ℂ → V) = fun z ↦ φ (-conj z) := by
      funext z
      simp [ψ]
    have hh := h ψ hψ
    rw [hval] at hh
    exact (upperHalfPlane_pairing_crReflectedAdjoint_iff φ η ζ).1 hh

/-- A field annihilates the upper half-plane pairings with Cauchy–Riemann derivatives of tests
taking boundary values in `Λ` exactly when its tangential reflection solves the homogeneous
weak equation for the reflected adjoint coefficients. -/
theorem forall_setIntegral_inner_eq_zero_iff_isWeakCRSolutionHalf_crReflectedAdjoint
    (Λ : Submodule ℝ V) (hΩ : ∀ z, z ∈ Ω' ↔ -conj z ∈ Ω) {η : ℂ → V}
    (hη : MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) η) :
    (∀ φ : 𝓓(Ω, V), (∀ s : ℝ, φ s ∈ Λ) →
      let g : ℂ → ℝ := fun z ↦ ⟪fderiv ℝ (φ : ℂ → V) z 1 +
        J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z), η z⟫_ℝ
      IntegrableOn g {z | 0 < z.im} ∧ (∫ z in {z | 0 < z.im}, g z) = 0) ↔
      IsWeakCRSolutionHalf q Ω' Λ (crReflectedAdjointCoeff J) (crReflectedAdjointDeriv DJ)
        (crReflectedAdjointZeroth DJ S) (fun z ↦ η (-conj z)) 0 := by
  simpa [← Pi.zero_def] using
    forall_setIntegral_inner_eq_iff_isWeakCRSolutionHalf_crReflectedAdjoint
      (J := J) (DJ := DJ) (S := S) Λ hΩ hη (ζ := 0) locallyIntegrableOn_zero

end TauCeti
