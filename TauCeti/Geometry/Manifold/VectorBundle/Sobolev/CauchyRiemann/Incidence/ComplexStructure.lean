/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence

/-!
# Incidence operators for equal complex structures on a real vector bundle

A continuous complex structure `C` on a real vector bundle `W` makes it a complex vector bundle
`C.Fiber` (`TauCeti.Bundle.ContinuousComplexStructure.Fiber`). For two complex structures that are
equal, but not definitionally, `C.Fiber` and `C'.Fiber` are different types. This file moves a
smooth real Cauchy–Riemann operator from `C'.Fiber` to `C.Fiber`, with the same values on the
underlying sections of `W` and with incidence operators of the same nullity
(`IsRealCauchyRiemannOperator.exists_finrank_ker_sobolevLIncidence_eq_of_complexStructure_eq`).
This applies to the normal bundle of a curve that is pseudoholomorphic for two almost complex
structures agreeing along it.
-/

public section

noncomputable section

open Bundle Set Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti.IsRealCauchyRiemannOperator

variable {P S : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S]
  {W : S → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [TopologicalSpace (TotalSpace P W)] [FiberBundle P W] [VectorBundle ℝ P W]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]

/-- **Transport along an equality of complex structures.** Let `C` and `C'` be equal complex
structures on a real vector bundle over a Riemann surface. Every smooth real Cauchy–Riemann operator
`D'` for `C'` is a smooth real Cauchy–Riemann operator `D` for `C`: they agree on sections of the
real bundle, and their incidence operators at any points have the same nullity, whatever the finite
bundle atlases and the exponents above `1` used to realize them, if Sobolev sections have continuous
representatives. -/
theorem exists_finrank_ker_sobolevLIncidence_eq_of_complexStructure_eq
    {C C' : TauCeti.Bundle.ContinuousComplexStructure P W} (h : C' = C) :
    letI := VectorBundle.restrictScalars ℝ ℂ G C.Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G C'.Fiber
    ∀ [ContMDiffVectorBundle ∞ G C.Fiber 𝓘(ℝ, ℂ)] [ContMDiffVectorBundle ∞ G C'.Fiber 𝓘(ℝ, ℂ)]
      {D' : (Π x : S, C'.Fiber x) → Π x : S, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] C'.Fiber x}
      (hD' : IsRealCauchyRiemannOperator G (ofComplexManifold ℂ S) D')
      (hD's : ContMDiffCovariantDerivativeOn G ∞ D' univ),
      ∃ (D : (Π x : S, C.Fiber x) → Π x : S, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] C.Fiber x)
        (hD : IsRealCauchyRiemannOperator G (ofComplexManifold ℂ S) D)
        (hDs : ContMDiffCovariantDerivativeOn G ∞ D univ),
        (∀ (n : Π x, W x) (x : S) (v : TangentSpace 𝓘(ℝ, ℂ) x),
          C.fiberEquiv x (D (fun y ↦ (C.fiberEquiv y).symm (n y)) x v) =
            C'.fiberEquiv x (D' (fun y ↦ (C'.fiberEquiv y).symm (n y)) x v)) ∧
        ∀ (A : FiniteBundleAtlas ℂ S G C.Fiber) {p : ℝ≥0∞} [Fact (1 ≤ p)] (_ : 1 < p)
          (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
          (A' : FiniteBundleAtlas ℂ S G C'.Fiber) {p' : ℝ≥0∞} [Fact (1 ≤ p')] (_ : 1 < p')
          (hc' : SobolevSection.HasContinuousRepresentatives A' volume p' 1) {ι : Type*}
          (x : ι → S),
          finrank ℝ (sobolevLIncidence A' hD' hD's hc' x).ker =
            finrank ℝ (sobolevLIncidence A hD hDs hc x).ker := by
  subst h
  intro _ _ D' hD' hD's
  exact ⟨D', hD', hD's, fun _ _ _ ↦ rfl, fun A _ _ hp hc A' _ _ hp' hc' _ x ↦
    finrank_ker_sobolevLIncidence_eq A' hD' hD's hp' hc' A hp hc x⟩

end TauCeti.IsRealCauchyRiemannOperator
