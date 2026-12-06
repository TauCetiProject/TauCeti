/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Symplectic.Manifold.Kahler

/-!
# The Fubini–Study form is Kähler, on both models of complex projective space

The Fubini–Study form `ω_FS` of the sphere-quotient model `TauCeti.ComplexProjectiveSpace n` of
`CPⁿ` (`TauCeti.ComplexProjectiveSpace.fubiniStudyForm`) is closed and compatible with the complex
structure, hence a Kähler form (`TauCeti.ComplexProjectiveSpace.isKahler_fubiniStudyForm`).

Maps given by homogeneous polynomials, and complex submanifolds cut out by homogeneous equations,
live on the projectivization `ℙ ℂ (Fin (n + 1) → ℂ)`. This file transports `ω_FS` to it along the
biholomorphism `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` between the two models:
the form `TauCeti.ComplexProjectiveSpace.projectivizationFubiniStudyForm n` is the pullback of
`ω_FS` along the inverse biholomorphism, and it is a Kähler form on `ℙ ℂ (Fin (n + 1) → ℂ)`
(`TauCeti.ComplexProjectiveSpace.isKahler_projectivizationFubiniStudyForm`). With
`TauCeti.SmoothTwoForm.IsKahler.mpullback_ofComplexManifold`, its restrictions to complex
submanifolds of projective spaces and of their products are Kähler.

## Main declarations

* `TauCeti.ComplexProjectiveSpace.isKahler_fubiniStudyForm`: `ω_FS` is Kähler on `CPⁿ`.
* `TauCeti.ComplexProjectiveSpace.projectivizationFubiniStudyForm`: the Fubini–Study form of the
  projectivization `ℙ ℂ (Fin (n + 1) → ℂ)`.
* `TauCeti.ComplexProjectiveSpace.isKahler_projectivizationFubiniStudyForm`: it is Kähler.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Example 3.1.9 (iii) (the Fubini–Study form is Kähler).
-/

public section

open scoped ContDiff Manifold LinearAlgebra.Projectivization TauCeti.ComplexManifold

noncomputable section

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

variable (n) in
/-- **The Fubini–Study form is Kähler**: it is closed, and compatible with the complex structure of
`CPⁿ`. -/
theorem isKahler_fubiniStudyForm :
    (fubiniStudyForm n).IsKahler
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ComplexProjectiveSpace n)) :=
  SmoothTwoForm.isKahler_ofComplexManifold_iff.2
    ⟨(isSymplectic_fubiniStudyForm (n := n)).isClosed, compatible_fubiniStudyForm⟩

variable (n) in
/-- **The Fubini–Study form of the projectivization** `ℙ ℂ (Fin (n + 1) → ℂ)`: the pullback of
the Fubini–Study form `ω_FS` of the sphere-quotient model `CPⁿ` along the inverse of the
biholomorphism `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`, which sends the class
of a unit vector to the line it spans. -/
def projectivizationFubiniStudyForm : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  SmoothForm.mpullback (homeomorphProjectivization n).symm
    (contMDiff_homeomorphProjectivization_symm_real n ∞) (fubiniStudyForm n)

variable (n) in
/-- The Fubini–Study form of the projectivization is the pullback of `ω_FS` along the inverse of
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`. -/
theorem projectivizationFubiniStudyForm_def :
    projectivizationFubiniStudyForm n =
      SmoothForm.mpullback (homeomorphProjectivization n).symm
        (contMDiff_homeomorphProjectivization_symm_real n ∞) (fubiniStudyForm n) :=
  (rfl)

/-- The Fubini–Study form of the projectivization evaluates as `ω_FS` on the images of tangent
vectors in the sphere-quotient model. -/
theorem eval₂_projectivizationFubiniStudyForm (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (v w : TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    (projectivizationFubiniStudyForm n).eval₂ x v w =
      (fubiniStudyForm n).eval₂ ((homeomorphProjectivization n).symm x)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (homeomorphProjectivization n).symm x v)
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (homeomorphProjectivization n).symm x w) :=
  SmoothForm.eval₂_mpullback _ _ _ x v w

variable (n) in
/-- **The Fubini–Study form of the projectivization is Kähler**: it is the pullback of the Kähler
form `ω_FS` of `CPⁿ` along a biholomorphism. -/
theorem isKahler_projectivizationFubiniStudyForm :
    (projectivizationFubiniStudyForm n).IsKahler
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ))) := by
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (homeomorphProjectivization n).symm := by
    simpa only [coe_diffeomorphProjectivization_symm] using
      (diffeomorphProjectivization n ∞).symm.isLocalDiffeomorph.restrictScalars ℝ
  exact (isKahler_fubiniStudyForm n).mpullback_ofComplexManifold _
    ((contMDiff_homeomorphProjectivization_symm (n := n) ∞).mdifferentiable (by simp))
    fun x ↦ ((hloc x).isInvertible_mfderiv (by simp)).injective

end TauCeti.ComplexProjectiveSpace
