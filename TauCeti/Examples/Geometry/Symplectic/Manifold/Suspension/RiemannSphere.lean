/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Chern
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Refl

/-!
# Example: the Chern transgression of the identity of the two-sphere

The mapping torus of the identity of the Riemann sphere `S² = OnePoint ℂ`, with its Fubini–Study
form, is `S² × S¹`. A loop of free loops of `S²` whose swept torus `T² → S²` has degree one
represents the class `A = [S²]` of `H₂(S² × S¹; ℤ)`, and its Chern transgression is the first
Chern number `ψ_c(A) = ⟨c₁(TS²), [S²]⟩ = 2` of the vertical tangent bundle on `A`. This file
checks this on the loop `t ↦ (s ↦ p (s, t))` traced by the standard sphere `p` of the Riemann
sphere, the based sphere `TauCeti.riemannSphereSquare` of degree one with the complex orientation
(`TauCeti.Examples.RiemannSphereTransgression.chernTransgression_sphereLoop_riemannSphereSquare`).

In the Floer theory of the identity of `S²` the index of a reference cylinder changes under
recapping by `A` by the spectral flow `ψ(A) = 2 ψ_c(A) = 4`, the index shift of a cap change by a
sphere in capped Floer theory. The computation here is the Chern half: a definition taking the
spectral flow to be `ψ_c` itself would give the odd value `2`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number by clutching, and `c₁(TS²) = 2`).
-/

public section

noncomputable section

open Module TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.Examples.RiemannSphereTransgression

/-- The identity of the Riemann sphere preserves its Fubini–Study form. -/
theorem mpullback_refl_fubiniStudyForm :
    SmoothForm.mpullback (Diffeomorph.refl 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞).contMDiff OnePoint.fubiniStudyForm =
        OnePoint.fubiniStudyForm :=
  -- The identity diffeomorphism is the identity map, whose pullback is the identity.
  LinearMap.congr_fun SmoothForm.mpullback_id OnePoint.fubiniStudyForm

/-- **The Chern transgression of the identity of `S²` on the class of `S²` is `2`.** For the
identity of the Riemann sphere with its Fubini–Study form, the loop of free loops
`t ↦ (s ↦ p (s, t))` traced by the standard sphere `p` at `∞` has Chern transgression
`c₁(TS²)[S²] = 2`, for any complex model fibre `G` of the vertical bundle. -/
theorem chernTransgression_sphereLoop_riemannSphereSquare (G : Type*) [NormedAddCommGroup G]
    [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ ℂ) → ℝ) = 2 * finrank ℂ G)] :
    SmoothMappingTorus.chernTransgression mpullback_refl_fubiniStudyForm
        OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate G
        (SeamedPath.const OnePoint.infty (SmoothMappingTorus.isFixedPt_refl_symm _))
        (Additive.ofMul
          ⟦SeamedPath.sphereLoop (SmoothMappingTorus.isFixedPt_refl_symm _) riemannSphereSquare⟧) =
      2 := by
  rw [SmoothMappingTorus.chernTransgression_refl_sphereLoop,
    OnePoint.firstChernHom_fubiniStudyForm_apply_mk_riemannSphereSquare]

end TauCeti.Examples.RiemannSphereTransgression
