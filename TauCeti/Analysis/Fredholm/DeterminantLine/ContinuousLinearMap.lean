/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Ray
public import TauCeti.LinearAlgebra.Determinant.Line

/-!
# The determinant line of a bounded operator

The determinant line `det (ker T) ⊗ (det (coker T))^*` of a bounded operator `T : E →L[𝕜] F` of
normed spaces is that of the underlying linear map (`LinearMap.detLine`), and isomorphisms
`e₁ : E ≃L[𝕜] E'` and `e₂ : F ≃L[𝕜] F'` with `T' ∘ e₁ = e₂ ∘ T` induce an isomorphism
`det T ≃ det T'` (`LinearMap.detLineCongr`). This file states both for bounded operators.

The algebraic structures of `E` and `F` in `ContinuousLinearMap.detLine` are those underlying the
norms. For concrete function spaces, such as Sobolev spaces of sections of vector bundles, the
elaborator finds other terms for these structures when `T` is first coerced to a linear map.
The two terms are equal by definition, but checking this in statements about orientations of `det T`
is expensive.

## Main definitions

* `ContinuousLinearMap.detLine`: the determinant line of a bounded operator.
* `ContinuousLinearMap.detLineCongr`: the isomorphism of determinant lines induced by isomorphisms
  intertwining two bounded operators.
-/

public section

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 E F E' F' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- The **determinant line** `det (ker T) ⊗ (det (coker T))^*` of a bounded operator `T` of normed
spaces: the determinant line of the underlying linear map. -/
abbrev detLine (T : E →L[𝕜] F) : Type _ :=
  (T : E →ₗ[𝕜] F).detLine

/-- **Transport of determinant lines of bounded operators** along isomorphisms `e₁` and `e₂` of
their domains and codomains which intertwine them, `T' ∘ e₁ = e₂ ∘ T`. -/
def detLineCongr (T : E →L[𝕜] F) {T' : E' →L[𝕜] F'} (e₁ : E ≃L[𝕜] E') (e₂ : F ≃L[𝕜] F')
    (h : T' ∘L (e₁ : E →L[𝕜] E') = (e₂ : F →L[𝕜] F') ∘L T) : T.detLine ≃ₗ[𝕜] T'.detLine :=
  (T : E →ₗ[𝕜] F).detLineCongr e₁.toLinearEquiv e₂.toLinearEquiv
    (LinearMap.ext fun v ↦ congr($h v))

/-- Transport of determinant lines of bounded operators is transport of the determinant lines of the
underlying linear maps. -/
theorem detLineCongr_def (T : E →L[𝕜] F) {T' : E' →L[𝕜] F'} (e₁ : E ≃L[𝕜] E') (e₂ : F ≃L[𝕜] F')
    (h : T' ∘L (e₁ : E →L[𝕜] E') = (e₂ : F →L[𝕜] F') ∘L T) :
    T.detLineCongr e₁ e₂ h = (T : E →ₗ[𝕜] F).detLineCongr e₁.toLinearEquiv e₂.toLinearEquiv
      (LinearMap.ext fun v ↦ congr($h v)) :=
  (rfl)

/-- Scaling of the orientations of the determinant line of a bounded operator by nonzero real
numbers. This is the action on `Module.Ray`; for operators between Sobolev spaces instance search
does not find it unaided. -/
instance instSMulUnitsRayDetLine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) : SMul ℝˣ (Module.Ray ℝ T.detLine) :=
  inferInstance

end ContinuousLinearMap
