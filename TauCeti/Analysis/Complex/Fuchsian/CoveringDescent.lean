/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.CoarseQuotient
public import TauCeti.Topology.Covering.Monodromy.Germ

/-!
# Local holomorphic descent for free Fuchsian actions

Neighborhood holomorphy on the upper half-plane descends to the fixed inverse chart of
a free, properly discontinuous Fuchsian quotient. The same criterion applies at the
lifted endpoint and at each point of a lifted path.
-/

public section

open Filter MulAction Topology UpperHalfPlane unitInterval
open scoped Manifold MatrixGroups

namespace TauCeti.UpperHalfPlane

open IsLocalHomeomorph IsCoveringMap

section Fuchsian

variable {Γ : Subgroup PSL(2, ℝ)} [ProperlyDiscontinuousSMul Γ ℍ] [IsCancelSMul Γ ℍ]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℂ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

local notation "orbitCover" =>
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := ℍ))

/-- Neighborhood holomorphy upstairs descends to neighborhood holomorphy of the one fixed
quotient-chart representative selected by `τ₀`. -/
theorem eventually_mdifferentiableAt_localComponent
    (τ₀ : ℍ) (f : ℍ → M')
    (hF : ∀ᶠ τ in 𝓝 τ₀, MDifferentiableAt 𝓘(ℂ) I' f τ) :
    ∀ᶠ y in 𝓝 (Quotient.mk (orbitRel Γ ℍ) τ₀),
      MDifferentiableAt 𝓘(ℂ) I' (localComponent (orbitCover).isLocalHomeomorph τ₀ f) y := by
  let e := (orbitCover).isLocalHomeomorph.localInverseAt τ₀
  have hy : Quotient.mk (orbitRel Γ ℍ) τ₀ ∈ e.source :=
    (orbitCover).isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hnear : ∀ᶠ y in 𝓝 (Quotient.mk (orbitRel Γ ℍ) τ₀),
      MDifferentiableAt 𝓘(ℂ) I' f (e y) := by
    apply (e.continuousAt hy).eventually
    simpa only [e, (orbitCover).isLocalHomeomorph.localInverseAt_apply_self]
      using hF
  filter_upwards [e.open_source.mem_nhds hy, hnear] with y hy hFy
  have hproj := (orbitCover).isLocalHomeomorph.apply_localInverseAt_of_mem hy
  rw [← hproj]
  apply Subgroup.mdifferentiableAt_of_comp_quotientMk (IsCancelSMul.stabilizer_eq_bot (e y))
  exact hFy.congr_of_eventuallyEq
    (localComponent_comp_projection_eventuallyEq_of_mem_target (orbitCover).isLocalHomeomorph
      τ₀ f (e.map_source hy))

/-- If the function is holomorphic near the lifted endpoint, the endpoint chart
representative is holomorphic near the endpoint downstairs. -/
theorem eventually_mdifferentiableAt_endpointComponent
    {x y : orbitRel.Quotient Γ ℍ} (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {x})
    (f : ℍ → M')
    (hF : ∀ᶠ z in 𝓝 ((orbitCover).isCoveringMap.monodromy γ τ : ℍ),
      MDifferentiableAt 𝓘(ℂ) I' f z) :
    ∀ᶠ z in 𝓝 y,
      MDifferentiableAt 𝓘(ℂ) I' (endpointComponent (orbitCover).isCoveringMap γ τ f) z := by
  have hend : Quotient.mk (orbitRel Γ ℍ) ((orbitCover).isCoveringMap.monodromy γ τ : ℍ) = y :=
    ((orbitCover).isCoveringMap.monodromy γ τ).property
  simpa only [endpointComponent_def, hend] using
    eventually_mdifferentiableAt_localComponent (Γ := Γ)
      ((orbitCover).isCoveringMap.monodromy γ τ) f hF

/-- For each fixed path parameter, its fixed quotient-chart representative is holomorphic
on a neighborhood of the corresponding base-path point. -/
theorem eventually_mdifferentiableAt_pathLocalComponent
    {x y : orbitRel.Quotient Γ ℍ} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {x})
    (f : ℍ → M')
    (t : I)
    (hF : ∀ᶠ z in 𝓝 ((orbitCover).isCoveringMap.liftPath
      γ.toContinuousMap τ (γ.source.trans τ.property.symm) t),
      MDifferentiableAt 𝓘(ℂ) I' f z) :
    ∀ᶠ z in 𝓝 (γ t),
      MDifferentiableAt 𝓘(ℂ) I'
        (pathLocalComponent (orbitCover).isCoveringMap γ τ f t) z := by
  have hpoint := (orbitCover).isCoveringMap.liftPath_apply
    γ.toContinuousMap τ (γ.source.trans τ.property.symm) t
  simpa only [pathLocalComponent_def, hpoint, Path.coe_toContinuousMap] using
    eventually_mdifferentiableAt_localComponent (Γ := Γ)
      ((orbitCover).isCoveringMap.liftPath
        γ.toContinuousMap τ (γ.source.trans τ.property.symm) t) f hF

end Fuchsian

end TauCeti.UpperHalfPlane
