/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# Derivatives of local product diffeomorphisms preserving a coordinate

The first derivative preserves the first coordinate, and the second component is the
derivative of the second coordinate function. The inverse derivative recovers the
original second velocity from the first velocity and the transformed second velocity.
The inverse computation uses the local inverse derivative law in
`OpenPartialHomeomorph.fderiv_symm_comp_fderiv`.
-/

public section

open Filter Function Topology

namespace OpenPartialHomeomorph

variable {𝕜 P V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The derivative of a differentiable product chart preserving the first coordinate
preserves that same coordinate. Its second component is the derivative of the second
coordinate function. -/
theorem fderiv_apply_of_fst_eq
    (e : OpenPartialHomeomorph (P × V) (P × W))
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    {x : P × V} (hx : x ∈ e.source) (he : DifferentiableAt 𝕜 e x) (v : P × V) :
    fderiv 𝕜 e x v = (v.1, fderiv 𝕜 (Prod.snd ∘ e) x v) := by
  apply Prod.ext
  · have hx' : ∀ᶠ q in 𝓝 x, q ∈ e.source := e.open_source.mem_nhds hx
    have hEq : Prod.fst ∘ e =ᶠ[𝓝 x] (Prod.fst : P × V → P) :=
      hx'.mono fun q hq ↦ hfst q hq
    have hD := hEq.fderiv_eq (𝕜 := 𝕜)
    rw [fderiv_comp _ differentiableAt_fst he, fderiv_fst, fderiv_fst] at hD
    exact DFunLike.congr_fun hD v
  · rw [fderiv_comp _ differentiableAt_snd he, fderiv_snd]
    rfl

/-- For a local diffeomorphism of products preserving the first coordinate, applying the
derivative of the inverse second coordinate to the source velocity and the forward second
velocity recovers the original second velocity. -/
theorem fderiv_snd_symm_apply_fderiv_of_fst_eq
    (e : OpenPartialHomeomorph (P × V) (P × W))
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    {x : P × V} (hx : x ∈ e.source)
    (he : DifferentiableAt 𝕜 e x) (hes : DifferentiableAt 𝕜 e.symm (e x)) (v : P × V) :
    fderiv 𝕜 (Prod.snd ∘ e.symm) (e x) (v.1, fderiv 𝕜 (Prod.snd ∘ e) x v) = v.2 := by
  have hEd : DifferentiableAt 𝕜 e (e.symm (e x)) := by simpa only [e.left_inv hx] using he
  have hComp := e.fderiv_symm_comp_fderiv (e.map_source hx) hEd hes
  rw [e.left_inv hx] at hComp
  have h := DFunLike.congr_fun hComp v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  rw [e.fderiv_apply_of_fst_eq hfst hx he] at h
  rw [fderiv_comp _ differentiableAt_snd hes, fderiv_snd, ContinuousLinearMap.comp_apply]
  exact congrArg Prod.snd h

end OpenPartialHomeomorph
