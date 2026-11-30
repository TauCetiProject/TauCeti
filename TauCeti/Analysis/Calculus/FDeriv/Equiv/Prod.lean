/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# Derivatives of product maps preserving a coordinate

The derivative of a map of products that preserves the first coordinate near a point preserves
the first coordinate, and its second component is the derivative of the second coordinate
function. For a local diffeomorphism of products preserving the first coordinate, the inverse
derivative recovers the original second velocity from the first velocity and the transformed
second velocity. The inverse computation uses the pointwise inverse derivative law
`OpenPartialHomeomorph.fderiv_symm_apply_fderiv_apply_of_mem_source`.
-/

public section

open Filter Function Topology

variable {𝕜 P V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The derivative of a map of products that preserves the first coordinate near `x` preserves
that coordinate. Its second component is the derivative of the second coordinate function. -/
theorem fderiv_apply_of_fst_eventuallyEq {f : P × V → P × W} {x : P × V}
    (hf : (fun q ↦ (f q).1) =ᶠ[𝓝 x] Prod.fst) (hd : DifferentiableAt 𝕜 f x) (v : P × V) :
    fderiv 𝕜 f x v = (v.1, fderiv 𝕜 (fun q ↦ (f q).2) x v) := by
  apply Prod.ext
  · have hD := hf.fderiv_eq (𝕜 := 𝕜)
    rw [show (fun q ↦ (f q).1) = Prod.fst ∘ f from rfl, fderiv_comp _ differentiableAt_fst hd,
      fderiv_fst, fderiv_fst] at hD
    exact DFunLike.congr_fun hD v
  · rw [show (fun q ↦ (f q).2) = Prod.snd ∘ f from rfl, fderiv_comp _ differentiableAt_snd hd,
      fderiv_snd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']

namespace OpenPartialHomeomorph

/-- The derivative of a differentiable product chart preserving the first coordinate
preserves that same coordinate. Its second component is the derivative of the second
coordinate function. -/
theorem fderiv_apply_of_fst_eq
    (e : OpenPartialHomeomorph (P × V) (P × W))
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    {x : P × V} (hx : x ∈ e.source) (he : DifferentiableAt 𝕜 e x) (v : P × V) :
    fderiv 𝕜 e x v = (v.1, fderiv 𝕜 (fun q ↦ (e q).2) x v) :=
  fderiv_apply_of_fst_eventuallyEq
    (Filter.mem_of_superset (e.open_source.mem_nhds hx) fun q hq ↦ hfst q hq) he v

/-- For a local diffeomorphism of products preserving the first coordinate, applying the
derivative of the inverse second coordinate to the source velocity and the forward second
velocity recovers the original second velocity. -/
theorem fderiv_snd_symm_apply_fderiv_of_fst_eq
    (e : OpenPartialHomeomorph (P × V) (P × W))
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    {x : P × V} (hx : x ∈ e.source)
    (he : DifferentiableAt 𝕜 e x) (hes : DifferentiableAt 𝕜 e.symm (e x)) (v : P × V) :
    fderiv 𝕜 (fun q ↦ (e.symm q).2) (e x) (v.1, fderiv 𝕜 (fun q ↦ (e q).2) x v) = v.2 := by
  have h := e.fderiv_symm_apply_fderiv_apply_of_mem_source hx he hes v
  rw [e.fderiv_apply_of_fst_eq hfst hx he] at h
  rw [show (fun q ↦ (e.symm q).2) = Prod.snd ∘ e.symm from rfl,
    fderiv_comp _ differentiableAt_snd hes, fderiv_snd, ContinuousLinearMap.comp_apply]
  exact congrArg Prod.snd h

end OpenPartialHomeomorph
