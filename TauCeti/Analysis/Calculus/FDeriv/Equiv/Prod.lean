/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Equiv
public import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Derivatives of local diffeomorphisms of products

For an open partial homeomorphism of products preserving the first coordinate, the derivative
preserves the first coordinate, and the inverse derivative recovers the original second velocity
from the first velocity and the transformed second velocity. These identities transport fibre
derivatives through changes of graph coordinates that depend on the base point.

For an arbitrary open partial homeomorphism `e` out of a product, the derivative of the inverse
sends the derivative of a horizontal slice back to horizontal vectors,
`De⁻¹ (D(e(·, p.2)) x) = (x, 0)`
(`OpenPartialHomeomorph.fderiv_symm_apply_fderiv_slice_left_apply`).
-/

public section

open Filter Function Topology

variable {𝕜 P V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

namespace OpenPartialHomeomorph

/-- The derivative of a differentiable product chart preserving the first coordinate
preserves that same coordinate. Its second component is the derivative of the second
coordinate function. -/
theorem fderiv_apply_of_fst_eq
    (e : OpenPartialHomeomorph (P × V) (P × W))
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    {x : P × V} (hx : x ∈ e.source) (he : DifferentiableAt 𝕜 e x) (v : P × V) :
    fderiv 𝕜 e x v = (v.1, fderiv 𝕜 (fun q ↦ (e q).2) x v) :=
  TauCeti.fderiv_apply_of_fst_eventuallyEq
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
  rw [fderiv.snd hes, ContinuousLinearMap.comp_apply]
  exact congrArg Prod.snd h

/-- **The inverse chart undoes the derivative of a horizontal slice.** At a point `p` of the
source of an open partial homeomorphism `e` out of a product, where the slice `x ↦ e (x, p.2)` is
differentiable at `p.1` and the inverse is differentiable at `e p`, the derivative of the inverse
sends the derivative of the slice back to the horizontal vector: `De⁻¹ (D(e(·, p.2)) x) = (x, 0)`.
-/
theorem fderiv_symm_apply_fderiv_slice_left_apply {e : OpenPartialHomeomorph (P × V) W}
    {p : P × V} (hp : p ∈ e.source) (hu : DifferentiableAt 𝕜 (fun x ↦ e (x, p.2)) p.1)
    (hs : DifferentiableAt 𝕜 e.symm (e p)) (x : P) :
    fderiv 𝕜 e.symm (e p) (fderiv 𝕜 (fun x ↦ e (x, p.2)) p.1 x) = (x, 0) := by
  have hs' : DifferentiableAt 𝕜 e.symm (e (p.1, p.2)) := hs
  -- The inverse chart undoes the slice near `p.1`, so its derivative undoes the slice's.
  have hloc : (fun x ↦ e.symm (e (x, p.2))) =ᶠ[𝓝 p.1] fun x ↦ (x, p.2) := by
    have hmem : ∀ᶠ x in 𝓝 p.1, (x, p.2) ∈ e.source :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds hp)
    exact hmem.mono fun x hx ↦ e.left_inv hx
  have h := ((hs'.hasFDerivAt.comp p.1 hu.hasFDerivAt).congr_of_eventuallyEq hloc.symm).unique
    (hasFDerivAt_prodMk_left p.1 p.2)
  simpa using congrArg (· x) h

end OpenPartialHomeomorph
