/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Resolvent
public import TauCeti.Topology.Sets.GraphConvergence
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Graphical convergence of maximal monotone relations

In a real Hilbert space, convergence of maximal monotone graphs is equivalent to
pointwise convergence of the resolvents at any one positive step size. For subdifferentials
this is the passage from graphs to proximal maps in Attouch's theorem
(Rockafellar and Wets, *Variational Analysis*, Theorem 12.35, p. 552).
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {l : Filter ι} {Γ : ι → Set (E × E)} {G : Set (E × E)} {γ : ℝ}

/-- Maximal monotone relations converge in the Painlevé–Kuratowski sense exactly when
their resolvents converge pointwise at a fixed positive step size. -/
theorem isKuratowskiLimit_iff_tendsto_resolvent
    (hΓ : ∀ i, Maximal (IsMonotoneSet (innerₗ E)) (Γ i))
    (hG : Maximal (IsMonotoneSet (innerₗ E)) G) (hγ : 0 < γ) :
    IsKuratowskiLimit l Γ G ↔
      ∀ z, Tendsto (fun i ↦ resolvent (Γ i) γ z) l (𝓝 (resolvent G γ z)) := by
  have heq : Equicontinuous (fun i ↦ resolvent (Γ i) γ) :=
    (LipschitzWith.uniformEquicontinuous _ 1 fun i ↦
      lipschitzOnWith_univ.mp (resolvent_spec (hΓ i) hγ).2.lipschitzOnWith_one).equicontinuous
  -- Send (z, x) to (x, (z - x) / γ) by swapping, undoing the shear and scaling.
  let e : E × E ≃ₜ E × E := ((Homeomorph.prodComm E E).trans
    (Homeomorph.shearAddRight E).symm).trans
      ((Homeomorph.refl E).prodCongr (Homeomorph.smulOfNeZero γ hγ.ne').symm)
  have graph (A : Set (E × E)) (hA : Maximal (IsMonotoneSet (innerₗ E)) A) :
      univ.graphOn (resolvent A γ) = e ⁻¹' A := by
    ext ⟨z, x⟩
    suffices resolvent A γ z = x ↔ (x, γ⁻¹ • (z - x)) ∈ A by
      simpa [e, neg_add_eq_sub] using this
    refine ⟨fun hx ↦ ?_, hA.prop.resolvent_eq hγ⟩
    subst x
    exact resolvent_mem ((resolvent_spec hA hγ).1 z)
  rw [← heq.isKuratowskiLimit_graphOn_iff_tendsto, graph G hG,
    funext fun i ↦ graph (Γ i) (hΓ i)]
  refine ⟨fun h ↦ h.preimage e.continuous e.isOpenMap, fun h ↦ ?_⟩
  simpa only [e.preimage_symm, e.image_preimage] using
    h.preimage e.symm.continuous e.symm.isOpenMap

end TauCeti
