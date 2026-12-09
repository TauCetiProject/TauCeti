/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import TauCeti.Dynamics.Flow.Basic

/-!
# Pseudo-gradients in dimension zero

Let `M` be a manifold modelled on a zero-dimensional space `E`, that is, a discrete set of points.
Every function on `M` is a Morse function whose critical points are all the points of `M`
(`TauCeti.isMorse_of_subsingleton`, `TauCeti.criticalPoints_eq_univ_of_subsingleton`). This file
describes the pseudo-gradients of these functions and their flows, the finite point model on which
Morse homology and the Morse cup product are computed in dimension zero.

Every vector field on `M` is a pseudo-gradient adapted to every function
(`TauCeti.isAdaptedPseudoGradient_of_subsingleton`): the tangent spaces are zero, so the conditions
on the derivative of the function and on the field in a Morse chart hold trivially. When `M` is
compact, the flow of a pseudo-gradient is the identity, since every flow on a discrete space is
(`Flow.eq_id_of_discreteTopology`), so the stable and the unstable manifold of a point are the point
itself.

## Main declarations

* `TauCeti.isAdaptedPseudoGradient_of_subsingleton`: in dimension zero every vector field is a
  pseudo-gradient adapted to every function.
* `TauCeti.IsAdaptedPseudoGradient.flow_eq_id_of_subsingleton`: the flow is the identity.
* `TauCeti.IsAdaptedPseudoGradient.stableSet_flow_of_subsingleton`,
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_flow_of_subsingleton`: the stable and unstable
  manifolds are points.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **In dimension zero every vector field is an adapted pseudo-gradient.** On a manifold modelled
on a zero-dimensional space, every vector field `X` is a pseudo-gradient adapted to every function
`f`: the manifold is discrete, so `X` is smooth, every point is a critical point of the Morse
function `f`, and in a Morse chart both sides of the linearity condition live in the zero space. -/
theorem isAdaptedPseudoGradient_of_subsingleton [Subsingleton E] (f : M → ℝ)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) : IsAdaptedPseudoGradient f X where
  contMDiff :=
    have : DiscreteTopology M := ChartedSpace.discreteTopology E M
    contMDiff_of_discreteTopology
  mvfderiv_apply_lt_zero x hx := (hx (ContinuousLinearMap.ext fun v ↦ by
    rw [show v = 0 from Subsingleton.elim (α := E) v 0, map_zero, map_zero])).elim
  exists_morseChart x hx :=
    have : IsEmpty (Fin (Module.finrank ℝ E)) := by
      rw [Module.finrank_zero_of_subsingleton]
      infer_instance
    ⟨(isMorse_of_subsingleton.nonempty_morseChart hx).some, fun _ _ ↦ Subsingleton.elim _ _⟩

namespace IsAdaptedPseudoGradient

variable [CompactSpace M] [T2Space M] [Subsingleton E]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

section Flow

variable (hX : IsAdaptedPseudoGradient f X)

/-- **In dimension zero the flow of a pseudo-gradient is the identity**: the manifold is
discrete. -/
theorem flow_eq_id_of_subsingleton : hX.flow = Flow.id ℝ M :=
  have : DiscreteTopology M := ChartedSpace.discreteTopology E M
  hX.flow.eq_id_of_discreteTopology

/-- In dimension zero the stable manifold of a point is the point itself. -/
@[simp]
theorem stableSet_flow_of_subsingleton (x : M) : hX.flow.stableSet x = {x} := by
  rw [hX.flow_eq_id_of_subsingleton, Flow.stableSet_id]

/-- In dimension zero the unstable manifold of a point is the point itself. -/
@[simp]
theorem unstableSet_flow_of_subsingleton (x : M) : hX.flow.unstableSet x = {x} := by
  rw [hX.flow_eq_id_of_subsingleton, Flow.unstableSet_id]

end Flow

end IsAdaptedPseudoGradient

end TauCeti
