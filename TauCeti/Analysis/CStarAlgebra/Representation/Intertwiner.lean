/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Adjoints of intertwiners

A bounded operator `S : H → H'` between Hilbert spaces intertwines two star-preserving maps `π`
and `π'` into bounded operators when `S π(b) = π'(b) S` for all `b`. Its adjoint then intertwines
them in the other direction, `S† π'(b) = π(b) S†`. This is the Hilbert-space counterpart of
`TauCeti.AdjointableMap.adjoint_comp_eq_comp_adjoint` for adjointable operators of Hilbert
C⋆-modules.

## Main declarations

* `ContinuousLinearMap.adjoint_comp_eq_comp_adjoint`: the adjoint of an intertwiner is an
  intertwiner.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 H H' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']

/-- If `S` intertwines two star-preserving maps into bounded operators, `S π(b) = π'(b) S`, then
its adjoint intertwines them in the other direction: `S† π'(b) = π(b) S†`. -/
theorem adjoint_comp_eq_comp_adjoint {B G G' : Type*} [Star B]
    [FunLike G B (H →L[𝕜] H)] [StarHomClass G B (H →L[𝕜] H)]
    [FunLike G' B (H' →L[𝕜] H')] [StarHomClass G' B (H' →L[𝕜] H')]
    {π : G} {π' : G'} {S : H →L[𝕜] H'} (hS : ∀ b, S.comp (π b) = (π' b).comp S) (b : B) :
    (adjoint S).comp (π' b) = (π b).comp (adjoint S) := by
  have h := congr(adjoint $(hS (star b)))
  simpa only [adjoint_comp, map_star, star_eq_adjoint, adjoint_adjoint] using h.symm

end ContinuousLinearMap
