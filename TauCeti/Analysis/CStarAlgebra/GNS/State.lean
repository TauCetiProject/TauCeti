/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.CStarAlgebra.GNS.Basic

/-!
# The GNS space of a state

A state `φ` of a possibly nonunital C⋆-algebra has norm one, so it is not the zero functional and
its GNS Hilbert space is nonzero (`TauCeti.nontrivial_gns_toPositiveLinearMap`), by
`PositiveLinearMap.nontrivial_gns_iff`.
-/

public section

open WeakDual

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The GNS space of a state is nonzero. -/
instance nontrivial_gns_toPositiveLinearMap (φ : stateSpace A) :
    Nontrivial (StateSpace.toPositiveLinearMap φ).GNS := by
  refine (PositiveLinearMap.nontrivial_gns_iff _).2 fun h ↦ ?_
  have h₀ : toStrongDual (φ : WeakDual ℂ A) = 0 := ContinuousLinearMap.ext fun a ↦ by
    rw [toStrongDual_apply, ← StateSpace.toPositiveLinearMap_apply, h]
    simp
  have h₁ := norm_toStrongDual_of_mem_stateSpace φ.property
  rw [h₀, norm_zero] at h₁
  exact zero_ne_one h₁

end TauCeti
