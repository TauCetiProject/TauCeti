/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Nondegenerate
public import TauCeti.Analysis.CStarAlgebra.Representation.Nondegenerate

/-!
# Nondegenerate representations as left actions

A representation `π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)` on a Hilbert space is a left action
`π.toAdjointableAction` of `B` on the Hilbert `ℂ`-module `H`. The two notions of nondegeneracy
agree.

## Main declarations

* `NonUnitalStarAlgHom.isNondegenerateAction_toAdjointableAction_iff`: a representation is
  nondegenerate exactly when it is as a left action.
-/

public section

open scoped ComplexOrder WithCStarModule

namespace NonUnitalStarAlgHom

/-- A representation is nondegenerate exactly when it is nondegenerate as a left action by
adjointable operators. -/
@[simp] theorem isNondegenerateAction_toAdjointableAction_iff {B H : Type*}
    [NonUnitalCStarAlgebra B] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)} :
    π.toAdjointableAction.IsNondegenerateAction ↔ π.IsNondegenerate := by
  have h : (Set.range fun p : B × H ↦ π.toAdjointableAction p.1 p.2) = ⋃ b, Set.range (π b) := by
    ext z
    simp
  rw [isNondegenerateAction_iff_dense, isNondegenerate_iff_dense, h]

end NonUnitalStarAlgHom
