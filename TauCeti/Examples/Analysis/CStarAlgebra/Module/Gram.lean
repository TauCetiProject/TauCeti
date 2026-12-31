/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Gram
public import TauCeti.Analysis.CStarAlgebra.Module.Self

/-!
# Gram matrices of families that are not Parseval frames

The Gram matrix of a finite Parseval frame is a projection
(`CStarMatrix.isStarProjection_gram`). The Parseval hypothesis cannot be dropped: the Gram matrix
of the one-element family `2` in `ℂ` is `4`, which is not a projection.
-/

public section

open scoped ComplexOrder

/-- The Gram matrix of the family `2` in `ℂ` is not a projection. -/
theorem CStarMatrix.not_isStarProjection_gram_two :
    ¬IsStarProjection (CStarMatrix.gram ℂ fun _ : Unit ↦ (2 : ℂ)) := fun h ↦ by
  have h' := congrArg (fun M : CStarMatrix Unit Unit ℂ ↦ M () ()) h.isIdempotentElem.eq
  norm_num [CStarMatrix.mul_apply, CStarModule.unop_inner_mulOpposite, map_ofNat] at h'
