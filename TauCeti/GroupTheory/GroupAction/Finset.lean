/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Finite sets of fixed points

The image of a finite set of fixed points in the ambient type is stable under the action.
This permits using invariant elements as numerators in an equivariant rational localization.
-/

public section

open MulAction

/-- A finite set of fixed points is stable under the ambient action. -/
theorem Finset.smul_mem_map_subtype_fixedPoints {B G : Type*} [Monoid G] [MulAction G B]
    (T : Finset (fixedPoints G B)) (g : G) (t : B)
    (ht : t ∈ T.map (Function.Embedding.subtype _)) :
    g • t ∈ T.map (Function.Embedding.subtype _) := by
  rwa [mem_fixedPoints.mp (T.property_of_mem_map_subtype ht) g]
