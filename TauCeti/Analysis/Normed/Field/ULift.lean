/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# The normed field structure on `ULift`

Mathlib makes `ULift K` a normed commutative ring when `K` is one, and a field when `K` is one. For
a normed field `K` the two structures together make `ULift K` a normed field, nontrivially normed
when `K` is. The topology is the one of `ULift.topologicalSpace`.
-/

public section

universe u v

namespace ULift

/-- The lift of a normed field to a higher universe is a normed field. -/
instance normedField {K : Type u} [NormedField K] : NormedField (ULift.{v} K) where
  __ := ULift.normedCommRing (α := K)
  __ := ULift.field (α := K)
  norm_mul x y := norm_mul x.down y.down

/-- The lift of a nontrivially normed field to a higher universe is nontrivially normed. -/
instance nontriviallyNormedField {K : Type u} [NontriviallyNormedField K] :
    NontriviallyNormedField (ULift.{v} K) where
  non_trivial :=
    have ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    ⟨up x, hx⟩

end ULift
