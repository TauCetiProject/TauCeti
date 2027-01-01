/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# The universe lift of a normed field

The universe lift of a normed field is a normed field (`ULift.normedField`), with the norm of the
underlying element, and it is nontrivially normed if the field is
(`ULift.nontriviallyNormedField`). Mathlib has the corresponding instance for normed commutative
rings (`ULift.normedCommRing`).
-/

public section

/-- The universe lift of a normed field is a normed field. -/
instance ULift.normedField {K : Type*} [NormedField K] : NormedField (ULift K) :=
  { ULift.normedCommRing, ULift.field with
    norm_mul := fun x y ↦ norm_mul x.down y.down }

/-- The universe lift of a nontrivially normed field is nontrivially normed. -/
instance ULift.nontriviallyNormedField {K : Type*} [NontriviallyNormedField K] :
    NontriviallyNormedField (ULift K) where
  non_trivial :=
    have ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    ⟨up x, hx⟩
