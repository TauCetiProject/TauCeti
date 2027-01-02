/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Vector spans of dilated sets

Mathlib's `AffineSubspace.smul_span` describes the affine span of a dilate `a • s`. This file adds
the corresponding statement for the vector span, which does not change when `a` is a unit. So the
dilates of a set by nonzero scalars have the same dimension.

## Main statements

* `TauCeti.vectorSpan_smul_eq_of_isUnit`: the sets `a • s` and `s` have the same vector span.
-/

public section

open scoped Pointwise

namespace TauCeti

/-- Dilating a set by a unit does not change its vector span. -/
theorem vectorSpan_smul_eq_of_isUnit {k V : Type*} [Ring k] [AddCommGroup V] [Module k V] {a : k}
    (ha : IsUnit a) (s : Set V) : vectorSpan k (a • s) = vectorSpan k s := by
  have h : a • s -ᵥ a • s = a • (s -ᵥ s) := by
    simp only [← Set.image_smul, ← Set.image2_vsub, Set.image_image2, Set.image2_image_left,
      Set.image2_image_right, vsub_eq_sub, smul_sub]
  rw [vectorSpan_def, h, Submodule.span_smul_eq_of_isUnit _ _ ha, vectorSpan_def]

end TauCeti
