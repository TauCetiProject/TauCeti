/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Basic

/-!
# The embedding `i ↦ i + k` of `ComplexShape.up A`

Extending or restricting a cochain complex indexed by an additive commutative right-cancellative
semigroup `A` with `1` along the translation embedding `i ↦ i + k` of `ComplexShape.up A` into
itself shifts degrees without changing differentials (with zero objects outside the image when
extending). This is Mathlib's `ComplexShape.embeddingUp'Add 1 k`, restated for the shape
`ComplexShape.up A` (which is only definitionally `ComplexShape.up' 1`) so that it applies directly
to `CochainComplex C A` and rewriting and instance synthesis work there without shape mismatches.

## Main definitions

* `ComplexShape.embeddingUpAdd`: the embedding `i ↦ i + k` of `ComplexShape.up A`.
-/

public section

namespace ComplexShape

section

variable {A : Type*} [AddCommSemigroup A] [IsRightCancelAdd A] [One A]

/-- The embedding `i ↦ i + k` of `ComplexShape.up A` into itself: Mathlib's
`ComplexShape.embeddingUp'Add 1 k`, since `ComplexShape.up A` unfolds to `up' 1`. -/
def embeddingUpAdd (k : A) : (ComplexShape.up A).Embedding (ComplexShape.up A) :=
  embeddingUp'Add (1 : A) k

@[simp]
lemma embeddingUpAdd_f (k i : A) : (embeddingUpAdd k).f i = i + k := (rfl)

instance (k : A) : (embeddingUpAdd k).IsRelIff :=
  inferInstanceAs (embeddingUp'Add (1 : A) k).IsRelIff

instance (k : A) : (embeddingUpAdd k).IsTruncGE :=
  inferInstanceAs (embeddingUp'Add (1 : A) k).IsTruncGE

end

end ComplexShape
