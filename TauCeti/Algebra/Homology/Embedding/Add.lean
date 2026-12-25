/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# The embeddings `i ↦ i + k` of `ComplexShape.up A` and `ComplexShape.down A`

Extending or restricting a cochain or chain complex indexed by an additive commutative
right-cancellative semigroup `A` with `1` along the translation embedding `i ↦ i + k` of
`ComplexShape.up A` or `ComplexShape.down A` into itself shifts degrees without changing
differentials (with zero objects outside the image when extending). These are Mathlib's
`ComplexShape.embeddingUp'Add 1 k` and `ComplexShape.embeddingDown'Add 1 k`, restated for the
shapes `ComplexShape.up A` and `ComplexShape.down A` (which are only definitionally `up' 1` and
`down' 1`) so that they apply directly to `CochainComplex C A` and `ChainComplex C A` and rewriting
and instance synthesis work there without shape mismatches.

## Main definitions

* `ComplexShape.embeddingUpAdd`: the embedding `i ↦ i + k` of `ComplexShape.up A`.
* `ComplexShape.embeddingDownAdd`: the embedding `i ↦ i + k` of `ComplexShape.down A`.

## Main results

* `HomologicalComplex.isZero_extend_embeddingUpAdd_X`: for a canonically ordered `A`, the
  extension along `embeddingUpAdd k` is zero at every degree `m` with `¬ k ≤ m`.
* `HomologicalComplex.isZero_extend_embeddingDownAdd_X`: for a canonically ordered `A`, the
  extension along `embeddingDownAdd k` is zero at every degree `m` with `¬ k ≤ m`.
-/

public section

namespace ComplexShape

section

variable {A : Type*} [AddCommSemigroup A] [IsRightCancelAdd A] [One A]

/-- The embedding `i ↦ i + k` of `ComplexShape.up A` into itself: Mathlib's
`ComplexShape.embeddingUp'Add 1 k`, since `ComplexShape.up A` unfolds to `up' 1`. -/
@[to_dual embeddingDownAdd
/-- The embedding `i ↦ i + k` of `ComplexShape.down A` into itself: Mathlib's
`ComplexShape.embeddingDown'Add 1 k`, since `ComplexShape.down A` unfolds to `down' 1`. -/]
def embeddingUpAdd (k : A) : (ComplexShape.up A).Embedding (ComplexShape.up A) :=
  embeddingUp'Add (1 : A) k

@[to_dual (attr := simp) embeddingDownAdd_f]
lemma embeddingUpAdd_f (k i : A) : (embeddingUpAdd k).f i = i + k := (rfl)

@[to_dual instIsRelIffEmbeddingDownAdd]
instance (k : A) : (embeddingUpAdd k).IsRelIff :=
  inferInstanceAs (embeddingUp'Add (1 : A) k).IsRelIff

@[to_dual instIsTruncLEEmbeddingDownAdd]
instance (k : A) : (embeddingUpAdd k).IsTruncGE :=
  inferInstanceAs (embeddingUp'Add (1 : A) k).IsTruncGE

end

end ComplexShape

namespace HomologicalComplex

open CategoryTheory Limits

section

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {A : Type*} [AddCommSemigroup A] [IsRightCancelAdd A] [One A] [LE A] [CanonicallyOrderedAdd A]

/-- When `¬ k ≤ m` (in particular, `m < k` on `ℕ`), the extension of a cochain complex along
`ComplexShape.embeddingUpAdd k` is zero in degree `m`. -/
lemma isZero_extend_embeddingUpAdd_X (K : HomologicalComplex C (ComplexShape.up A))
    {k m : A} (hm : ¬ k ≤ m) :
    IsZero ((K.extend (ComplexShape.embeddingUpAdd k)).X m) :=
  K.isZero_extend_X _ m fun q h ↦
    hm (by rw [← h, ComplexShape.embeddingUpAdd_f]; exact le_add_self)

/-- When `¬ k ≤ m` (in particular, `m < k` on `ℕ`), the extension of a chain complex along
`ComplexShape.embeddingDownAdd k` is zero in degree `m`. -/
lemma isZero_extend_embeddingDownAdd_X (K : HomologicalComplex C (ComplexShape.down A))
    {k m : A} (hm : ¬ k ≤ m) :
    IsZero ((K.extend (ComplexShape.embeddingDownAdd k)).X m) :=
  K.isZero_extend_X _ m fun q h ↦
    hm (by rw [← h, ComplexShape.embeddingDownAdd_f]; exact le_add_self)

end

end HomologicalComplex
