/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.HomEquiv

/-!
# Lifting morphisms along embeddings with no lower boundary

Let `e : c.Embedding c'` be an embedding of complex shapes, `K` a complex of shape `c'` and `L` a
complex of shape `c`. A morphism `φ : K.restriction e ⟶ L` extends to a morphism
`K ⟶ L.extend e` (`ComplexShape.Embedding.liftExtend`) when it satisfies `e.HasLift φ`, a
condition only on the degrees at the lower boundary of `e`. If `e.IsTruncLE`, for instance for the
embeddings `ComplexShape.embeddingUpIntLE p : n ↦ p - n`, there are no such degrees, so every
morphism lifts.

## Main results

* `ComplexShape.Embedding.hasLift_of_isTruncLE`: along an embedding satisfying `IsTruncLE`, every
  morphism `K.restriction e ⟶ L` satisfies `e.HasLift`.
-/

public section

open CategoryTheory Limits

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : Embedding c c')
  {C : Type*} [Category* C] [HasZeroMorphisms C]
  {K : HomologicalComplex C c'} {L : HomologicalComplex C c}

/-- Along an embedding satisfying `IsTruncLE`, every morphism `K.restriction e ⟶ L` lifts to a
morphism `K ⟶ L.extend e`: the embedding has no lower boundary, where the condition `e.HasLift`
would be checked. -/
lemma hasLift_of_isTruncLE [e.IsTruncLE] (φ : K.restriction e ⟶ L) : e.HasLift φ :=
  fun _ hj ↦ hj.false_of_isTruncLE.elim

end ComplexShape.Embedding
