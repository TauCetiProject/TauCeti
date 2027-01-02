/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real

/-!
# Archimedean completions as topological algebras

Let `w` be an infinite place of a field `K`. At a real place the embedding `K → ℝ` attached to `w`
makes `ℝ` a `K`-algebra, and the completion `w.Completion` is isomorphic to it as a topological
`K`-algebra. At a complex place the same holds for `ℂ` and the embedding `K → ℂ`.

## Main definitions

* `NumberField.InfinitePlace.Completion.realContinuousAlgEquiv` identifies `ℝ` with the completion
  at a real place as topological algebras over the ground field.
* `NumberField.InfinitePlace.Completion.complexContinuousAlgEquiv` identifies `ℂ` with the
  completion at a complex place as topological algebras over the ground field.
-/

public section
noncomputable section

namespace NumberField.InfinitePlace.Completion

variable {K : Type*} [Field K]

section RealPlace

variable {w : InfinitePlace K} [Algebra K ℝ] (hw : w.IsReal)
  (he : algebraMap K ℝ = embedding_of_isReal hw)

/-- The isomorphism of topological `K`-algebras from `ℝ` to the completion at a real
place `w` when the algebra map is the embedding attached to `w`. Its inverse is
`extensionEmbeddingOfIsReal hw`. -/
def realContinuousAlgEquiv : ℝ ≃A[K] w.Completion where
  __ := AlgEquiv.ofCommutes (R := K) (ringEquivRealOfIsReal hw).symm fun x ↦ by
    apply (ringEquivRealOfIsReal hw).injective
    rw [RingEquiv.apply_symm_apply, he, ringEquivRealOfIsReal_apply,
      extensionEmbeddingOfIsReal_algebraMap]
  continuous_toFun := (isometryEquivRealOfIsReal hw).symm.continuous
  continuous_invFun := (isometryEquivRealOfIsReal hw).continuous

@[simp]
theorem realContinuousAlgEquiv_apply (x : ℝ) :
    realContinuousAlgEquiv hw he x = ofReal w x := by
  -- Expose the underlying algebra equivalence through the completion's coercions.
  erw [realContinuousAlgEquiv, ContinuousAlgEquiv.coe_mk, AlgEquiv.ofCommutes_apply]
  rw [RingEquiv.symm_apply_eq, ringEquivRealOfIsReal_apply, extensionEmbeddingOfIsReal_ofReal]

@[simp]
theorem realContinuousAlgEquiv_symm_apply (x : w.Completion) :
    (realContinuousAlgEquiv hw he).symm x = extensionEmbeddingOfIsReal hw x := by
  rw [ContinuousAlgEquiv.symm_apply_eq, realContinuousAlgEquiv_apply,
    ofReal_extensionEmbeddingOfIsReal]

end RealPlace

section ComplexPlace

variable {w : InfinitePlace K} (hw : w.IsComplex)

/-- At a complex place, the extension embedding inverts the inverse of the ring isomorphism
`w.Completion ≃+* ℂ`. -/
@[simp]
theorem extensionEmbedding_ringEquivComplexOfIsComplex_symm (z : ℂ) :
    extensionEmbedding w ((ringEquivComplexOfIsComplex hw).symm z) = z := by
  rw [← ringEquivComplexOfIsComplex_apply hw, RingEquiv.apply_symm_apply]

variable [Algebra K ℂ] (he : algebraMap K ℂ = w.embedding)

/-- The isomorphism of topological `K`-algebras from `ℂ` to the completion at a complex
place `w` when the algebra map is the embedding attached to `w`. Its inverse is
`extensionEmbedding w`. -/
def complexContinuousAlgEquiv : ℂ ≃A[K] w.Completion where
  __ := AlgEquiv.ofCommutes (R := K) (ringEquivComplexOfIsComplex hw).symm fun x ↦ by
    rw [RingEquiv.symm_apply_eq, he, ringEquivComplexOfIsComplex_apply,
      extensionEmbedding_algebraMap]
  continuous_toFun := (isometryEquivComplexOfIsComplex hw).symm.continuous
  continuous_invFun := (isometryEquivComplexOfIsComplex hw).continuous

@[simp]
theorem complexContinuousAlgEquiv_apply (z : ℂ) :
    complexContinuousAlgEquiv hw he z = (ringEquivComplexOfIsComplex hw).symm z :=
  (rfl)

@[simp]
theorem complexContinuousAlgEquiv_symm_apply (x : w.Completion) :
    (complexContinuousAlgEquiv hw he).symm x = extensionEmbedding w x := by
  rw [ContinuousAlgEquiv.symm_apply_eq, complexContinuousAlgEquiv_apply, RingEquiv.eq_symm_apply,
    ringEquivComplexOfIsComplex_apply]

end ComplexPlace

end NumberField.InfinitePlace.Completion
