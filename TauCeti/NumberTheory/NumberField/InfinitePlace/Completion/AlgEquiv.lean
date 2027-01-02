/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.Topology.Algebra.Algebra.Equiv
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

/-!
# The completion at a complex place as a topological algebra

Let `w` be a complex place of a field `K`. The embedding `K → ℂ` attached to `w` makes `ℂ` a
`K`-algebra, and the completion `w.Completion` is isomorphic to it as a topological `K`-algebra
(`NumberField.InfinitePlace.Completion.complexContinuousAlgEquiv`). The counterpart for real places
is `NumberField.InfinitePlace.Completion.realContinuousAlgEquiv`.

## Main definitions

* `NumberField.InfinitePlace.Completion.complexContinuousAlgEquiv` identifies `ℂ` with the
  completion at a complex place as topological algebras over the ground field.
-/

public section
noncomputable section

namespace NumberField.InfinitePlace.Completion

variable {K : Type*} [Field K] {w : InfinitePlace K} (hw : w.IsComplex)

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
    rw [RingEquiv.symm_apply_eq, he, ringEquivComplexOfIsComplex_apply, algebraMap_apply_eq_coe,
      extensionEmbedding_coe, WithAbs.equiv_apply, WithAbs.ofAbs_toAbs]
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

end NumberField.InfinitePlace.Completion
