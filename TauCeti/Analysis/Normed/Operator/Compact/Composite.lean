/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compact perturbations of a composite

Let `T' = T + P L J` and `S' = S + J' L' P'` be perturbations of continuous linear maps `T` and `S`
by maps that factor through compact operators `J` and `J'`. Then the composite `S' T'` differs
from `S T` by a compact operator (`ContinuousLinearMap.isCompactOperator_comp_sub_comp`). The model
is a differential operator with a zeroth-order term of low regularity and its formal adjoint, where
`J` and `J'` are compact inclusions of Sobolev spaces given by Rellich's theorem.
-/

public section

namespace ContinuousLinearMap

variable {R : Type*} [Ring R] {X X' Y Y' Y'' Z Z' : Type*} [TopologicalSpace X] [AddCommGroup X]
  [Module R X] [TopologicalSpace X'] [AddCommGroup X'] [Module R X'] [TopologicalSpace Y]
  [AddCommGroup Y] [IsTopologicalAddGroup Y] [Module R Y] [TopologicalSpace Y'] [AddCommGroup Y']
  [Module R Y'] [TopologicalSpace Y''] [AddCommGroup Y''] [Module R Y''] [TopologicalSpace Z]
  [AddCommGroup Z] [IsTopologicalAddGroup Z] [Module R Z] [TopologicalSpace Z'] [AddCommGroup Z']
  [Module R Z']

/-- **Compact perturbations of a composite.** If `T' = T + P L J` and `S' = S + J' L' P'` with `J`
and `J'` compact, then `S' T'` differs from `S T` by a compact operator. -/
theorem isCompactOperator_comp_sub_comp (T : X →L[R] Y) (P : Y' →L[R] Y) (L : X' →L[R] Y')
    {J : X →L[R] X'} (S : Y →L[R] Z) {J' : Z' →L[R] Z} (L' : Y'' →L[R] Z') (P' : Y →L[R] Y'')
    (hJ : IsCompactOperator J) (hJ' : IsCompactOperator J') :
    IsCompactOperator ((S + J' ∘L L' ∘L P') ∘L (T + P ∘L L ∘L J) - S ∘L T) := by
  have heq : (S + J' ∘L L' ∘L P') ∘L (T + P ∘L L ∘L J) - S ∘L T =
      (S ∘L P ∘L L) ∘L J + J' ∘L (L' ∘L P' ∘L (T + P ∘L L ∘L J)) := by
    ext x
    simp [add_comm, add_left_comm]
  rw [heq]
  exact (hJ.clm_comp (S ∘L P ∘L L)).add (hJ'.comp_clm (L' ∘L P' ∘L (T + P ∘L L ∘L J)))

end ContinuousLinearMap
