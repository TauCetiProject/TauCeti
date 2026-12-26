/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compact perturbations of a composite

Let `T + K` and `S + K'` be perturbations of continuous linear maps `T` and `S` by compact operators
`K` and `K'`. Then the composite `(S + K') (T + K)` differs from `S T` by a compact operator
(`ContinuousLinearMap.isCompactOperator_comp_sub_comp`). The model is a differential operator with
a zeroth-order term of low regularity and its formal adjoint, where the zeroth-order terms factor
through compact inclusions of Sobolev spaces given by Rellich's theorem.
-/

public section

namespace ContinuousLinearMap

variable {R : Type*} [Ring R] {X Y Z : Type*} [TopologicalSpace X] [AddCommGroup X] [Module R X]
  [TopologicalSpace Y] [AddCommGroup Y] [ContinuousAdd Y] [Module R Y] [TopologicalSpace Z]
  [AddCommGroup Z] [IsTopologicalAddGroup Z] [Module R Z]

/-- **Compact perturbations of a composite.** If `K` and `K'` are compact, then `(S + K') (T + K)`
differs from `S T` by a compact operator. -/
theorem isCompactOperator_comp_sub_comp (S : Y →L[R] Z) (T : X →L[R] Y) {K : X →L[R] Y}
    {K' : Y →L[R] Z} (hK : IsCompactOperator K) (hK' : IsCompactOperator K') :
    IsCompactOperator ((S + K') ∘L (T + K) - S ∘L T) := by
  have heq : (S + K') ∘L (T + K) - S ∘L T = S ∘L K + K' ∘L (T + K) := by
    ext x
    simp [add_comm, add_left_comm]
  rw [heq]
  exact (hK.clm_comp S).add (hK'.comp_clm (T + K))

end ContinuousLinearMap
