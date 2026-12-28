/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CommonDomain

/-!
# Forms represented by an adjoint composition

For an injective dense inclusion `j`, a form factoring through a linear map `D` is represented
by the maximal adjoint composition of the partial operator sending `j u` to `D u`
(`ContinuousLinearMap.adjointComp_domainOperator_eq_closedFormOperator`).
-/

public section

open scoped LinearPMap

namespace ContinuousLinearMap

variable {𝕜 V H K : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- A factorization of the form identifies its operator without a coercivity assumption. -/
theorem adjointComp_domainOperator_eq_closedFormOperator (j : V →L[𝕜] H)
    (hj : Function.Injective j) (hd : DenseRange j) {D : V →ₗ[𝕜] K}
    {q : V →L⋆[𝕜] V →L[𝕜] 𝕜} (hD : ∀ u v, q u v = inner 𝕜 (D u) (D v)) :
    (j.toLinearMap.domainOperator D hj).adjointComp = closedFormOperator j hj hd q := by
  apply ContinuousLinearMap.eq_closedFormOperator_of_mem_graph_iff
  intro x f
  simp only [LinearPMap.mem_graph_adjointComp_iff, LinearMap.mem_graph_domainOperator_iff,
    LinearMap.mem_graph_adjoint_domainOperator_iff (ι := j.toLinearMap) hd,
    ContinuousLinearMap.coe_coe, hD]
  constructor
  · rintro ⟨_, ⟨u, rfl, rfl⟩, h⟩
    exact ⟨u, rfl, h⟩
  · rintro ⟨u, rfl, h⟩
    exact ⟨D u, ⟨u, rfl, rfl⟩, h⟩

end ContinuousLinearMap
