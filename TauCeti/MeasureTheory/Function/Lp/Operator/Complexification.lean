/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
public import TauCeti.LinearAlgebra.LinearPMap.Conj
public import TauCeti.MeasureTheory.Function.Lp.Complexification
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

/-!
# Complexification of partially defined operators on Lebesgue spaces

A partially defined operator `T` on the real space `Lᵖ(μ; ℝ)` has a complexification
`LinearPMap.complexifyL2` on the complexification of `Lᵖ(μ; ℝ)`. The equivalence
`MeasureTheory.Lp.complexificationEquiv`, which sends `f + i g` to the complex function `f + i g`,
transports it to the operator on `Lᵖ(μ; ℂ)` that applies `T` to real and imaginary parts:

`T.complexifyL2.conj (Lp.complexificationEquiv p μ).toLinearEquiv`.

This file describes the graph and the domain of that operator in terms of real and imaginary parts.
For `p = 2` the equivalence is isometric, so the operator on `L²(μ; ℂ)` is self-adjoint exactly when
`T` is.

## Main results

* `LinearPMap.mem_graph_complexifyL2_conj_complexificationEquiv_iff` and
  `LinearPMap.mem_domain_complexifyL2_conj_complexificationEquiv_iff`: the graph and the domain, in
  terms of real and imaginary parts.
* `LinearPMap.isSelfAdjoint_complexifyL2_conj_complexificationEquiv_iff`: for `p = 2`, the operator
  on `L²(μ; ℂ)` is self-adjoint exactly when `T` is.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal

namespace LinearPMap

variable {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}

section Lp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : Lp ℝ p μ →ₗ.[ℝ] Lp ℝ p μ)

/-- A pair `(f, g)` lies on the graph of the complexification of `T`, read on `Lᵖ(μ; ℂ)`, exactly
when `(Re f, Re g)` and `(Im f, Im g)` lie on the graph of `T`. -/
theorem mem_graph_complexifyL2_conj_complexificationEquiv_iff {f g : Lp ℂ p μ} :
    (f, g) ∈ (T.complexifyL2.conj (Lp.complexificationEquiv p μ).toLinearEquiv).graph ↔
      ((RCLike.reCLM (K := ℂ)).compLp f, (RCLike.reCLM (K := ℂ)).compLp g) ∈ T.graph ∧
        ((RCLike.imCLM (K := ℂ)).compLp f, (RCLike.imCLM (K := ℂ)).compLp g) ∈ T.graph := by
  rw [mem_graph_conj_iff]
  simp only [ContinuousLinearEquiv.coe_symm_toLinearEquiv, Lp.complexificationEquiv_symm_apply,
    mem_graph_complexifyL2_iff]

/-- A function `f` lies in the domain of the complexification of `T`, read on `Lᵖ(μ; ℂ)`, exactly
when `Re f` and `Im f` lie in the domain of `T`. -/
theorem mem_domain_complexifyL2_conj_complexificationEquiv_iff {f : Lp ℂ p μ} :
    f ∈ (T.complexifyL2.conj (Lp.complexificationEquiv p μ).toLinearEquiv).domain ↔
      (RCLike.reCLM (K := ℂ)).compLp f ∈ T.domain ∧
        (RCLike.imCLM (K := ℂ)).compLp f ∈ T.domain := by
  rw [mem_conj_domain_iff, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    Lp.complexificationEquiv_symm_apply, mem_complexifyL2_domain]

end Lp

/-- The complexification of an operator `T` on `L²(μ; ℝ)`, read on `L²(μ; ℂ)`, is self-adjoint
exactly when `T` is. -/
@[simp]
theorem isSelfAdjoint_complexifyL2_conj_complexificationEquiv_iff
    (T : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ) :
    IsSelfAdjoint (T.complexifyL2.conj (Lp.complexificationEquiv 2 μ).toLinearEquiv) ↔
      IsSelfAdjoint T := by
  let U : WithLp 2 (Complexification (Lp ℝ 2 μ)) ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
    ⟨(Lp.complexificationEquiv 2 μ).toLinearEquiv, Lp.norm_complexificationEquiv_two⟩
  -- `U` was built from this linear equivalence, so its coercion unfolds to it.
  have hU : U.toContinuousLinearEquiv.toLinearEquiv =
      (Lp.complexificationEquiv 2 μ).toLinearEquiv := rfl
  rw [← hU, isSelfAdjoint_conj_iff, isSelfAdjoint_complexifyL2_iff]

end LinearPMap
