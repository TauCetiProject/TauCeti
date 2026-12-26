/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification

/-!
# Complexification and the operator `T†T`

Complexification of partially defined real operators commutes with `T ↦ T†T`, with equal domains.

## Main results

* `LinearPMap.complexifyL2_adjointComp`: the complexification of `T†T` is `T_ℂ†T_ℂ`.
-/

public section

open TauCeti WithLp

namespace LinearPMap

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Complexification commutes with `T ↦ T†T`. -/
@[simp]
theorem complexifyL2_adjointComp (T : H →ₗ.[ℝ] G) :
    T.adjointComp.complexifyL2 = T.complexifyL2.adjointComp := by
  refine eq_of_eq_graph (Submodule.ext fun ⟨z, w⟩ ↦ ?_)
  simp only [mem_graph_complexifyL2_iff, mem_graph_adjointComp_iff, adjoint_complexifyL2]
  constructor
  · rintro ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
    exact ⟨toLp 2 ⟨a, b⟩, ⟨ha, hb⟩, ha', hb'⟩
  · rintro ⟨y, ⟨ha, hb⟩, ha', hb'⟩
    exact ⟨⟨_, ha, ha'⟩, _, hb, hb'⟩

end LinearPMap
