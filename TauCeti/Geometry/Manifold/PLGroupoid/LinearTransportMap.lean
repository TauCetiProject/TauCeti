/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.Map
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph

/-!
# PL maps between a charted space and its linearly transported atlas

Moving an atlas along a continuous linear equivalence of model spaces does not change PL maps: the
identity is PL in both directions between the two atlases
(`TauCeti.isPLMap_id_chartedSpaceComp_linear`, `TauCeti.isPLMap_id_chartedSpaceComp_linear_symm`).
-/

open Function Set
open scoped Manifold

namespace TauCeti

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]

/-- Following all charts by a continuous linear equivalence makes the identity PL
from the original charted space to the transported charted space. -/
public theorem isPLMap_id_chartedSpaceComp_linear (A : E ≃L[ℝ] F) :
    let := A.toHomeomorph.chartedSpaceComp M
    IsPLMap 𝓘(ℝ, E) 𝓘(ℝ, F) (id : M → M) := by
  let := A.toHomeomorph.chartedSpaceComp M
  rw [isPLMap_iff_forall_isPLMapAt]
  intro x
  rw [isPLMapAt_iff]
  refine ⟨continuous_id.continuousAt, ?_⟩
  have hchart := A.toHomeomorph.chartAt_chartedSpaceComp x
  rw [id_eq, hchart]
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
    OpenPartialHomeomorph.coe_trans]
  have ht : (chartAt E x) x ∈ (chartAt E x).target :=
    (chartAt E x).map_source (mem_chart_source E x)
  let S := (chartAt E x).target
  have hread : EqOn ((A.toHomeomorph ∘ chartAt E x) ∘ (chartAt E x).symm) A S := by
    intro y hy
    simp only [comp_apply, (chartAt E x).right_inv hy]
    rfl
  exact ((A.toContinuousLinearMap.toContinuousAffineMap.isPLWithinAt S _).congr hread
    (hread ht)).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((chartAt E x).open_target.mem_nhds ht))

/-- The same identity is PL from the transported charted space to the original charts. -/
public theorem isPLMap_id_chartedSpaceComp_linear_symm (A : E ≃L[ℝ] F) :
    let := A.toHomeomorph.chartedSpaceComp M
    IsPLMap 𝓘(ℝ, F) 𝓘(ℝ, E) (id : M → M) := by
  let := A.toHomeomorph.chartedSpaceComp M
  rw [isPLMap_iff_forall_isPLMapAt]
  intro x
  rw [isPLMapAt_iff]
  refine ⟨continuous_id.continuousAt, ?_⟩
  have hchart := A.toHomeomorph.chartAt_chartedSpaceComp x
  rw [hchart]
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans]
  have ht : (chartAt E x) x ∈ (chartAt E x).target :=
    (chartAt E x).map_source (mem_chart_source E x)
  let S := A.toHomeomorph.symm ⁻¹' (chartAt E x).target
  have hxS : A.toHomeomorph (chartAt E x x) ∈ S := by simp [S, ht]
  have hread : EqOn (chartAt E x ∘ ((chartAt E x).symm ∘ A.toHomeomorph.symm)) A.symm S := by
    intro y hy
    simp only [comp_apply, (chartAt E x).right_inv hy]
    rfl
  exact ((A.symm.toContinuousLinearMap.toContinuousAffineMap.isPLWithinAt S _).congr hread
    (hread hxS)).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (((chartAt E x).open_target.preimage A.toHomeomorph.symm.continuous).mem_nhds hxS))

end TauCeti
