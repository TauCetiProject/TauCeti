/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic

/-!
# Grouping a projection family into finite blocks

Summing the projections over pairwise disjoint finite blocks gives another projection
family. If the blocks cover the index set, the finite sums of ranges are unchanged.
In particular one can group individual Fourier modes into frequency bands before
establishing unconditionality, even when the modes themselves are not unconditional.
-/

public noncomputable section

open Function

namespace TauCeti.ProjectionFamily

variable {ι κ 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] (D : ProjectionFamily ι 𝕜 E) {s : κ → Finset ι}
  (hs : Pairwise (Disjoint on s))

/-- The projections obtained by grouping the components over disjoint finite blocks. -/
def blocks (hs : Pairwise (Disjoint on s)) : ProjectionFamily κ 𝕜 E where
  component i := D.partialSum (s i)
  orthogonal := by
    classical
    refine OrthogonalIdempotents.iff_mul_eq.mpr fun i j ↦ ?_
    apply ContinuousLinearMap.ext
    intro x
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.comp_apply, partialSum_comp]
    split_ifs with h
    · simp [h]
    · simp [Finset.disjoint_iff_inter_eq_empty.mp (hs h)]

/-- A block component is the finite projection on its index set. -/
@[simp]
theorem blocks_component (i : κ) : (D.blocks hs).component i = D.partialSum (s i) := (rfl)

/-- Grouping into finite blocks that cover the indices preserves the algebraic
space of finite sums of components. -/
theorem finiteSumsOfRanges_blocks (hc : ∀ i, ∃ j, i ∈ s j) :
    (D.blocks hs).finiteSumsOfRanges = D.finiteSumsOfRanges := by
  classical
  rw [finiteSumsOfRanges_eq_iSup_range, finiteSumsOfRanges_eq_iSup_range]
  congr 1
  apply le_antisymm
  · refine iSup_le fun j ↦ ?_
    rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, blocks_component, partialSum_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨x, rfl⟩
  · refine iSup_le fun i ↦ ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := hc i
    exact Submodule.mem_iSup_of_mem j ⟨D.component i x, by simp [hj]⟩

end TauCeti.ProjectionFamily
