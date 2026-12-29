/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Diagonal
import TauCeti.Analysis.Normed.Lp.BoundedContinuous
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.RowCompact.Compactoid
import TauCeti.Analysis.Normed.Operator.RowCompact.Diagonal
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Compact diagonal operators on the space of null families

Over a locally compact field, a diagonal operator on `c₀` is compact exactly when its
entries vanish at infinity. Necessity follows from row compactness. For sufficiency,
restrict the compact diagonal operator on `ℓ∞` to the closed subspace `c₀`.
-/

public section

open Filter Set Topology
open scoped ENNReal BoundedContinuousFunction

namespace ZeroAtInftyContinuousMap

variable {𝕜 ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]

/-- A diagonal vanishing at infinity gives a compact operator on null families. -/
theorem isCompactOperator_diagonalCLM [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
    {d : ι →ᵇ 𝕜} (hd : Tendsto d cofinite (𝓝 0)) : IsCompactOperator (diagonalCLM d) := by
  let : ProperSpace 𝕜 := .of_locallyCompactSpace 𝕜
  let j := toLpInfty (E := 𝕜) (α := ι) 𝕜
  have ha : Tendsto (fun i ↦ ‖d.toLpInfty 𝕜 i‖) cofinite (𝓝 0) := by
    simpa using hd.norm
  obtain ⟨K, hK, h⟩ := (lp.isCompactOperator_diagonalCLM (p := ∞) _ ha).comp_clm
    j.toContinuousLinearMap
  have he : j ∘ diagonalCLM d =
      lp.diagonalCLM (p := ∞) (d.toLpInfty 𝕜) ∘ j.toContinuousLinearMap := by
    ext x i
    simp [j, mul_comm]
  refine ⟨j ⁻¹' K, j.isometry.isClosedEmbedding.isCompact_preimage hK, ?_⟩
  rw [← preimage_comp, he]
  exact h

/-- Over a locally compact field, a diagonal operator is compact exactly when its entries
vanish at infinity. -/
theorem isCompactOperator_diagonalCLM_iff [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
    {d : ι →ᵇ 𝕜} : IsCompactOperator (diagonalCLM d) ↔ Tendsto d cofinite (𝓝 0) := by
  classical
  exact ⟨fun h ↦ isRowCompact_diagonalCLM_iff.mp h.isRowCompact, isCompactOperator_diagonalCLM⟩

end ZeroAtInftyContinuousMap
