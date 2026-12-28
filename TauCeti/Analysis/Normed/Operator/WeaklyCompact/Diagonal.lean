/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Bidual
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Diagonal
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.BoundedContinuous
import TauCeti.Analysis.Normed.Operator.RowCompact.Compactoid
import TauCeti.Analysis.Normed.Operator.RowCompact.Diagonal

/-!
# Compact diagonal operators on the space of null families

The second transpose of a diagonal operator on `c₀` acts on `ℓ∞` by the same multiplier.
In particular its value at the constant one recovers the entire diagonal. Gantmacher's
criterion thus forces a weakly compact diagonal to vanish at infinity. Conversely such
a diagonal already gives a compact operator by restriction from `ℓ∞`.
-/

public section

open Filter NormedSpace Set Topology ContinuousLinearMap
open scoped ENNReal ZeroAtInfty BoundedContinuousFunction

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

variable [RCLike 𝕜]

/-- Under the bidual identification, the second transpose is the same diagonal on `ℓ∞`. -/
theorem precomp_precomp_diagonalCLM_bidualEquiv (d : ι →ᵇ 𝕜) (a : lp (fun _ : ι ↦ 𝕜) ∞) :
    precomp 𝕜 (precomp 𝕜 (diagonalCLM d) : StrongDual 𝕜 C₀(ι, 𝕜) →L[𝕜] _)
      (bidualEquiv 𝕜 ι a) = bidualEquiv 𝕜 ι (lp.diagonalCLM (d.toLpInfty 𝕜) a) := by
  apply (bidualEquiv 𝕜 ι).symm.injective
  ext i
  have he : (evalCLM 𝕜 i).comp (diagonalCLM d) = d i • evalCLM 𝕜 i := by
    ext x
    simp [mul_comm]
  simp [he]

/-- For a null diagonal, the second transpose sends the constant one to the canonical
image of the diagonal itself. -/
theorem precomp_precomp_diagonalCLM_bidualEquiv_one (d : C₀(ι, 𝕜)) :
    precomp 𝕜 (precomp 𝕜 (diagonalCLM d.toBCF) : StrongDual 𝕜 C₀(ι, 𝕜) →L[𝕜] _)
      (bidualEquiv 𝕜 ι 1) = inclusionInDoubleDual 𝕜 _ d := by
  apply (bidualEquiv 𝕜 ι).symm.injective
  ext i
  rw [precomp_precomp_diagonalCLM_bidualEquiv]
  simp

/-- Weak compactness of a diagonal operator is equivalent to decay of its entries. -/
theorem isWeaklyCompact_diagonalCLM_iff {d : ι →ᵇ 𝕜} :
    (diagonalCLM d).IsWeaklyCompact ↔ Tendsto d cofinite (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun hd ↦ (isCompactOperator_diagonalCLM hd).isWeaklyCompact⟩
  have hmem := h.range_precomp_precomp_subset (mem_range_self (bidualEquiv 𝕜 ι 1))
  rw [precomp_precomp_diagonalCLM_bidualEquiv, mem_range_inclusionInDoubleDual_iff] at hmem
  simpa using hmem

end ZeroAtInftyContinuousMap
