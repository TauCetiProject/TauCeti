/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM

/-!
# The topology of compact convergence is locally convex

For topological vector spaces `E` and `F` with `F` locally convex, the space `E →SL_c[σ] F` of
continuous linear maps with the topology of uniform convergence on compact sets
(`CompactConvergenceCLM`) is locally convex
(`CompactConvergenceCLM.instLocallyConvexSpace`), as `E →SL[σ] F` with the topology of uniform
convergence on bounded sets is (`ContinuousLinearMap.instLocallyConvexSpace`): finite unions of
compact sets are compact, so `UniformConvergenceCLM.locallyConvexSpace` applies.

The space of distributions `𝓓'(Ω, F)` is `𝓓(Ω, ℝ) →L_c[ℝ] F`, so for a locally convex `F` it is
locally convex. This is what the universal property of the topology of test functions
(`TestFunction.continuous_iff_continuous_comp`) asks of the target to test the continuity of a
linear map from test functions to distributions on each space of test functions supported in a
fixed compact set.
-/

public section

open scoped CompactConvergenceCLM

namespace CompactConvergenceCLM

variable {R 𝕜₁ 𝕜₂ E F : Type*} [Semiring R] [PartialOrder R] [NormedField 𝕜₁] [NormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} [AddCommGroup E] [TopologicalSpace E] [Module 𝕜₁ E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜₂ F] [Module R F]
  [ContinuousConstSMul R F] [LocallyConvexSpace R F] [SMulCommClass 𝕜₂ R F]

/-- The topology of compact convergence on continuous linear maps into a locally convex space is
locally convex. -/
instance instLocallyConvexSpace : LocallyConvexSpace R (E →SL_c[σ] F) :=
  UniformConvergenceCLM.locallyConvexSpace R _ ⟨∅, isCompact_empty⟩
    (directedOn_of_sup_mem fun _ _ ↦ IsCompact.union)

end CompactConvergenceCLM
