/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Compact sets of formal derivative tuples

Let `E` and `F` be finite-dimensional normed spaces over a locally compact,
nontrivially normed field `𝕜`. For maps from `E` to `F`,
`TauCeti.isCompact_setOf_multilinear_norm_le_and_apply_zero_mem` gives a single compact
set in the product topology containing their derivative tuples when the values lie in a
fixed closed set and all derivatives through order `r`, including order zero, have a common
norm bound. Every continuous real-valued function on this compact set is bounded.

For instance, requiring a real metric to dominate a fixed positive multiple of a background
inner product is a closed condition on its value that keeps it invertible. The ambient
product contains arbitrary continuous multilinear maps: its components need not be symmetric
or arise from a smooth map.

Public formalization reference:
[PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Let `E` and `F` be finite-dimensional normed spaces over a locally compact,
nontrivially normed field `𝕜`. The tuples `J` of continuous multilinear maps from `E`
to `F` of orders `0` through `r` with every norm at most `B` and value `J 0 0` in the
closed set `S` form a compact set in the product topology. No symmetry is required. -/
theorem isCompact_setOf_multilinear_norm_le_and_apply_zero_mem [LocallyCompactSpace 𝕜]
    {S : Set F} (hS : IsClosed S) (r : ℕ) (B : ℝ) :
    IsCompact {J : (i : Fin (r + 1)) → E [×i.val]→L[𝕜] F | (∀ i, ‖J i‖ ≤ B) ∧ J 0 0 ∈ S} := by
  have hball (i : Fin (r + 1)) :
      IsCompact (Metric.closedBall (0 : E [×i.val]→L[𝕜] F) B) := by
    have := FiniteDimensional.proper 𝕜 (E [×i.val]→L[𝕜] F)
    exact isCompact_closedBall 0 B
  have hzero : Continuous (fun J : (i : Fin (r + 1)) → E [×i.val]→L[𝕜] F ↦ J 0) :=
    continuous_apply 0
  have hbound : IsCompact {J : (i : Fin (r + 1)) → E [×i.val]→L[𝕜] F | ∀ i, ‖J i‖ ≤ B} := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using isCompact_pi_infinite hball
  exact hbound.inter_right (hS.preimage (hzero.eval_const 0))

end TauCeti
