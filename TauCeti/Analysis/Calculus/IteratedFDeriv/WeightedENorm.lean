/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Continuity of the weighted derivative `|ξ| ^ k ‖D^k m ξ‖`

At a point where `m` is `C^N`, the weighted `k`-th derivative `ξ ↦ ‖ξ‖ₑ ^ k * ‖D^k m ξ‖ₑ`, `k ≤ N`,
is continuous (`ContDiffAt.continuousAt_eNorm_pow_mul_eNorm_iteratedFDeriv`). Such weighted
suprema are the terms of Mihlin-type norms.
-/

public section

open scoped ENNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- At a point where `m` is `C^N`, the weighted derivative `ξ ↦ |ξ| ^ k ‖D^k m ξ‖` is continuous,
for `k ≤ N`. -/
theorem ContDiffAt.continuousAt_eNorm_pow_mul_eNorm_iteratedFDeriv {N : WithTop ℕ∞} {k : ℕ}
    {m : E → F} {ξ : E} (hm : ContDiffAt 𝕜 N m ξ) (hk : k ≤ N) :
    ContinuousAt (fun ξ ↦ ‖ξ‖ₑ ^ k * ‖iteratedFDeriv 𝕜 k m ξ‖ₑ) ξ :=
  ENNReal.Tendsto.mul ((ENNReal.continuous_pow k).comp continuous_eNorm).continuousAt
    (.inr eNorm_ne_top) (hm.continuousAt_iteratedFDeriv hk).eNorm (.inr (by finiteness))
