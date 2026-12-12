/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Convergence of families of operators from bounds on differences

A family of continuous semilinear maps `T i` tends to `T₀` in operator norm along a filter when
`‖T i - T₀‖ ≤ g i` eventually and `g i → 0` (`ContinuousLinearMap.tendsto_of_norm_sub_le`). Since
`ContinuousAt` and `ContinuousWithinAt` unfold to such limits, this also gives continuity of a
family of operators from a bound on the differences.

This is `squeeze_zero'` and `tendsto_iff_norm_sub_tendsto_zero` for the space of operators. It is
stated with the domain and codomain as variables: applied directly to operators between concrete
function spaces, the generic lemmas must unify the operator-norm topology with the topology of the
continuity goal, which is slow for spaces such as `Lᵖ` spaces or Sobolev spaces of sections.
-/

public section

open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

/-- **Convergence of operators from bounds on differences.** If `‖T i - T₀‖ ≤ g i` eventually
along `l` and `g i → 0`, then `T i → T₀` in operator norm. -/
theorem tendsto_of_norm_sub_le {ι : Type*} {l : Filter ι} {T : ι → E →SL[σ] F}
    {T₀ : E →SL[σ] F} {g : ι → ℝ} (hT : ∀ᶠ i in l, ‖T i - T₀‖ ≤ g i)
    (hg : Tendsto g l (𝓝 0)) : Tendsto T l (𝓝 T₀) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hT hg)

end ContinuousLinearMap
