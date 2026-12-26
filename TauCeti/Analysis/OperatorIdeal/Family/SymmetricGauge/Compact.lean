/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Density

/-!
# Norm convergence of compressions of compact operators

The supremum gauge induces the operator norm, and compact operators satisfy the hypotheses of the
approximation theorem for symmetric gauges
(`TauCeti.SymmetricGauge.tendsto_opGauge_sub_starProjection_comp_comp`) in it. So the compressions
of a compact operator by orthogonal projections converging strongly to the identity converge to it
in norm. This gives finite-rank approximations of a compact operator that are compressions to
finite-dimensional subspaces.

## Main results

* `IsCompactOperator.tendsto_starProjection_comp_comp`: if orthogonal projections converge
  strongly to the identity, the compressions `P T P'` of a compact operator `T` converge to `T` in
  norm.
-/

public section

open Filter ContinuousLinearMap TauCeti.SymmetricGauge
open scoped NNReal Topology

namespace IsCompactOperator

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Compressions of a compact operator converge in norm.** If the orthogonal projections onto
the closed subspaces `U i` of `E` and `V i` of `F` converge strongly to the identities, then the
compressions `P_{V i} T P_{U i}` of a compact operator `T : E → F` converge to `T` in norm. -/
theorem tendsto_starProjection_comp_comp {ι : Type*} {l : Filter ι} {T : E →L[𝕜] F}
    (hT : IsCompactOperator T) {U : ι → Submodule 𝕜 E} {V : ι → Submodule 𝕜 F}
    [∀ i, (U i).HasOrthogonalProjection] [∀ i, (V i).HasOrthogonalProjection]
    (hU : ∀ x, Tendsto (fun i ↦ (U i).starProjection x) l (𝓝 x))
    (hV : ∀ y, Tendsto (fun i ↦ (V i).starProjection y) l (𝓝 y)) :
    Tendsto (fun i ↦ (V i).starProjection ∘L T ∘L (U i).starProjection) l (𝓝 T) := by
  -- The supremum gauge induces the operator norm. In it, compactness of `T` and of `T†` gives the
  -- two strong-to-norm hypotheses of the gauge approximation theorem.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (supGauge.tendsto_opGauge_sub_starProjection_comp_comp (X := T)
      (fun hA hlim ↦ ?_) (fun hA hlim ↦ ?_) hU hV)).congr fun i ↦ ?_
  · simp_rw [opGauge_supGauge]
    exact (continuous_eNorm.tendsto' 0 0 eNorm_zero).comp
      (tendsto_comp_zero_of_isCompactOperator
        (fun i ↦ by exact_mod_cast hA i) hlim T hT)
  · simp_rw [opGauge_supGauge]
    exact (continuous_eNorm.tendsto' 0 0 eNorm_zero).comp
      (tendsto_comp_zero_of_isCompactOperator
        (fun i ↦ by exact_mod_cast hA i) hlim _ hT.adjoint)
  · simp [opGauge_supGauge, norm_sub_rev]

end IsCompactOperator
