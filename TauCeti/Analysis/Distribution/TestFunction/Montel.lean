/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Analysis.LocallyConvex.Montel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Distribution.TestFunction.Frechet
import TauCeti.Analysis.Distribution.ContDiffMapSupportedIn
import TauCeti.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth functions supported in a fixed compact set form a Montel space

Let `K` be a compact subset of a real normed space `E` and `F` a finite-dimensional real normed
space. This file proves that the space `𝓓_{K}(E, F)` of smooth functions `E → F` supported in `K`
is a Montel space: every closed von Neumann bounded set is compact
(`ContDiffMapSupportedIn.instMontelSpace`). Equivalently, every bounded set is relatively compact
(`ContDiffMapSupportedIn.isCompact_closure_of_isVonNBounded`).

A set of such functions is bounded exactly when each of their derivatives is bounded uniformly
(`ContDiffMapSupportedIn.isVonNBounded_iff`). For a bounded set, a bound on the derivatives of
order `i + 1` makes the derivatives of order `i` uniformly Lipschitz, so the Arzelà–Ascoli theorem
applies to them. Their supports lie in the compact set `K`, so their supremum norms are attained
on `K`, where Arzelà–Ascoli applies (`IsCompact.totallyBounded_of_equicontinuousOn`). The
topology of `𝓓_{K}(E, F)` is induced by the derivatives of all orders, so a bounded set is
totally bounded, and closed bounded sets are compact since the space is complete.

When `E` is infinite-dimensional, `K` has empty interior, so `𝓓^{n}_{K}(E, F)` is zero
(`ContDiffMapSupportedIn.eq_zero_of_not_finiteDimensional`) and the statements hold trivially.

By Mathlib's `ContinuousLinearEquiv.toCompactConvergenceCLM`, the strong topology on the
continuous linear maps out of `𝓓_{K}(E, F)` is therefore the topology of uniform convergence on
compact sets. Thus estimates for distributions that hold uniformly on compact sets of test
functions also hold uniformly on bounded sets of test functions supported in a fixed compact set.

## Main results

* `ContDiffMapSupportedIn.totallyBounded_of_isVonNBounded`: bounded sets of `𝓓_{K}(E, F)` are
  totally bounded.
* `ContDiffMapSupportedIn.isCompact_closure_of_isVonNBounded`: bounded sets of `𝓓_{K}(E, F)` are
  relatively compact.
* `ContDiffMapSupportedIn.instMontelSpace`: `𝓓_{K}(E, F)` is a Montel space.

## References

* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 34 (Montel spaces, and Proposition 34.4 for spaces of smooth functions).
* L. Schwartz, *Théorie des distributions*, Hermann, 1966, Chapter III, §2.
-/

public section

open Bornology Function Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions NNReal

namespace ContDiffMapSupportedIn

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
  {n : ℕ∞} {K : Compacts E}

variable [FiniteDimensional ℝ F]

/-- **Bounded sets of smooth functions supported in `K` are totally bounded.** The derivatives of
each order of the members of a bounded set are uniformly Lipschitz, being bounded at the next
order, so the Arzelà–Ascoli theorem applies to each of them. -/
theorem totallyBounded_of_isVonNBounded {s : Set 𝓓_{K}(E, F)} (hs : IsVonNBounded 𝕜 s) :
    TotallyBounded s := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · exact (subsingleton_of_forall_eq 0 fun f _ ↦
      eq_zero_of_not_finiteDimensional hE f).finite.totallyBounded
  choose R hR using fun i : ℕ ↦ isVonNBounded_iff.1 hs i (mod_cast le_top)
  -- The derivatives of each order of the members of `s` form a set with compact closure.
  have hc (i : ℕ) : IsCompact (closure (structureMapCLM 𝕜 ⊤ i '' s)) := by
    refine (K.isCompact.totallyBounded_of_equicontinuousOn ?_
      (isCompact_closedBall 0 (R i)) ?_ ?_).closure.isCompact_of_isClosed isClosed_closure
    · rintro _ ⟨f, -, rfl⟩ x hx
      rw [structureMapCLM_top_apply]
      exact f.iteratedFDeriv_zero_on_compl hx
    · rintro _ ⟨f, hf, rfl⟩ x -
      rw [structureMapCLM_top_apply, mem_closedBall_zero_iff]
      exact hR i f hf x
    · refine (LipschitzWith.uniformEquicontinuous _ (R (i + 1)).toNNReal fun g ↦ ?_)
        |>.equicontinuous.equicontinuousOn (K : Set E)
      obtain ⟨_, f, hf, rfl⟩ := g
      rw [structureMapCLM_top_apply]
      refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (f.contDiff.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _)) fun x ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv]
      exact (hR (i + 1) f hf x).trans (Real.le_coe_toNNReal _)
  -- The topology of `𝓓_{K}(E, F)` is induced by the derivatives of all orders.
  have hsub : ContinuousLinearMap.pi (structureMapCLM 𝕜 ⊤) '' s ⊆
      univ.pi fun i ↦ closure (structureMapCLM 𝕜 ⊤ i '' s) := by
    rintro _ ⟨f, hf, rfl⟩ i -
    exact subset_closure ⟨f, hf, rfl⟩
  exact (totallyBounded_image_iff (isUniformEmbedding_pi_structureMapCLM 𝕜).isUniformInducing).1
    ((isCompact_univ_pi hc).totallyBounded.subset hsub)

/-- Bounded sets of smooth functions supported in `K` are relatively compact. -/
theorem isCompact_closure_of_isVonNBounded {s : Set 𝓓_{K}(E, F)} (hs : IsVonNBounded 𝕜 s) :
    IsCompact (closure s) :=
  (totallyBounded_of_isVonNBounded hs).closure.isCompact_of_isClosed isClosed_closure

/-- **`𝓓_{K}(E, F)` is a Montel space**: its closed bounded sets are compact. -/
instance instMontelSpace : MontelSpace 𝕜 𝓓_{K}(E, F) where
  heine_borel _ hsc hs := (totallyBounded_of_isVonNBounded hs).isCompact_of_isClosed hsc

end ContDiffMapSupportedIn
