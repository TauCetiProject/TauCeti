/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Rescale

/-!
# Time translation of reduced volume

Translating the metric family, time domain, and terminal time together leaves
normalized reduced volume unchanged.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {T τ d : ℝ} {p : M}

variable [LindelofSpace M]

/-- The substitution `t ↦ t + d` preserves normalized reduced volume when the terminal
time and admissible time set are translated accordingly. -/
theorem reducedVolume_comp_add_const_preimage :
    reducedVolume I (fun t ↦ g (t + d)) ((fun t ↦ t + d) ⁻¹' S) T p τ =
      reducedVolume I g S (T + d) p τ := by
  simpa only [parabolicRescale_one, div_one, one_mul, add_sub_cancel_right, add_comm d] using
    reducedVolume_parabolicRescale (g := g) d (T + d) zero_lt_one S p τ

end TauCeti.Manifold
