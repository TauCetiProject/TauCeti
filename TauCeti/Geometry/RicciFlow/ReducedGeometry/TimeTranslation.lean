/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
import TauCeti.Geometry.RicciFlow.ReducedGeometry.Rescaling

/-!
# Time translation of reduced distance and action

Translating the metric family and terminal time together preserves admissible square-time
paths and their action values. Reduced distance is unchanged when the admissible time set
is translated as well.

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
  {T d : ℝ} {p q : M}

/-- Translating the metric family and the terminal time preserves admissibility of each
square-time path, without changing its parametrization. -/
theorem isReducedActionPath_comp_add_const_iff {b : ℝ} {α : ℝ → M} :
    IsReducedActionPath I (fun t ↦ g (t + d)) T b p q α ↔
      IsReducedActionPath I g (T + d) b p q α := by
  simpa only [parabolicRescale_one, one_mul, add_sub_cancel_right, Real.sqrt_one, div_one,
    add_comm d] using
    (isReducedActionPath_parabolicRescale_iff (g := g) (T := T + d) (b := b)
      (p := p) (q := q) (α := α) d zero_lt_one)

/-- Translating the metric family and the terminal time leaves the admissible square-time
action values unchanged. -/
theorem reducedActionValues_comp_add_const {b : ℝ} :
    reducedActionValues I (fun t ↦ g (t + d)) T b p q =
      reducedActionValues I g (T + d) b p q := by
  simpa only [parabolicRescale_one, one_mul, add_sub_cancel_right, Real.sqrt_one,
    add_comm d, Set.image_id'] using
    (reducedActionValues_parabolicRescale (g := g) (T := T + d) (b := b) (p := p) (q := q)
      d zero_lt_one)

/-- The substitution `t ↦ t + d` preserves reduced distance when the terminal time and
admissible time set are translated accordingly. -/
theorem reducedDistance_comp_add_const_preimage {S : Set ℝ} {τ : ℝ} :
    reducedDistance I (fun t ↦ g (t + d)) ((fun t ↦ t + d) ⁻¹' S) T p q τ =
      reducedDistance I g S (T + d) p q τ := by
  simpa only [parabolicRescale_one, div_one, one_mul, add_sub_cancel_right, add_comm d] using
    reducedDistance_parabolicRescale (g := g) d (T + d) zero_lt_one S p q τ

end TauCeti.Manifold
