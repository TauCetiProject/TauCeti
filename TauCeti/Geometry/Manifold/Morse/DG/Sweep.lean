/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sweep
public import TauCeti.Geometry.Manifold.Morse.DG.BarraudCornea

/-!
# The sweep of the evaluated trajectories

Let `X` be an adapted pseudo-gradient of a Morse function `f` on a compact manifold `M`, and
evaluate its trajectories into the Moore loops of a space `Y` at `y₀` through a map `θ : M → Y`
sending every critical point to `y₀` (`TauCeti.IsAdaptedPseudoGradient.morseLoopEvaluation`). The
evaluated trajectories from `x` to `y`, read as Moore paths from `y₀`, have a sweep
(`TauCeti.MoorePathFrom.sweep`), a map `I × L(x, y) → Y` sending both ends of the interval to `y₀`.
This file computes it: at `(t, w)` it is `θ` of the point of the Moore path of `w`, parametrized
by the values of `f`, at the fraction `t` of its duration.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.sweep_toMoorePathFrom_comp_morseLoopEvaluation_apply`: the sweep
  of the evaluated trajectories.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold Topology unitInterval

universe u

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  (hX : IsAdaptedPseudoGradient f X)
  (hf : IsMorse 𝓘(ℝ, E) f) {κ : Type u} {c : κ → ℝ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {y₀ : Y} {θ : C(M, Y)}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)

/-- **The sweep of the evaluated trajectories.** At `(t, w)`, the sweep of the Moore loops of the
trajectories from `x` to `y` is `θ` of the point of the Moore path of `w`, parametrized by the
values of `f`, at the fraction `t` of its duration. -/
theorem sweep_toMoorePathFrom_comp_morseLoopEvaluation_apply (x y : criticalPoints 𝓘(ℝ, E) f)
    (t : ULift.{u} (I^(Fin 1)))
    (w : hX.morseBrokenTrajectorySpace c x y) :
    MoorePathFrom.sweep (MooreLoopSpace.toMoorePathFrom.comp
        ((hX.morseLoopEvaluation hf hdense hθ x y).comp
          (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)))) (t, w) =
      θ (hX.morseLevelPath hf (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y))
        ⟨w, morseBrokenTrajectorySpace_subset _ _ w.property⟩
        (unitInterval.toNNReal (t.down 0) * (hX.morseLevelPath hf
          (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x y))
          ⟨w, morseBrokenTrajectorySpace_subset _ _ w.property⟩).length)) := by
  simp [MoorePathFrom.sweep_apply, MooreLoopSpace.toMoorePath_toMoorePathFrom]

end IsAdaptedPseudoGradient

end TauCeti
