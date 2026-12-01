/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Sign
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Frame
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Crossing

/-!
# Comparison maps near a broken trajectory

Let `X` be a pseudo-gradient adapted to a Morse function `f` on a compact manifold, linear in Morse
charts `φp`, `φr`, `φq` at critical points `p`, `r`, `q`. At a point `y` of `W^u(p) ∩ W^s(q)` the
comparison map `C_{pq}(y) : Vp → ℝ × Vq`, `v ↦ (df_y (F_p v), N_q (F_p v))`
(`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison`), reads the unstable frame `F_p` of
`W^u(p)` through the differential of `f` and the normal coordinates `N_q` of `W^s(q)`. Its kernel
is the tangent space of the space of trajectories from `p` to `q`, which the orientations of the
integral Morse complex orient.

This file computes the limit of the comparison maps along trajectories from `p` to `q` converging
to a broken trajectory `(u, v)`, with `u` from `p` to `r` through `y₀` and `v` from `r` to `q`
through `z₀`. Write `A = C_{pr}(y₀)` and `B = (B₁, B₂) = C_{rq}(z₀)`. Then

`C_{pq}(yₙ) → (id × B₂) ∘ A = (df_{y₀} ∘ F_p(y₀), B₂ ∘ N_r(y₀) ∘ F_p(y₀))`

(`TauCeti.IsAdaptedPseudoGradient.tendsto_trajectoryComparison_of_broken`), for points `yₙ` of
`W^u(p) ∩ W^s(q)` tending to `y₀` whose orbits reach points `zₙ` tending to `z₀` at times
`Tₙ → ∞`. Such orbits cross the Morse chart of `r` along its linear flow
(`TauCeti.IsAdaptedPseudoGradient.eventually_forall_linearFlow_mem_target_of_broken`). This is the
convergence used in `TauCeti.LinearAlgebra.Orientation.Breaking`, which computes the orientation of
the kernel of `(id × B₂) ∘ A` from those of the kernels of `A` and `B`: when
`ind p = ind r + 1 = ind q + 2`, the line `ker ((id × B₂) ∘ A)` is oriented by `-ε(u) ε(v)` times
the gluing direction, where `ε(u)` and `ε(v)` are the signs of the two trajectories. It is the
analytic input for comparing the boundary orientation of the compactified space of index-two
trajectories at a broken end with the sign of the broken trajectory, which the integral
`∂ ∘ ∂ = 0` needs.

No rescaling is needed: the second component `N_q ∘ F_p` of `C_{pq}(yₙ)` converges to
`N_q(z₀) ∘ F_r(z₀) ∘ N_r(y₀) ∘ F_p(y₀)` by the λ-lemma for the normal coordinates of `W^s(q)`
(`TauCeti.IsAdaptedPseudoGradient.tendsto_stableNormal_comp_of_broken`), applied to the unstable
frame of `p`, which converges along `W^u(p)`. The first component converges to `df_{y₀} ∘ F_p(y₀)`
by continuity of the frame along `W^u(p)`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.tendsto_trajectoryComparison_of_broken`: the comparison maps
  along trajectories converging to a broken trajectory tend to `(id × B₂) ∘ A`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and the
  boundary of the compactified space of index-two trajectories).
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {p r q : M} {φp : MorseChart E f p}
  {φr : MorseChart E f r} {φq : MorseChart E f q}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφr hφq

/-- **Comparison maps near a broken trajectory.** Let `y₀` be a point of `W^u(p) ∩ W^s(r)`, on a
trajectory from `p` to `r`, with a time `a` of linear forward flow in the Morse chart `φr` of `r`,
and `z₀` a point of `W^u(r) ∩ W^s(q)`, on a trajectory from `r` to `q`, with a time `b` of linear
backward flow in `φr`. Let `yₙ ∈ W^u(p) ∩ W^s(q)` tend to `y₀`, and `Tₙ → ∞` with
`Φ_{Tₙ} yₙ → z₀`. Then the comparison maps `C_{pq}(yₙ)` tend to

`(id × B₂) ∘ C_{pr}(y₀)`,

where `B₂ = N_q(z₀) ∘ F_r(z₀)` is the second component of the comparison map `C_{rq}(z₀)`. -/
theorem tendsto_trajectoryComparison_of_broken (hf : IsMorse 𝓘(ℝ, E) f) {y₀ z₀ : M} {a b : ℝ}
    (hy₀ : y₀ ∈ hX.flow.unstableSet p) (hy₀r : y₀ ∈ hX.flow.stableSet r)
    (ha : a ∈ hX.linearForwardTimes φr y₀) (hz₀r : z₀ ∈ hX.flow.unstableSet r)
    (hb : b ∈ hX.linearBackwardTimes φr z₀) (hz₀ : z₀ ∈ hX.flow.stableSet q)
    {ι : Type*} {l : Filter ι} {y : ι → M} {T : ι → ℝ} (hy : Tendsto y l (𝓝 y₀))
    (hyl : ∀ᶠ n in l, y n ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX.flow (T n) (y n)) l (𝓝 z₀)) :
    Tendsto (fun n ↦ hX.trajectoryComparison φp φq (y n)) l
      (𝓝 (((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
          (hX.trajectoryComparison φp φr y₀))) := by
  -- The first component converges by continuity of the frame along `W^u(p)`, the second by the
  -- λ-lemma for the normal coordinates of `W^s(q)`, applied to the unstable frame of `p`.
  have hyu : Tendsto y l (𝓝[hX.flow.unstableSet p] y₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hy, hyl.mono fun _ h ↦ h.1⟩
  have h₁ : Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) f (y n)).comp (hX.unstableFrame φp (y n))) l
      (𝓝 ((mvfderiv 𝓘(ℝ, E) f y₀).comp (hX.unstableFrame φp y₀))) :=
    (hX.continuousWithinAt_mvfderiv_comp_unstableFrame hφp hf
      (hf.contMDiff.contMDiffAt.of_le (by norm_cast)) hy₀).tendsto.comp hyu
  have h₂ := tendsto_stableNormal_comp_of_broken hφr hφq ha hb hz₀ hy (hyl.mono fun _ h ↦ h.2)
    ((hX.continuousWithinAt_mvfderiv_comp_unstableFrame hφp hf
      ((contMDiffAt_toChart_comp_flow ((hX.mem_linearForwardTimes φr).1 ha).1).of_le
        (by norm_cast)) hy₀).tendsto.comp hyu) hT
    (eventually_forall_linearFlow_mem_target_of_broken hφr hf hy₀r ha hz₀r hb hy hz) hz
  -- Both the comparison maps and the limit are pairings of two components by
  -- `ContinuousLinearMap.prodL`.
  have hlim : ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
          (hX.trajectoryComparison φp φr y₀) =
      ContinuousLinearMap.prodL ℝ ((mvfderiv 𝓘(ℝ, E) f y₀).comp (hX.unstableFrame φp y₀),
        (hX.stableNormal φq z₀).comp ((hX.unstableFrame φr z₀).comp
          ((hX.stableNormal φr y₀).comp (hX.unstableFrame φp y₀)))) := by
    ext v : 1
    simp only [ContinuousLinearMap.prodL_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, trajectoryComparison_apply, ContinuousLinearMap.coe_prodMap',
      Prod.map_apply, ContinuousLinearMap.id_apply]
  rw [trajectoryComparison_eq_prodL, hlim]
  exact (ContinuousLinearMap.prodL ℝ).continuous.continuousAt.tendsto.comp (h₁.prodMk_nhds h₂)

end IsAdaptedPseudoGradient

end TauCeti
