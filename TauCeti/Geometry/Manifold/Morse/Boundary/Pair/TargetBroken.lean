/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Orientation
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Frame
public import TauCeti.LinearAlgebra.Orientation.Breaking
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Crossing

/-!
# Comparison maps of a Morse–Smale pair near a configuration broken at the target

Let `X₀` and `X₁` be pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
manifold, linear in Morse charts `φp` of `f₀` at a critical point `p` and `φb`, `φr` of `f₁` at
critical points `b`, `r`. At a point `w` of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` the comparison map
`C_{pr}(w) : Vp → Vr` (`TauCeti.IsAdaptedPseudoGradient.pairComparison`) reads the unstable frame of
`W^u_{X₀}(p)` through the normal coordinates of `W^s_{X₁}(r)`. Its kernel is the tangent space of
the intersection, which `TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation` orients.

When `ind p = ind r + 1` the intersection is one-dimensional, and its arcs break at the target:
they accumulate on configurations `(y₀, z₀)` of a point `y₀` of `W^u_{X₀}(p) ∩ W^s_{X₁}(b)`, for a
critical point `b` of `f₁` of index `ind p`, and a trajectory of `X₁` from `b` to `r` through `z₀`
(`TauCeti.IsAdaptedPseudoGradient.morseTargetBrokenPairSet`). Comparing the orientation of the
arcs with the sign of such a configuration
(`TauCeti.IsAdaptedPseudoGradient.targetBrokenPairSign`) is what the integral continuation chain
map identity `∂₁ ∘ Φ = Φ ∘ ∂₀` needs (`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Commutation`
reduces it to such signed counts). This file computes the orientation of the arcs near such a
configuration, through the limit of their comparison maps.

* **The comparison maps converge.** Let `wₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(r)` tend to `y₀`, with times
  `Tₙ → ∞` such that `Ψ_{Tₙ} wₙ → z₀` for the flow `Ψ` of `X₁`. Then

  `C_{pr}(wₙ) → B₂ ∘ A`,

  where `A = C_{pb}(y₀) : Vp → Vb` is the comparison map of the point `y₀` and
  `B = (B₁, B₂) = C_{br}(z₀) : Vb → ℝ × Vr` that of the trajectory
  (`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison`)
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_targetBroken`). The unstable frame of
  `W^u_{X₀}(p)` converges at `y₀`, and the normal coordinates of `W^s_{X₁}(r)` near `y₀` converge to
  those of `W^s_{X₁}(b)` followed by `B₂` on the unstable directions of `b`: this is the dual
  λ-lemma for normal coordinates
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_stableNormal_comp_of_broken`), applied to the passage
  of the orbits of `X₁` near `b`.
* **The orientation of the limiting kernel.** When `ind p = ind b` and `ind b = ind r + 1`, under
  the Morse–Smale conditions `A` and `B` are isomorphisms
  (`TauCeti.IsAdaptedPseudoGradient.bijective_pairComparison`,
  `TauCeti.IsAdaptedPseudoGradient.bijective_trajectoryComparison`), so `B₂ ∘ A` is onto with
  kernel the line `A⁻¹ (B⁻¹ (ℝ × 0))`, spanned by the vector `g` with `B (A g) = (1, 0)`: the
  vector `F_b (A g)` of the unstable frame of `b` at `z₀` increases `f₁` and has vanishing normal
  coordinates for `W^s_{X₁}(r)`, so it is tangent to the trajectory through `z₀`, a positive
  multiple of `-X₁ z₀`. Orient this kernel from `op` and `or` as the intersections are oriented,
  subspace first. Then a vector `v` of the kernel is positive exactly when
  `ε(y₀) ε(z₀) df₁ (F_b (A v)) > 0`, where `ε(y₀)` is the sign of the point and `ε(z₀)` that of the
  trajectory
  (`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_targetBroken`):
  the limiting kernel is oriented by `ε(y₀) ε(z₀) g`. The linear algebra is
  `Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff`.
* **The orientation of the arcs.** The orientations of the kernels of convergent surjections, read
  on vectors converging to a basis of the limiting kernel, are eventually that of the limit
  (`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`). So at the points `wₙ`,
  a vector of `Vp` close to `v` spanning the tangent line of the intersection, read through the
  unstable frame, is positive for its orientation exactly when `ε(y₀) ε(z₀) df₁ (F_b (A v)) > 0`
  (`TauCeti.IsAdaptedPseudoGradient.eventually_pairIntersectionOrientation_eq_iff_of_targetBroken`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `tendsto_pairComparison_of_targetBroken`: the comparison maps near a configuration broken at the
  target tend to `snd ∘ C_{br}(z₀) ∘ C_{pb}(y₀)`.
* `tendsto_exp_smul_mvfderiv_comp_flow_comp_unstableFrame_of_targetBroken`: the λ-lemma on frames
  there: rescaled by `e^{-T}`, the derivatives of `g ∘ Ψ_T` along the unstable frame of
  `W^u_{X₀}(p)` tend to `dg_{z₀} ∘ F_b(z₀) ∘ C_{pb}(y₀)`.
* `tendsto_exp_smul_stableNormal_comp_mfderiv_flow_of_targetBroken`: in
  particular, rescaled by `e^{-T}`, the normal coordinates at `Ψ_T wₙ` of the stable manifold of a
  third pseudo-gradient `X₂`, along these frames, tend to the composite `C_{bs}(z₀) ∘ C_{pb}(y₀)`
  of comparison maps.
* `surjective_snd_comp_trajectoryComparison_comp_pairComparison`: for `ind p = ind b = ind r + 1`
  this limit is onto, so its kernel is a line
  (`TauCeti.IsAdaptedPseudoGradient.finrank_ker_of_surjective`).
* `basis_orientation_eq_shortExactLeft_ker_iff_of_targetBroken`: the orientation of that kernel is
  given by the product of the signs of the point and of the trajectory.
* `eventually_pairIntersectionOrientation_eq_iff_of_targetBroken`: so is the orientation of the
  one-dimensional intersection near the configuration.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (orientations of the spaces of trajectories), §2.3
  (orientations of their broken ends) and §4.1 (continuation maps).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapters 4 and 6 (orientations, and invariance of Morse homology by continuation).
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p b r : M}
  {φp : MorseChart E f₀ p} {φb : MorseChart E f₁ b} {φr : MorseChart E f₁ r}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφb : ∀ y ∈ φb.toChart.source,
    φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₁ y)) =
      fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφb hφr

/-! ### The limit of the comparison maps -/

omit hφr in
/-- **The orbits near a configuration broken at the target cross the chart of `b` linearly.** Let
`y₀` be a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(b)` and `z₀` a point of `W^u_{X₁}(b)`. Let
`wₙ ∈ W^u_{X₀}(p)` tend to `y₀`, with `Ψ_{Tₙ} wₙ → z₀` for the flow `Ψ` of `X₁`. There are a time
`a` of linear forward flow of `y₀` and a time `c` of linear backward flow of `z₀` in `φb` such that
the unstable frame of `W^u_{X₀}(p)` at `wₙ`, read through `φb ∘ Ψ_a`, converges to the one at `y₀`,
and eventually the orbit of `wₙ` crosses the chart of `b` along the linear flow between the times
`a` and `Tₙ - c`. These are the hypotheses of the λ-lemmas near `b`. -/
private theorem exists_linearTimes_of_targetBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b) (hz₀ : z₀ ∈ hX₁.flow.unstableSet b)
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwu : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀)) :
    ∃ a ∈ hX₁.linearForwardTimes φb y₀, ∃ c ∈ hX₁.linearBackwardTimes φb z₀,
      Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) (φb.toChart ∘ hX₁.flow a) (w n)).comp
          (hX₀.unstableFrame φp (w n))) l
        (𝓝 ((mvfderiv 𝓘(ℝ, E) (φb.toChart ∘ hX₁.flow a) y₀).comp (hX₀.unstableFrame φp y₀))) ∧
      ∀ᶠ n in l, ∀ t ∈ Icc 0 (T n - a - c),
        φb.coord.symm (φb.linearFlow t (φb.coord (φb.toChart (hX₁.flow a (w n))))) ∈
          φb.toChart.target := by
  obtain ⟨a, ha⟩ := hX₁.exists_eventually_mem_linearForwardTimes hφb hy₀.2
  obtain ⟨c, hc⟩ := hX₁.exists_eventually_mem_linearBackwardTimes hφb hf₁ hz₀
  replace ha := ha.self_of_nhds hy₀.2
  replace hc := hc.self_of_nhds hz₀
  exact ⟨a, ha, c, hc, tendsto_mvfderiv_toChart_comp_flow_comp_unstableFrame hφp hf₀ hy₀.1
    ((hX₁.mem_linearForwardTimes φb).1 ha).1 hw hwu,
    eventually_forall_linearFlow_mem_target_of_broken hφb hf₁ hy₀.2 ha hz₀ hc hw hz⟩

/-- **Comparison maps of a pair near a configuration broken at the target.** Let `y₀` be a point
of `W^u_{X₀}(p) ∩ W^s_{X₁}(b)` and `z₀` a point of `W^u_{X₁}(b) ∩ W^s_{X₁}(r)`, on a trajectory of
`X₁` from `b` to `r`. Let `wₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(r)` tend to `y₀`, and `Tₙ → ∞` with
`Ψ_{Tₙ} wₙ → z₀` for the flow `Ψ` of `X₁`. Then the comparison maps `C_{pr}(wₙ)` tend to

`snd ∘ C_{br}(z₀) ∘ C_{pb}(y₀)`,

the normal coordinates of `W^s_{X₁}(r)` along the unstable frame of `W^u_{X₁}(b)` at `z₀`, after
the comparison map of the point `y₀`. -/
theorem tendsto_pairComparison_of_targetBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀)) :
    Tendsto (fun n ↦ hX₀.pairComparison hX₁ φp φr (w n)) l
      (𝓝 ((ContinuousLinearMap.snd ℝ ℝ _).comp
        ((hX₁.trajectoryComparison φb φr z₀).comp (hX₀.pairComparison hX₁ φp φb y₀)))) := by
  -- The orbits of `wₙ` cross the chart `φb` linearly, and the dual λ-lemma for the normal
  -- coordinates of `W^s_{X₁}(r)` near `b` applies to the unstable frame of `W^u_{X₀}(p)`.
  obtain ⟨a, ha, c, hc, hL, hcross⟩ := exists_linearTimes_of_targetBroken hφp hφb hf₀ hf₁ hy₀
    hz₀.1 hw (hwl.mono fun _ hn ↦ hn.1) hz
  have hlim := tendsto_stableNormal_comp_of_broken hφb hφr ha hc hz₀.2 hw
    (hwl.mono fun _ hn ↦ hn.2) hL hT hcross hz
  have hG : (ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φr z₀).comp (hX₀.pairComparison hX₁ φp φb y₀)) =
      (hX₁.stableNormal φr z₀).comp ((hX₁.unstableFrame φb z₀).comp
        ((hX₁.stableNormal φb y₀).comp (hX₀.unstableFrame φp y₀))) := by
    ext v : 1
    simp
  rw [hG]
  refine hlim.congr fun n ↦ ?_
  ext v : 1
  rw [ContinuousLinearMap.comp_apply, pairComparison_apply]

omit hφr in
/-- **Derivatives along the unstable frame near a configuration broken at the target (the
λ-lemma on frames).** Let `y₀` be a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(b)` and `z₀` a point of
`W^u_{X₁}(b)`. Let `wₙ ∈ W^u_{X₀}(p)` tend to `y₀`, and `Tₙ → ∞` with `Ψ_{Tₙ} wₙ → z₀` for the
flow `Ψ` of `X₁`. Then for every function `g` which is `C¹` at `z₀`, the derivatives of
`g ∘ Ψ_{Tₙ}` at `wₙ` along the unstable frame of `W^u_{X₀}(p)`, rescaled by `e^{-Tₙ}`, tend to

`dg_{z₀} ∘ F_b(z₀) ∘ C_{pb}(y₀)`,

the derivative of `g` along the unstable frame of `W^u_{X₁}(b)` at `z₀`, after the comparison map
of the point `y₀`. -/
theorem tendsto_exp_smul_mvfderiv_comp_flow_comp_unstableFrame_of_targetBroken
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : M → F} {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b) (hz₀ : z₀ ∈ hX₁.flow.unstableSet b)
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 g z₀) {ι : Type*} {l : Filter ι} {w : ι → M}
    {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀)) (hwu : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p)
    (hT : Tendsto T l atTop) (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀)) :
    Tendsto (fun n ↦ Real.exp (-T n) •
        (mvfderiv 𝓘(ℝ, E) (g ∘ hX₁.flow (T n)) (w n)).comp (hX₀.unstableFrame φp (w n))) l
      (𝓝 ((mvfderiv 𝓘(ℝ, E) g z₀).comp
        ((hX₁.unstableFrame φb z₀).comp (hX₀.pairComparison hX₁ φp φb y₀)))) := by
  obtain ⟨a, ha, c, hc, hL, hcross⟩ := exists_linearTimes_of_targetBroken hφp hφb hf₀ hf₁ hy₀
    hz₀ hw hwu hz
  have hC : (hX₁.stableNormal φb y₀).comp (hX₀.unstableFrame φp y₀) =
      hX₀.pairComparison hX₁ φp φb y₀ := by
    ext v : 1
    rw [ContinuousLinearMap.comp_apply, pairComparison_apply]
  rw [← hC]
  exact hX₁.tendsto_exp_smul_mvfderiv_comp_flow_comp hφb ha hc hg hw hL hT hcross hz

omit hφr in
/-- **Comparison maps through a configuration broken at the target.** Let `X₂` be a third
pseudo-gradient, adapted to `f₂` and linear in a Morse chart `φs` at a critical point `s`. Let `y₀`
be a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(b)` and `z₀` a point of `W^u_{X₁}(b) ∩ W^s_{X₂}(s)`. Let
`wₙ ∈ W^u_{X₀}(p)` tend to `y₀`, and `Tₙ → ∞` with `Ψ_{Tₙ} wₙ → z₀` and `Ψ_{Tₙ} wₙ ∈ W^s_{X₂}(s)`
for the flow `Ψ` of `X₁`. Then the normal coordinates of `W^s_{X₂}(s)` at `Ψ_{Tₙ} wₙ`, along the
image under `dΨ_{Tₙ}` of the unstable frame of `W^u_{X₀}(p)` at `wₙ`, rescaled by `e^{-Tₙ}`, tend to

`C_{bs}(z₀) ∘ C_{pb}(y₀)`,

the composite of the comparison maps of the pairs `(X₁, X₂)` at `z₀` and `(X₀, X₁)` at `y₀`. -/
theorem tendsto_exp_smul_stableNormal_comp_mfderiv_flow_of_targetBroken
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {f₂ : M → ℝ}
    {X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {s : M}
    {φs : MorseChart E f₂ s} (hφs : ∀ y ∈ φs.toChart.source,
      φs.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φs.toChart y (X₂ y)) =
        fun i ↦ -(φs.weight i * φs.coord (φs.toChart y) i)) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₂.flow.stableSet s) {ι : Type*} {l : Filter ι}
    {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwu : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀))
    (hzs : ∀ᶠ n in l, hX₁.flow (T n) (w n) ∈ hX₂.flow.stableSet s) :
    Tendsto (fun n ↦ Real.exp (-T n) • (hX₂.stableNormal φs (hX₁.flow (T n) (w n))).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX₁.flow (T n)) (w n)).comp (hX₀.unstableFrame φp (w n)))) l
      (𝓝 ((hX₁.pairComparison hX₂ φb φs z₀).comp (hX₀.pairComparison hX₁ φp φb y₀))) := by
  -- Near `z₀`, the normal coordinates are read off the derivative of `φs ∘ Φ_a`, for the flow `Φ`
  -- of `X₂` and one time `a`; apply the λ-lemma on frames to this function.
  obtain ⟨a, ha⟩ := hX₂.exists_eventually_mem_linearForwardTimes hφs hz₀.2
  have ha₀ := ha.self_of_nhds hz₀.2
  have hlim := tendsto_exp_smul_mvfderiv_comp_flow_comp_unstableFrame_of_targetBroken hφp hφb hf₀
    hf₁ hy₀ hz₀.1 (hX₂.contMDiffAt_one_toChart_comp_flow_of_mem_linearForwardTimes ha₀) hw hwu hT hz
  set N := Real.exp (-a) • LinearMap.toContinuousLinearMap φs.negativeCoord
  have hG : (hX₁.pairComparison hX₂ φb φs z₀).comp (hX₀.pairComparison hX₁ φp φb y₀) =
      N.comp ((mvfderiv 𝓘(ℝ, E) (φs.toChart ∘ hX₂.flow a) z₀).comp
        ((hX₁.unstableFrame φb z₀).comp (hX₀.pairComparison hX₁ φp φb y₀))) := by
    ext v : 1
    rw [ContinuousLinearMap.comp_apply, pairComparison_apply,
      stableNormal_eq_comp_mvfderiv hφs ha₀]
    -- Both sides evaluate the same composite at `v`.
    rfl
  rw [hG]
  refine ((continuous_const.clm_comp continuous_id).continuousAt.tendsto.comp hlim).congr' ?_
  filter_upwards [hz.eventually ha, hzs] with n hn hns
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φs.toChart ∘ hX₂.flow a) (hX₁.flow (T n) (w n)) :=
    (hX₂.contMDiffAt_one_toChart_comp_flow_of_mem_linearForwardTimes (hn hns)).mdifferentiableAt
      one_ne_zero
  have hc := mvfderiv_comp (w n) hd
    ((hX₁.contMDiff_flow_apply (T n)).mdifferentiableAt (by simp))
  ext v : 1
  simp only [Function.comp_apply, id_eq]
  rw [stableNormal_eq_comp_mvfderiv hφs (hn hns), hc]
  -- Both sides evaluate the same composite at `v`, with the factor `e^{-Tₙ}` moved out of `N`; the
  -- tangent spaces are the model space by definition.
  exact map_smul N _ _

/-! ### The orientation of the limiting kernel -/

section Orientation

variable {y₀ z₀ : M}

/-- **The limit at a configuration broken at the target is onto.** For a Morse–Smale `X₁` forming
a Morse–Smale pair with `X₀`, and `ind p = ind b = ind r + 1`, at points `y₀` of
`W^u_{X₀}(p) ∩ W^s_{X₁}(b)` and `z₀` of a trajectory of `X₁` from `b` to `r`, the map
`snd ∘ C_{br}(z₀) ∘ C_{pb}(y₀)` is onto. -/
theorem surjective_snd_comp_trajectoryComparison_comp_pairComparison (h₁ : hX₁.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r) :
    Surjective ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φr z₀).comp (hX₀.pairComparison hX₁ φp φb y₀))) :=
  Prod.snd_surjective.comp ((bijective_trajectoryComparison hφb hφr h₁ hf₁ hbr hz₀).2.comp
    (bijective_pairComparison hφp hφb h hf₀ hpb hy₀).2)

/-- **The orientation at a configuration broken at the target.** Let `X₁` be Morse–Smale, forming
a Morse–Smale pair with `X₀`, and `p`, `b`, `r` critical points with `ind p = ind b` and
`ind b = ind r + 1`, with orientations `op`, `ob`, `or` of their unstable manifolds. Let `y₀` be a
point of `W^u_{X₀}(p) ∩ W^s_{X₁}(b)` and `z₀` a point of a trajectory of `X₁` from `b` to `r`.
Orient the kernel of the limit `G = snd ∘ C_{br}(z₀) ∘ C_{pb}(y₀)` of the comparison maps
(`TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_targetBroken`) from `op` and `or`,
subspace first, as `TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation` orients the
intersections. Then a vector `v` spanning this kernel is positive exactly when
`ε(y₀) ε(z₀) df₁ (F_b (C_{pb}(y₀) v)) > 0`, where `ε(y₀)` is the sign of the point, `ε(z₀)` the
sign of the trajectory, and `F_b` the unstable frame of `W^u_{X₁}(b)` at `z₀`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_targetBroken (h₁ : hX₁.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (e : Basis (Fin 1) ℝ (LinearMap.ker ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φr z₀).comp
        (hX₀.pairComparison hX₁ φp φb y₀))).toLinearMap)) :
    e.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (surjective_snd_comp_trajectoryComparison_comp_pairComparison hφp hφb hφr h₁ h hf₀ hf₁ hpb
          hbr hy₀ hz₀)
        (finrank_ker_of_surjective
          (surjective_snd_comp_trajectoryComparison_comp_pairComparison hφp hφb hφr h₁ h hf₀ hf₁
            hpb hbr hy₀ hz₀) (by omega))
        φr.finrank_negativeWeight_fun
        (Orientation.reindex ℝ _ (finCongr (by omega)) op) or ↔
      0 < (hX₀.pairSign hX₁ φp φb op ob hpb y₀ * hX₁.trajectorySign φb φr ob or hbr z₀ : ℝ) *
        mvfderiv 𝓘(ℝ, E) f₁ z₀
          (hX₁.unstableFrame φb z₀ (hX₀.pairComparison hX₁ φp φb y₀ (e 0))) := by
  have hA := bijective_pairComparison hφp hφb h hf₀ hpb hy₀
  have hB := bijective_trajectoryComparison hφb hφr h₁ hf₁ hbr hz₀
  obtain ⟨u₁, hu₁, h₁'⟩ := exists_pairSign_eq_and_map_eq (op := op) (oq := ob) (hpq := hpb) hA
  obtain ⟨u₂, hu₂, h₂'⟩ := exists_trajectorySign_eq_and_map_eq (op := ob) (oq := or) (hpq := hbr) hB
  -- The composite `C_{br}(z₀) ∘ C_{pb}(y₀)` carries `op`, with the index recast to `1 + ind r`, to
  -- the product of the two signs times the orientation `[ℝ][or]` of `ℝ × Vr`.
  have hC : Orientation.map _ ((LinearEquiv.ofBijective _ hA).trans (LinearEquiv.ofBijective _ hB))
      (Orientation.reindex ℝ _ (finCongr (by omega)) op) =
      Units.map (Int.castRingHom ℝ).toMonoidHom (u₁ * u₂) •
        (Basis.singleton (Fin 1) ℝ).orientation.prod or (finrank_self ℝ)
          φr.finrank_negativeWeight_fun := by
    simp [Orientation.map_trans, Orientation.map_reindex, h₁', Orientation.reindex_units_smul,
      Orientation.map_units_smul, h₂', MorseChart.trajectoryTargetOrientation_def, smul_smul]
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff _
    (fun _ ↦ by simp [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]) _ _ _ _ _
    hC, hu₁, hu₂]
  simp

/-- **The orientation of the intersection near a configuration broken at the target.** Let `X₁` be
Morse–Smale, forming a Morse–Smale pair with `X₀`, and `p`, `b`, `r` critical points with
`ind p = ind b` and `ind b = ind r + 1`, so that `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` is one-dimensional,
oriented by `TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`. Let `y₀` be a point of
`W^u_{X₀}(p) ∩ W^s_{X₁}(b)`, `z₀` a point of a trajectory of `X₁` from `b` to `r`, and
`wₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(r)` points tending to `y₀` with `Ψ_{Tₙ} wₙ → z₀` for times `Tₙ → ∞`
and the flow `Ψ` of `X₁`. Let `vₙ ∈ Vp` tend to a vector `v₀` spanning the kernel of the limit
`snd ∘ C_{br}(z₀) ∘ C_{pb}(y₀)`. Then eventually, whenever `vₙ` spans the tangent line of the
intersection at `wₙ`, read through the unstable frame, it is positive for the orientation of the
intersection exactly when `ε(y₀) ε(z₀) df₁ (F_b (C_{pb}(y₀) v₀)) > 0`, where `ε(y₀)` is the sign of
the point, `ε(z₀)` that of the trajectory and `F_b` the unstable frame of `W^u_{X₁}(b)` at `z₀`. -/
theorem eventually_pairIntersectionOrientation_eq_iff_of_targetBroken (h₁ : hX₁.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (e₀ : Basis (Fin 1) ℝ (LinearMap.ker ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φr z₀).comp
        (hX₀.pairComparison hX₁ φp φb y₀))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀))
    {v : ι → Fin 1 → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v l (𝓝 fun i ↦ (e₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr (w n)))
      (e : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr (w n)).toLinearMap)),
      (∀ i, (e i : {i // φp.weight i < 0} → ℝ) = v n i) →
      (hX₀.pairIntersectionOrientation hX₁ φp φr op or (by omega) (w n) hC = e.orientation ↔
        0 < (hX₀.pairSign hX₁ φp φb op ob hpb y₀ * hX₁.trajectorySign φb φr ob or hbr z₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) f₁ z₀
            (hX₁.unstableFrame φb z₀ (hX₀.pairComparison hX₁ φp φb y₀ (e₀ 0)))) := by
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_targetBroken` computes.
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_pairComparison_of_targetBroken hφp hφb hφr hf₀ hf₁ hy₀ hz₀ hw hwl hT hz)
    (surjective_snd_comp_trajectoryComparison_comp_pairComparison hφp hφb hφr h₁ h hf₀ hf₁ hpb hbr
      hy₀ hz₀) e₀ hv φr.finrank_negativeWeight_fun
    (Orientation.reindex ℝ _ (finCongr (by omega)) op) or] with n hn hC e he
  rw [eq_comm, pairIntersectionOrientation_def]
  exact (hn hC (finrank_ker_pairComparison hC (by omega)) e he).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_targetBroken hφp hφb hφr h₁ h hf₀ hf₁ hpb hbr
      hy₀ hz₀ op ob or e₀)

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
