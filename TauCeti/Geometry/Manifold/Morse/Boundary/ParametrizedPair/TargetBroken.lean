/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.Orientation
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Frame
public import TauCeti.LinearAlgebra.Orientation.Breaking
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Crossing

/-!
# Comparison maps of a family of pairs near a configuration broken at the target

Let `X₀` and `X₁` be pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
manifold, linear in Morse charts `φp` of `f₀` at a critical point `p` and `φb`, `φr` of `f₁` at
critical points `b`, `r`, and let `Φ : ℝ → M → M` be a family of maps with `(λ, y) ↦ Φ λ y` of
class `C¹`. At a point `z = (λ, y)` with `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(r)`, the
comparison map `C_{pr}(z) : ℝ × Vp → Vr`
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairComparison`) reads a parameter velocity and the
unstable frame of `W^u_{X₀}(p)` through the derivative of the family and the normal coordinates of
`W^s_{X₁}(r)`. Its kernel is the tangent space of the parametrized intersection, which
`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation` orients.

When `ind p = ind r` the parametrized intersection is one-dimensional, and its arcs break at the
target: they accumulate on configurations `(z₀, x₀)` of a point `z₀` of the rigid parametrized
intersection from `p` to a critical point `b` of `f₁` with `ind b = ind p + 1`, and a trajectory
of `X₁` from `b` to `r` through `x₀`. For the transition maps of a family of continuations these
are the configurations counted by `∂₁ ∘ K` in the digon identity, with the signs
`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign` of the point and
`TauCeti.IsAdaptedPseudoGradient.trajectorySign` of the trajectory. This file computes the
orientation of the arcs near such a configuration, through the limit of their comparison maps.

* **The comparison maps converge.** Let `wₙ` be points of the parametrized intersection from `p` to
  `r` tending to `z₀`, with times `Tₙ → ∞` such that `Ψ_{Tₙ} (Φ wₙ) → x₀` for the flow `Ψ` of
  `X₁`. Then

  `C_{pr}(wₙ) → B₂ ∘ A`,

  where `A = C_{pb}(z₀) : ℝ × Vp → Vb` is the comparison map of the point `z₀` and
  `B = (B₁, B₂) = C_{br}(x₀) : Vb → ℝ × Vr` that of the trajectory
  (`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison`)
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_parametrizedPairComparison_of_targetBroken`). The
  derivatives of the family on the parameter direction and the unstable frame converge at `z₀`
  (`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_mvfderiv_comp_prodMap_unstableFrame`), and
  the normal coordinates of `W^s_{X₁}(r)` near `Φ z₀` converge to those of `W^s_{X₁}(b)` followed by
  `B₂` on the unstable directions of `b`: this is the dual λ-lemma for normal coordinates
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_stableNormal_comp_of_broken`), applied to the passage
  of the orbits of `X₁` near `b`.
* **Derivatives along the frames.** The same passage near `b` stretches the derivatives of a
  function `g ∘ Ψ_{Tₙ} ∘ Φ` at `wₙ`, on the parameter velocity and the unstable frame, by `e^{Tₙ}`:
  rescaled by `e^{-Tₙ}` they tend to `dg_{x₀} ∘ F_b(x₀) ∘ A`, by the λ-lemma on frames
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_mvfderiv_comp_flow_comp`). This reads the
  orientation of the arcs through the flow of `X₁`
  (`TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.Direction`).
* **The orientation of the limiting kernel.** When `ind b = ind p + 1` and `ind b = ind r + 1`,
  under the Morse–Smale conditions `A` and `B` are isomorphisms
  (`TauCeti.IsAdaptedPseudoGradient.bijective_parametrizedPairComparison`,
  `TauCeti.IsAdaptedPseudoGradient.bijective_trajectoryComparison`), so `B₂ ∘ A` is onto with
  kernel the line `A⁻¹ (B⁻¹ (ℝ × 0))`, spanned by the vector `g` with `B (A g) = (1, 0)`: the vector
  `F_b (A g)` of the unstable frame of `b` at `x₀` increases `f₁` and has vanishing normal
  coordinates for `W^s_{X₁}(r)`, so it is tangent to the trajectory through `x₀`. Orient this
  kernel from `[ℝ][op]` and `or` as the parametrized intersections are oriented, subspace first.
  Then a vector `v` of the kernel is positive exactly when `ε(z₀) ε(x₀) df₁ (F_b (A v)) > 0`,
  where `ε(z₀)` is the sign of the point and `ε(x₀)` that of the trajectory
  (`basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedTargetBroken`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`). The linear algebra is
  `Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff`, applied to `B ∘ A`.
* **The orientation of the arcs.** The orientations of the kernels of convergent surjections, read
  on vectors converging to a basis of the limiting kernel, are eventually that of the limit
  (`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`). So at the points `wₙ`,
  a vector of `ℝ × Vp` close to `v` spanning the tangent line of the parametrized intersection is
  positive for its orientation exactly when `ε(z₀) ε(x₀) df₁ (F_b (A v)) > 0`
  (`eventually_parametrizedPairIntersectionOrientation_eq_iff_of_targetBroken`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `tendsto_parametrizedPairComparison_of_targetBroken`: the comparison maps near a configuration
  broken at the target tend to `snd ∘ C_{br}(x₀) ∘ C_{pb}(z₀)`.
* `tendsto_exp_smul_mvfderiv_comp_flow_comp_prodMap_unstableFrame_of_targetBroken`: the λ-lemma on
  frames near `b`: rescaled by `e^{-Tₙ}`, the derivatives of `g ∘ Ψ_{Tₙ} ∘ Φ` on the parameter
  velocity and the unstable frame tend to `dg_{x₀} ∘ F_b(x₀) ∘ C_{pb}(z₀)`.
* `surjective_snd_comp_trajectoryComparison_comp_parametrizedPairComparison`: for
  `ind b = ind p + 1 = ind r + 1` this limit is onto, so its kernel is a line.
* `basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedTargetBroken`: the orientation of
  that kernel is given by the product of the signs of the point and of the trajectory.
* `eventually_parametrizedPairIntersectionOrientation_eq_iff_of_targetBroken`: so is the
  orientation of the one-dimensional parametrized intersection near the configuration.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (orientations of the spaces of trajectories), §2.3
  (orientations of their broken ends) and §4.2 (homotopic continuations give chain homotopic
  continuation maps).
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
  {φp : MorseChart E f₀ p} {φb : MorseChart E f₁ b} {φr : MorseChart E f₁ r} {Φ : ℝ → M → M}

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
/-- **The orbits near a configuration broken at the target of a family cross the chart of `b`
linearly.** Let `z₀` be a pair with `z₀.2 ∈ W^u_{X₀}(p)` and `Φ z₀ ∈ W^s_{X₁}(b)`, and `x₀` a point
of `W^u_{X₁}(b)`. Let `wₙ` be pairs with `wₙ.2 ∈ W^u_{X₀}(p)` tending to `z₀`, with
`Ψ_{Tₙ} (Φ wₙ) → x₀` for the flow `Ψ` of `X₁`. There are a time `a` of linear forward flow of
`Φ z₀` and a time `c` of linear backward flow of `x₀` in `φb` such that the derivative of the family
on the parameter velocity and the unstable frame of `W^u_{X₀}(p)` at `wₙ`, read through
`φb ∘ Ψ_a`, converges to the one at `z₀`, and eventually the orbit of `Φ wₙ` crosses the chart of
`b` along the linear flow between the times `a` and `Tₙ - c`. These are the hypotheses of the
λ-lemmas near `b`. -/
private theorem exists_linearTimes_of_parametrizedTargetBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    {z₀ : ℝ × M} {x₀ : M}
    (hz₀ : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b)
    (hx₀ : x₀ ∈ hX₁.flow.unstableSet b) {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ}
    (hw : Tendsto w l (𝓝 z₀)) (hwu : ∀ᶠ n in l, (w n).2 ∈ hX₀.flow.unstableSet p)
    (hx : Tendsto (fun n ↦ hX₁.flow (T n) (Φ (w n).1 (w n).2)) l (𝓝 x₀)) :
    ∃ a ∈ hX₁.linearForwardTimes φb (Φ z₀.1 z₀.2), ∃ c ∈ hX₁.linearBackwardTimes φb x₀,
      Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) (φb.toChart ∘ hX₁.flow a) (Φ (w n).1 (w n).2)).comp
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) (w n)).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (w n).2)))) l
        (𝓝 ((mvfderiv 𝓘(ℝ, E) (φb.toChart ∘ hX₁.flow a) (Φ z₀.1 z₀.2)).comp
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z₀).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z₀.2))))) ∧
      ∀ᶠ n in l, ∀ t ∈ Icc 0 (T n - a - c),
        φb.coord.symm (φb.linearFlow t (φb.coord (φb.toChart (hX₁.flow a (Φ (w n).1 (w n).2))))) ∈
          φb.toChart.target := by
  obtain ⟨a, ha⟩ := hX₁.exists_eventually_mem_linearForwardTimes hφb hz₀.2
  obtain ⟨c, hc⟩ := hX₁.exists_eventually_mem_linearBackwardTimes hφb hf₁ hx₀
  replace ha := ha.self_of_nhds hz₀.2
  replace hc := hc.self_of_nhds hx₀
  have hy : Tendsto (fun n ↦ Φ (w n).1 (w n).2) l (𝓝 (Φ z₀.1 z₀.2)) :=
    (hΦ.continuous.tendsto z₀).comp hw
  have hga := eventually_flow_mem_source_of_mem_linearForwardTimes ha
  have hG : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1
      ((φb.toChart ∘ hX₁.flow a) ∘ uncurry Φ) z₀ :=
    (hX₁.contMDiffAt_one_toChart_comp_flow_of_mem_linearForwardTimes ha).comp z₀ (hΦ z₀)
  have hL := ((continuousWithinAt_mvfderiv_comp_prodMap_unstableFrame hφp hf₀ hG
    hz₀.1.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hw, hwu⟩))
  -- The chain rule for `(φb ∘ Ψ_a) ∘ Φ` near `z₀`, where `Φ` lands in the source of the chart.
  have hchain : ∀ᶠ n in 𝓝 z₀, (mvfderiv 𝓘(ℝ, E) (φb.toChart ∘ hX₁.flow a) (Φ n.1 n.2)).comp
      ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) n).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp n.2))) =
      (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) ((φb.toChart ∘ hX₁.flow a) ∘ uncurry Φ) n).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp n.2)) := by
    filter_upwards [hΦ.continuous.continuousAt.eventually hga] with n hn
    refine ContinuousLinearMap.ext fun v ↦ ?_
    exact (mvfderiv_comp_apply n ((hX₁.contMDiffAt_one_toChart_comp_flow hn).mdifferentiableAt
      one_ne_zero) ((hΦ n).mdifferentiableAt one_ne_zero) _).symm
  rw [← hchain.self_of_nhds] at hL
  exact ⟨a, ha, c, hc, hL.congr' ((hw.eventually hchain).mono fun n hn ↦ hn.symm),
    eventually_forall_linearFlow_mem_target_of_broken hφb hf₁ hz₀.2 ha hx₀ hc hy hx⟩

/-- **Comparison maps of a family of pairs near a configuration broken at the target.** Let `z₀`
be a pair with `z₀.2 ∈ W^u_{X₀}(p)` and `Φ z₀ ∈ W^s_{X₁}(b)`, and `x₀` a point of
`W^u_{X₁}(b) ∩ W^s_{X₁}(r)`, on a trajectory of `X₁` from `b` to `r`. Let `wₙ` be pairs with
`wₙ.2 ∈ W^u_{X₀}(p)` and `Φ wₙ ∈ W^s_{X₁}(r)` tending to `z₀`, and `Tₙ → ∞` with
`Ψ_{Tₙ} (Φ wₙ) → x₀` for the flow `Ψ` of `X₁`. Then the comparison maps `C_{pr}(wₙ)` tend to

`snd ∘ C_{br}(x₀) ∘ C_{pb}(z₀)`,

the normal coordinates of `W^s_{X₁}(r)` along the unstable frame of `W^u_{X₁}(b)` at `x₀`, after
the comparison map of the point `z₀`. -/
theorem tendsto_parametrizedPairComparison_of_targetBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    {z₀ : ℝ × M} {x₀ : M}
    (hz₀ : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b)
    (hx₀ : x₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l,
      w n ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r)
    (hT : Tendsto T l atTop) (hx : Tendsto (fun n ↦ hX₁.flow (T n) (Φ (w n).1 (w n).2)) l (𝓝 x₀)) :
    Tendsto (fun n ↦ hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)) l
      (𝓝 ((ContinuousLinearMap.snd ℝ ℝ _).comp ((hX₁.trajectoryComparison φb φr x₀).comp
        (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀)))) := by
  -- The orbits of `Φ wₙ` cross the chart `φb` linearly, and the dual λ-lemma for the normal
  -- coordinates of `W^s_{X₁}(r)` near `b` applies to the derivatives of the family on the
  -- parameter velocity and the unstable frame of `W^u_{X₀}(p)`.
  obtain ⟨a, ha, c, hc, hL, hcross⟩ := exists_linearTimes_of_parametrizedTargetBroken hφp hφb hf₀
    hf₁ hΦ hz₀ hx₀.1 hw (hwl.mono fun _ hn ↦ hn.1.2) hx
  have hlim := tendsto_stableNormal_comp_of_broken hφb hφr ha hc hx₀.2
    ((hΦ.continuous.tendsto z₀).comp hw) (hwl.mono fun _ hn ↦ hn.2) hL hT hcross hx
  have hG' : (ContinuousLinearMap.snd ℝ ℝ _).comp ((hX₁.trajectoryComparison φb φr x₀).comp
      (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀)) =
      (hX₁.stableNormal φr x₀).comp ((hX₁.unstableFrame φb x₀).comp
        ((hX₁.stableNormal φb (Φ z₀.1 z₀.2)).comp
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z₀).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z₀.2))))) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', trajectoryComparison_apply, parametrizedPairComparison_apply]
    rfl
  rw [hG']
  refine hlim.congr fun n ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [parametrizedPairComparison_apply]
  rfl

omit hφr in
/-- **Derivatives along the unstable frame near a configuration broken at the target of a family
(the λ-lemma on frames).** Let `z₀` be a pair with `z₀.2 ∈ W^u_{X₀}(p)` and `Φ z₀ ∈ W^s_{X₁}(b)`,
and `x₀` a point of `W^u_{X₁}(b)`. Let `wₙ` be pairs with `wₙ.2 ∈ W^u_{X₀}(p)` tending to `z₀`, and
`Tₙ → ∞` with `Ψ_{Tₙ} (Φ wₙ) → x₀` for the flow `Ψ` of `X₁`. Then for every function `g` which is
`C¹` at `x₀`, the derivatives of `(λ, y) ↦ g (Ψ_{Tₙ} (Φ λ y))` at `wₙ` on the parameter velocity and
the unstable frame of `W^u_{X₀}(p)`, rescaled by `e^{-Tₙ}`, tend to

`dg_{x₀} ∘ F_b(x₀) ∘ C_{pb}(z₀)`,

the derivative of `g` along the unstable frame of `W^u_{X₁}(b)` at `x₀`, after the comparison map
of the point `z₀`. -/
theorem tendsto_exp_smul_mvfderiv_comp_flow_comp_prodMap_unstableFrame_of_targetBroken
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M → F} {z₀ : ℝ × M} {x₀ : M}
    (hz₀ : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b)
    (hx₀ : x₀ ∈ hX₁.flow.unstableSet b) (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 g x₀)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwu : ∀ᶠ n in l, (w n).2 ∈ hX₀.flow.unstableSet p) (hT : Tendsto T l atTop)
    (hx : Tendsto (fun n ↦ hX₁.flow (T n) (Φ (w n).1 (w n).2)) l (𝓝 x₀)) :
    Tendsto (fun n ↦ Real.exp (-T n) •
        (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (g ∘ hX₁.flow (T n) ∘ uncurry Φ) (w n)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (w n).2))) l
      (𝓝 ((mvfderiv 𝓘(ℝ, E) g x₀).comp
        ((hX₁.unstableFrame φb x₀).comp (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀)))) := by
  obtain ⟨a, ha, c, hc, hL, hcross⟩ := exists_linearTimes_of_parametrizedTargetBroken hφp hφb hf₀
    hf₁ hΦ hz₀ hx₀ hw hwu hx
  have hlim := hX₁.tendsto_exp_smul_mvfderiv_comp_flow_comp hφb ha hc hg
    ((hΦ.continuous.tendsto z₀).comp hw) hL hT hcross hx
  have hC : (hX₁.stableNormal φb (Φ z₀.1 z₀.2)).comp
      ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z₀).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp z₀.2))) =
      hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀ :=
    ContinuousLinearMap.ext fun v ↦ (parametrizedPairComparison_apply _ _ _ _ _ _ v).symm
  rw [← hC]
  -- By the chain rule through `Φ`, the derivatives of `g ∘ Ψ_{Tₙ} ∘ Φ` are those of `g ∘ Ψ_{Tₙ}`
  -- at `Φ wₙ`, once `g` is differentiable at `Ψ_{Tₙ} (Φ wₙ)`, near `x₀`.
  have hgd : ∀ᶠ y in 𝓝 x₀, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) g y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg).mono fun _ h ↦
      h.mdifferentiableAt one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [hx.eventually hgd] with n hn
  rw [← Function.comp_assoc, mvfderiv_comp (w n) (MDifferentiableAt.comp _ hn
    ((hX₁.contMDiff_flow_apply (T n)).mdifferentiable (by simp) _))
    ((hΦ (w n)).mdifferentiableAt one_ne_zero)]
  -- `(uncurry Φ ∘ w) n` is `uncurry Φ (w n)`, and composition of continuous linear maps is
  -- associative by definition.
  rfl

/-! ### The orientation of the limiting kernel -/

section Orientation

variable {z₀ : ℝ × M} {x₀ : M}

/-- **The limit at a configuration broken at the target of a family is onto.** For a Morse–Smale
`X₁` and a Morse–Smale family, and `ind b = ind p + 1 = ind r + 1`, at points `z₀` of the
parametrized intersection from `p` to `b` and `x₀` of a trajectory of `X₁` from `b` to `r`, the
map `snd ∘ C_{br}(x₀) ∘ C_{pb}(z₀)` is onto. -/
theorem surjective_snd_comp_trajectoryComparison_comp_parametrizedPairComparison
    (h₁ : hX₁.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ p b)
    (hx₀ : x₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r) :
    Surjective ((ContinuousLinearMap.snd ℝ ℝ _).comp ((hX₁.trajectoryComparison φb φr x₀).comp
      (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀))) :=
  Prod.snd_surjective.comp ((bijective_trajectoryComparison hφb hφr h₁ hf₁ hbr hx₀).2.comp
    (surjective_parametrizedPairComparison hφp hφb h hf₀ hz₀))

/-- **The orientation at a configuration broken at the target of a family.** Let `X₁` be
Morse–Smale, the family Morse–Smale, and `p`, `b`, `r` critical points with `ind b = ind p + 1` and
`ind b = ind r + 1`, with orientations `op`, `ob`, `or` of their unstable manifolds. Let `z₀` be a
point of the rigid parametrized intersection from `p` to `b` and `x₀` a point of a trajectory of
`X₁` from `b` to `r`. Orient the kernel of the limit `G = snd ∘ C_{br}(x₀) ∘ C_{pb}(z₀)` of the
comparison maps
(`TauCeti.IsAdaptedPseudoGradient.tendsto_parametrizedPairComparison_of_targetBroken`) from
`[ℝ][op]` and `or`, subspace first, as
`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation` orients the parametrized
intersections. Then a vector `v` spanning this kernel is positive exactly when
`ε(z₀) ε(x₀) df₁ (F_b (C_{pb}(z₀) v)) > 0`, where `ε(z₀)` is the sign of the point, `ε(x₀)` the
sign of the trajectory, and `F_b` the unstable frame of `W^u_{X₁}(b)` at `x₀`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedTargetBroken
    (h₁ : hX₁.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ p b)
    (hx₀ : x₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (e : Basis (Fin 1) ℝ (LinearMap.ker ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φr x₀).comp
        (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀))).toLinearMap)) :
    e.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (surjective_snd_comp_trajectoryComparison_comp_parametrizedPairComparison hφp hφb hφr h₁ h
          hf₀ hf₁ hbr hz₀ hx₀)
        (finrank_ker_prod_of_surjective
          (surjective_snd_comp_trajectoryComparison_comp_parametrizedPairComparison hφp hφb hφr h₁
            h hf₀ hf₁ hbr hz₀ hx₀) (by omega))
        φr.finrank_negativeWeight_fun
        (Orientation.reindex ℝ _ (finCongr (by omega))
          ((Basis.singleton (Fin 1) ℝ).orientation.prod op (finrank_self ℝ)
            φp.finrank_negativeWeight_fun)) or ↔
      0 < (hX₀.parametrizedPairSign hX₁ φp φb Φ op ob hpb z₀ *
          hX₁.trajectorySign φb φr ob or hbr x₀ : ℝ) *
        mvfderiv 𝓘(ℝ, E) f₁ x₀
          (hX₁.unstableFrame φb x₀ (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀ (e 0))) := by
  have hA := bijective_parametrizedPairComparison hφp hφb h hf₀ hpb hz₀
  have hB := bijective_trajectoryComparison hφb hφr h₁ hf₁ hbr hx₀
  obtain ⟨u₁, hu₁, h₁'⟩ := exists_parametrizedPairSign_eq_and_map_eq (op := op) (oq := ob)
    (hpq := hpb) hA
  obtain ⟨u₂, hu₂, h₂'⟩ := exists_trajectorySign_eq_and_map_eq (op := ob) (oq := or) (hpq := hbr) hB
  -- The composite `C_{br}(x₀) ∘ C_{pb}(z₀)` carries `[ℝ][op]`, with the index recast to
  -- `1 + ind r`, to the product of the two signs times the orientation `[ℝ][or]` of `ℝ × Vr`.
  have hC : Orientation.map _ ((LinearEquiv.ofBijective _ hA).trans (LinearEquiv.ofBijective _ hB))
      (Orientation.reindex ℝ _ (finCongr (by omega))
        ((Basis.singleton (Fin 1) ℝ).orientation.prod op (finrank_self ℝ)
          φp.finrank_negativeWeight_fun)) =
      Units.map (Int.castRingHom ℝ).toMonoidHom (u₁ * u₂) •
        (Basis.singleton (Fin 1) ℝ).orientation.prod or (finrank_self ℝ)
          φr.finrank_negativeWeight_fun := by
    simp [Orientation.map_trans, Orientation.map_reindex, h₁', Orientation.reindex_units_smul,
      Orientation.map_units_smul, h₂', MorseChart.trajectoryTargetOrientation_def, smul_smul]
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff _
    (fun _ ↦ by simp [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]) _ _ _ _ _
    hC, hu₁, hu₂]
  simp

/-- **The orientation of the parametrized intersection near a configuration broken at the
target.** Let `X₁` be Morse–Smale, the family Morse–Smale, and `p`, `b`, `r` critical points with
`ind b = ind p + 1` and `ind b = ind r + 1`, so that the parametrized intersection from `p` to `r`
is one-dimensional, oriented by
`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`. Let `z₀` be a point of
the rigid parametrized intersection from `p` to `b`, `x₀` a point of a trajectory of `X₁` from `b`
to `r`, and `wₙ` pairs with `wₙ.2 ∈ W^u_{X₀}(p)` and `Φ wₙ ∈ W^s_{X₁}(r)` tending to `z₀`, with
`Ψ_{Tₙ} (Φ wₙ) → x₀` for times `Tₙ → ∞` and the flow `Ψ` of `X₁`. Let `vₙ ∈ ℝ × Vp` tend to a
vector `v₀` spanning the kernel of the limit `snd ∘ C_{br}(x₀) ∘ C_{pb}(z₀)`. Then eventually,
whenever `vₙ` spans the tangent line of the parametrized intersection at `wₙ`, it is positive for
its orientation exactly when `ε(z₀) ε(x₀) df₁ (F_b (C_{pb}(z₀) v₀)) > 0`, where `ε(z₀)` is the sign
of the point, `ε(x₀)` that of the trajectory and `F_b` the unstable frame of `W^u_{X₁}(b)` at
`x₀`. -/
theorem eventually_parametrizedPairIntersectionOrientation_eq_iff_of_targetBroken
    (h₁ : hX₁.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ p b)
    (hx₀ : x₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (e₀ : Basis (Fin 1) ℝ (LinearMap.ker ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φr x₀).comp
        (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l,
      w n ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r)
    (hT : Tendsto T l atTop) (hx : Tendsto (fun n ↦ hX₁.flow (T n) (Φ (w n).1 (w n).2)) l (𝓝 x₀))
    {v : ι → Fin 1 → ℝ × ({i // φp.weight i < 0} → ℝ)}
    (hv : Tendsto v l (𝓝 fun i ↦ (e₀ i : ℝ × ({i // φp.weight i < 0} → ℝ)))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)))
      (e : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)).toLinearMap)),
      (∀ i, (e i : ℝ × ({i // φp.weight i < 0} → ℝ)) = v n i) →
      (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φr Φ op or (by omega) (w n) hC =
          e.orientation ↔
        0 < (hX₀.parametrizedPairSign hX₁ φp φb Φ op ob hpb z₀ *
            hX₁.trajectorySign φb φr ob or hbr x₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) f₁ x₀
            (hX₁.unstableFrame φb x₀ (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀ (e₀ 0)))) := by
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedTargetBroken` computes.
  have hz₀' : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b := by
    obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz₀
    exact ⟨⟨mem_univ _, hzu⟩, hzs⟩
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_parametrizedPairComparison_of_targetBroken hφp hφb hφr hf₀ hf₁ hΦ hz₀' hx₀ hw hwl hT
      hx)
    (surjective_snd_comp_trajectoryComparison_comp_parametrizedPairComparison hφp hφb hφr h₁ h hf₀
      hf₁ hbr hz₀ hx₀) e₀ hv φr.finrank_negativeWeight_fun
    (Orientation.reindex ℝ _ (finCongr (by omega))
      ((Basis.singleton (Fin 1) ℝ).orientation.prod op (finrank_self ℝ)
        φp.finrank_negativeWeight_fun)) or] with n hn hC e he
  rw [eq_comm, parametrizedPairIntersectionOrientation_def]
  exact (hn hC (finrank_ker_parametrizedPairComparison hC (by omega)) e he).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedTargetBroken hφp hφb hφr h₁ h hf₀
      hf₁ hpb hbr hz₀ hx₀ op ob or e₀)

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
