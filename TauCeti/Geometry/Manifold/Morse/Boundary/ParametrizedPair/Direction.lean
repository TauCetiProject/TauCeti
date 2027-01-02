/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.SourceBroken
public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.TargetBroken
import TauCeti.Analysis.Normed.Operator.Sign

/-!
# The direction of the orientation at the broken ends of a family of pairs

Let `X₀` and `X₁` be pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
manifold, `Φ : ℝ → M → M` a Morse–Smale family of maps with `(λ, y) ↦ Φ λ y` of class `C¹`, and
`p`, `r` critical points of `f₀` and `f₁` with `ind p = ind r`. The parametrized intersection of
pairs `(λ, y)` with `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(r)` is one-dimensional, oriented at each
of its points by `TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`, and its
arcs end, besides the edges `λ = 0` and `λ = 1`, at configurations broken at the source or at the
target. For the transition maps of a family of continuations, the digon identity
`∂₁ ∘ K + K ∘ ∂₀ = G`, with `G` read off the edges, compares the signs of these configurations with
the direction in which the orientation of the arcs points at them: towards the configuration or
away from it. This file proves the sign criteria from which that direction is
read: near each configuration, the orientation is the one along which a function read through the
flow increases, up to a sign computed from the configuration.

**At the source.** Near a configuration broken at the source, through a point `y₀` of a trajectory
of `X₀` from `p` to `a` and a point `z₀` of the rigid parametrized intersection from `a` to `r`, the
points `w` of the parametrized intersection have `Ψ_{-T} w.2` near `y₀`, for the flow `Ψ` of `X₀`
and a time `T` which tends to `+∞` as `w` tends to the configuration. So `-T` is the crossing time
of the level of `f₀ (Ψ_{-T} w.2)` along the `X₀`-orbit of `w.2`. At such a point `w`, the
derivative of `f₀ ∘ Ψ_{-T}` along a positively oriented tangent vector `(μ, v)` of the parametrized
intersection, read through the unstable frame `F_p` of `W^u_{X₀}(p)`, has the sign of
`-ε(y₀) ε(z₀)`, where `ε(y₀)` is the sign of the trajectory and `ε(z₀)` that of the point
(`eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_neg_of_sourceBroken`,
in the namespace `TauCeti.IsAdaptedPseudoGradient`). The extra sign `-1`, which a single pair does
not have, is that of exchanging the parameter line with the direction of `f₀` at `p`
(`basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken`, in the same
namespace).

The proof compares the derivative with its limit. Read back along the flow, the derivative of
`f₀ ∘ Ψ_{-T}` along the unstable frame at `w.2` is `e^{-T}` times the derivative of `f₀` along the
unstable frame at `Ψ_{-T} w.2`, which tends to `df₀_{y₀} ∘ F_p(y₀)`
(`TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_mvfderiv_comp_flow_neg_comp_unstableFrame`).
On a vector `(μ, g)` spanning the kernel of the limit `C_{ar}(z₀) ∘ (id × snd ∘ C_{pa}(y₀))` of the
comparison maps, this limit does not vanish, since `C_{ar}(z₀)` and `C_{pa}(y₀)` are isomorphisms
and the first component of `C_{pa}(y₀) g` is `df₀ (F_p g)`
(`TauCeti.IsAdaptedPseudoGradient.mvfderiv_unstableFrame_ne_zero_of_parametrizedSourceBroken`). So
the derivatives eventually have its sign (`TauCeti.eventually_pos_mul_apply_iff_of_tendsto_smul`).

**At the target.** Near a configuration broken at the target, through a point `z₀` of the rigid
parametrized intersection from `p` to `b` and a point `x₀` of a trajectory of `X₁` from `b` to `r`,
the points `w` of the parametrized intersection reach points near `x₀` along the `X₁`-orbits of
`Φ w` at times `T`, which tend to `+∞` as `w` tends to the configuration. So `T` is the crossing
time of the level of `f₁ (Ψ_T (Φ w))`, for the flow `Ψ` of `X₁`. The derivative of
`(λ, y) ↦ f₁ (Ψ_T (Φ λ y))` along a positively oriented tangent vector `(μ, F_p v)` has the sign of
`ε(z₀) ε(x₀)`, where `ε(z₀)` is the sign of the point and `ε(x₀)` that of the trajectory
(`eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_of_targetBroken`, in
the namespace `TauCeti.IsAdaptedPseudoGradient`). Here the λ-lemma on frames near `b`
(`tendsto_exp_smul_mvfderiv_comp_flow_comp_prodMap_unstableFrame_of_targetBroken`, in the same
namespace) gives the limit `df₁_{x₀} ∘ F_b(x₀) ∘ C_{pb}(z₀)` of `e^{-T}` times these derivatives,
nonzero on the kernel of the limit of the comparison maps
(`mvfderiv_unstableFrame_parametrizedPairComparison_ne_zero_of_targetBroken`).

These are the parametrized counterparts of
`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Direction`, for the one-dimensional intersections of
a single pair; their passage to orders along the arcs, through crossing times, is in
`TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.CrossingOrder`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_neg_of_sourceBroken`:
  near a configuration broken at the source, the orientation of the parametrized intersection is
  the one along which `f₀ ∘ Ψ_{-T}` increases exactly when `ε(y₀) ε(z₀) = -1`.
* `eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_of_targetBroken`:
  near a configuration broken at the target, it is the one along which `f₁ ∘ Ψ_T ∘ Φ` increases
  exactly when `ε(z₀) ε(x₀) = 1`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (orientations of the spaces of trajectories), §2.3
  (orientations of their broken ends) and §4.2 (homotopic continuations give chain homotopic
  continuation maps).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapters 4 and 6 (orientations, and invariance of Morse homology by continuation).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {Φ : ℝ → M → M}

namespace IsAdaptedPseudoGradient

/-! ### At a configuration broken at the source -/

section Source

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p a r : M}
  {φp : MorseChart E f₀ p} {φa : MorseChart E f₀ a} {φr : MorseChart E f₁ r}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφa : ∀ y ∈ φa.toChart.source,
    φa.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φa.toChart y (X₀ y)) =
      fun i ↦ -(φa.weight i * φa.coord (φa.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφa hφr

/-- **The derivative of `f₀` on the limiting kernel at the source of a family does not vanish.**
For `ind p = ind a + 1` and `ind r = ind a + 1`, at points `y₀` of a trajectory of `X₀` from `p` to
`a` and `z₀` of the rigid parametrized intersection from `a` to `r`, the derivative of `f₀` at `y₀`
does not vanish on the unstable frame of the second component of a nonzero vector `(μ, g)` of the
kernel of the limit `C_{ar}(z₀) ∘ (id × snd ∘ C_{pa}(y₀))` of the comparison maps: the vector
`(μ, snd (C_{pa}(y₀) g))` vanishes, as `C_{ar}(z₀)` is injective, so `C_{pa}(y₀) g` is
`(df₀ (F_p g), 0)`, and `C_{pa}(y₀)` is injective. -/
theorem mvfderiv_unstableFrame_ne_zero_of_parametrizedSourceBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    {y₀ : M} {z₀ : ℝ × M} (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ a r)
    {g : ℝ × ({i // φp.weight i < 0} → ℝ)} (hg : g ≠ 0)
    (hker : (hX₀.parametrizedPairComparison hX₁ φa φr Φ z₀).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))) g = 0) :
    mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ g.2) ≠ 0 := by
  intro h0
  have hA := (bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀).1
  have hB := (bijective_parametrizedPairComparison hφa hφr h hf₀ har hz₀).1
  have h2 : (g.1, (hX₀.trajectoryComparison φp φa y₀ g.2).2) = 0 :=
    hB (hker.trans (map_zero _).symm)
  have h1 : g.1 = 0 := by simpa using congrArg Prod.fst h2
  have h3 : (hX₀.trajectoryComparison φp φa y₀ g.2).2 = 0 := by simpa using congrArg Prod.snd h2
  refine hg (Prod.ext h1 (hA ?_))
  rw [Prod.snd_zero, map_zero]
  exact Prod.ext (by rw [trajectoryComparison_apply]; exact h0) h3

/-- **The orientation of the parametrized intersection near a configuration broken at the source,
read through the flow.** Let `X₀` be Morse–Smale, the family Morse–Smale, and `p`, `a`, `r`
critical points with `ind p = ind a + 1` and `ind r = ind a + 1`. Let `y₀` be a point of a
trajectory of `X₀` from `p` to `a`, `z₀` a point of the rigid parametrized intersection from `a` to
`r`, and `wₙ` pairs with `wₙ.2 ∈ W^u_{X₀}(p)` and `Φ wₙ ∈ W^s_{X₁}(r)` tending to `z₀`, with
`Ψ_{-Tₙ} wₙ.2 → y₀` for times `Tₙ → ∞` and the flow `Ψ` of `X₀`. Let `vₙ ∈ ℝ × Vp` tend to a vector
spanning the kernel of the limit `C_{ar}(z₀) ∘ (id × snd ∘ C_{pa}(y₀))`. Then eventually, whenever
`vₙ` spans the tangent line of the parametrized intersection at `wₙ`, it is positive for its
orientation exactly when `-ε(y₀) ε(z₀) d(f₀ ∘ Ψ_{-Tₙ})_{wₙ.2} (F_p vₙ.2) > 0`, where `ε(y₀)` is the
sign of the trajectory, `ε(z₀)` that of the point, and `F_p` the unstable frame of `W^u_{X₀}(p)` at
`wₙ.2`. -/
theorem eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_neg_of_sourceBroken
    (h₀ : hX₀.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    {y₀ : M} {z₀ : ℝ × M} (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ a r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.parametrizedPairComparison hX₁ φa φr Φ z₀).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((ContinuousLinearMap.snd ℝ ℝ _).comp
          (hX₀.trajectoryComparison φp φa y₀)))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l,
      w n ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r)
    (hT : Tendsto T l atTop) (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n).2) l (𝓝 y₀))
    {v : ι → Fin 1 → ℝ × ({i // φp.weight i < 0} → ℝ)}
    (hv : Tendsto v l (𝓝 fun i ↦ (b₀ i : ℝ × ({i // φp.weight i < 0} → ℝ)))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)))
      (b : Basis (Fin 1) ℝ
        (LinearMap.ker (hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)).toLinearMap)),
      (∀ i, (b i : ℝ × ({i // φp.weight i < 0} → ℝ)) = v n i) →
      (hX₀.parametrizedPairIntersectionOrientation hX₁ φp φr Φ op or (by omega) (w n) hC =
          b.orientation ↔
        0 < -(hX₀.trajectorySign φp φa op oa hpa y₀ *
            hX₀.parametrizedPairSign hX₁ φa φr Φ oa or har z₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) (f₀ ∘ hX₀.flow (-T n)) (w n).2
            (hX₀.unstableFrame φp (w n).2 (v n 0).2)) := by
  -- The vector spanning the limiting kernel has nonzero derivative of `f₀` at `y₀`.
  have hL₀ := mvfderiv_unstableFrame_ne_zero_of_parametrizedSourceBroken hφp hφa hφr h₀ h hf₀ hpa
    har hy₀ hz₀ (fun h0 ↦ b₀.ne_zero 0 (Subtype.ext h0)) (LinearMap.mem_ker.1 (b₀ 0).property)
  -- Rescaled by `e^{Tₙ}`, the derivatives of `f₀ ∘ Ψ_{-Tₙ}` converge to it, so they eventually
  -- have its sign.
  filter_upwards [eventually_parametrizedPairIntersectionOrientation_eq_iff_of_sourceBroken hφp hφa
    hφr h₀ h hf₀ hΦ hpa har hy₀ hz₀ op oa or b₀ hw hwl hT hy hv,
    eventually_pos_mul_apply_iff_of_tendsto_smul (.of_forall fun _ ↦ Real.exp_pos _)
      (hX₀.tendsto_exp_smul_mvfderiv_comp_flow_neg_comp_unstableFrame hφp hf₀
        (hf₀.contMDiff.contMDiffAt.of_le (by simp)) hy₀.1 (hwl.mono fun _ hn ↦ hn.1.2) hy)
      ((continuous_snd.tendsto _).comp (tendsto_pi_nhds.1 hv 0)) hL₀ _] with n hn hsn hC b hb
  exact (hn hC b hb).trans hsn.symm

end Source

/-! ### At a configuration broken at the target -/

section Target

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

/-- **The derivative of `f₁` on the limiting kernel at the target of a family does not vanish.**
For `ind b = ind p + 1` and `ind b = ind r + 1`, at points `z₀` of the rigid parametrized
intersection from `p` to `b` and `x₀` of a trajectory of `X₁` from `b` to `r`, the derivative of
`f₁` at `x₀` does not vanish on the unstable frame of `W^u_{X₁}(b)` applied to `C_{pb}(z₀) e`, for
a nonzero vector `e` of the kernel of the limit `snd ∘ C_{br}(x₀) ∘ C_{pb}(z₀)` of the comparison
maps: `C_{br}(x₀) (C_{pb}(z₀) e)` is `(df₁ (F_b (C_{pb}(z₀) e)), 0)`, and both comparison maps are
injective. -/
theorem mvfderiv_unstableFrame_parametrizedPairComparison_ne_zero_of_targetBroken
    (h₁ : hX₁.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    {z₀ : ℝ × M} {x₀ : M} (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ p b)
    (hx₀ : x₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    {e : ℝ × ({i // φp.weight i < 0} → ℝ)} (he : e ≠ 0)
    (hker : (hX₁.trajectoryComparison φb φr x₀
      (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀ e)).2 = 0) :
    mvfderiv 𝓘(ℝ, E) f₁ x₀
      (hX₁.unstableFrame φb x₀ (hX₀.parametrizedPairComparison hX₁ φp φb Φ z₀ e)) ≠ 0 := by
  intro h0
  have hA := (bijective_parametrizedPairComparison hφp hφb h hf₀ hpb hz₀).1
  have hB := (bijective_trajectoryComparison hφb hφr h₁ hf₁ hbr hx₀).1
  refine he (hA (hB ?_))
  rw [map_zero, map_zero]
  exact Prod.ext (by rw [trajectoryComparison_apply]; exact h0) hker

/-- **The orientation of the parametrized intersection near a configuration broken at the target,
read through the flow.** Let `X₁` be Morse–Smale, the family Morse–Smale, and `p`, `b`, `r`
critical points with `ind b = ind p + 1` and `ind b = ind r + 1`. Let `z₀` be a point of the rigid
parametrized intersection from `p` to `b`, `x₀` a point of a trajectory of `X₁` from `b` to `r`, and
`wₙ` pairs with `wₙ.2 ∈ W^u_{X₀}(p)` and `Φ wₙ ∈ W^s_{X₁}(r)` tending to `z₀`, with
`Ψ_{Tₙ} (Φ wₙ) → x₀` for times `Tₙ → ∞` and the flow `Ψ` of `X₁`. Let `vₙ ∈ ℝ × Vp` tend to a
vector spanning the kernel of the limit `snd ∘ C_{br}(x₀) ∘ C_{pb}(z₀)`. Then eventually, whenever
`vₙ` spans the tangent line of the parametrized intersection at `wₙ`, it is positive for its
orientation exactly when `ε(z₀) ε(x₀) dG_{wₙ} (vₙ.1, F_p vₙ.2) > 0` for
`G (λ, y) = f₁ (Ψ_{Tₙ} (Φ λ y))`, where `ε(z₀)` is the sign of the point, `ε(x₀)` that of the
trajectory, and `F_p` the unstable frame of `W^u_{X₀}(p)` at `wₙ.2`. -/
theorem eventually_parametrizedPairIntersectionOrientation_eq_iff_mvfderiv_flow_of_targetBroken
    (h₁ : hX₁.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    {z₀ : ℝ × M} {x₀ : M} (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ p b)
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
          (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (f₁ ∘ hX₁.flow (T n) ∘ uncurry Φ) (w n)).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (w n).2)) (v n 0)) := by
  have hz₀' : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet b := by
    obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz₀
    exact ⟨⟨mem_univ _, hzu⟩, hzs⟩
  -- The vector spanning the limiting kernel has nonzero derivative of `f₁` at `x₀`.
  have hL₀ := mvfderiv_unstableFrame_parametrizedPairComparison_ne_zero_of_targetBroken hφp hφb hφr
    h₁ h hf₀ hf₁ hpb hbr hz₀ hx₀ (fun h0 ↦ e₀.ne_zero 0 (Subtype.ext h0))
    (LinearMap.mem_ker.1 (e₀ 0).property)
  -- Rescaled by `e^{-Tₙ}`, the derivatives of `f₁ ∘ Ψ_{Tₙ} ∘ Φ` converge to it, by the λ-lemma on
  -- frames near `b`, so they eventually have its sign.
  filter_upwards [eventually_parametrizedPairIntersectionOrientation_eq_iff_of_targetBroken hφp hφb
    hφr h₁ h hf₀ hf₁ hΦ hpb hbr hz₀ hx₀ op ob or e₀ hw hwl hT hx hv,
    eventually_pos_mul_apply_iff_of_tendsto_smul (.of_forall fun _ ↦ Real.exp_pos _)
      (tendsto_exp_smul_mvfderiv_comp_flow_comp_prodMap_unstableFrame_of_targetBroken hφp hφb hf₀
        hf₁ hΦ hz₀' hx₀.1 (hf₁.contMDiff.contMDiffAt.of_le (by simp)) hw
        (hwl.mono fun _ hn ↦ hn.1.2) hT hx)
      (tendsto_pi_nhds.1 hv 0) (by simpa only [ContinuousLinearMap.comp_apply] using hL₀) _]
    with n hn hsn hC e he
  simp only [ContinuousLinearMap.comp_apply] at hsn
  exact (hn hC e he).trans hsn.symm

end Target

end IsAdaptedPseudoGradient

end TauCeti
