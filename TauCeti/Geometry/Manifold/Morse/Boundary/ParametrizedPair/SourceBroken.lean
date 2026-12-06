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
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Chart
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Crossing

/-!
# Comparison maps of a family of pairs near a configuration broken at the source

Let `X₀` and `X₁` be pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
manifold, linear in Morse charts `φp`, `φa` of `f₀` at critical points `p`, `a` and `φr` of `f₁` at
a critical point `r`, and let `Φ : ℝ → M → M` be a family of maps with `(λ, y) ↦ Φ λ y` of class
`C¹`. At a point `z = (λ, y)` with `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(r)`, the comparison map
`C_{pr}(z) : ℝ × Vp → Vr` (`TauCeti.IsAdaptedPseudoGradient.parametrizedPairComparison`) reads a
parameter velocity and the unstable frame of `W^u_{X₀}(p)` through the derivative of the family and
the normal coordinates of `W^s_{X₁}(r)`. Its kernel is the tangent space of the parametrized
intersection, which `TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`
orients.

When `ind p = ind r` the parametrized intersection is one-dimensional, and its arcs break at the
source: they accumulate on configurations `(y₀, z₀)` of a trajectory of `X₀` from `p` to a critical
point `a` with `ind p = ind a + 1`, through `y₀`, and a point `z₀` of the rigid parametrized
intersection from `a` to `r`. For the transition maps of a family of continuations these are the
configurations counted by `∂₁ ∘ K` in the digon identity, with the signs
`TauCeti.IsAdaptedPseudoGradient.trajectorySign` of the trajectory and
`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSign` of the point. This file computes the
orientation of the arcs near such a configuration, through the limit of their comparison maps.

* **The comparison maps converge.** Let `wₙ` be points of the parametrized intersection from `p` to
  `r` tending to `z₀`, with times `Tₙ → ∞` such that `Ψ_{-Tₙ} wₙ.2 → y₀` for the flow `Ψ` of `X₀`.
  Then

  `C_{pr}(wₙ) → B ∘ (id × A₂)`,

  where `A = (A₁, A₂) = C_{pa}(y₀) : Vp → ℝ × Va` is the comparison map of the trajectory
  (`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison`) and `B = C_{ar}(z₀) : ℝ × Va → Vr` that
  of the point `z₀`
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_parametrizedPairComparison_of_sourceBroken`). This is
  the λ-lemma on frames (`TauCeti.IsAdaptedPseudoGradient.tendsto_mvfderiv_comp_unstableFrame_flow`)
  near `z₀.2`: the unstable frames of `W^u_{X₀}(p)` at `wₙ.2` converge to `F_a(z₀.2) ∘ A₂`, and the
  derivatives of a family of functions along converging frames converge
  (`TauCeti.tendsto_mvfderiv_comp_prodMap_of_tendsto`). The normal coordinates of `W^s_{X₁}(r)` are
  read through one chart `φr ∘ Ψ¹_c`, for the flow `Ψ¹` of `X₁`
  (`TauCeti.IsAdaptedPseudoGradient.parametrizedPairComparison_eq_comp_mvfderiv`).
* **The orientation of the limiting kernel.** When `ind p = ind a + 1` and `ind r = ind a + 1`,
  under the Morse–Smale conditions `A` and `B` are isomorphisms
  (`TauCeti.IsAdaptedPseudoGradient.bijective_trajectoryComparison`,
  `TauCeti.IsAdaptedPseudoGradient.bijective_parametrizedPairComparison`), so `B ∘ (id × A₂)` is
  onto with kernel the line `0 × A⁻¹ (ℝ × 0)`, spanned by `(0, g)` with `A g = (1, 0)`: the frame
  vector at `y₀` along which `f₀` increases and the normal coordinates of `W^s_{X₀}(a)` vanish, at
  fixed parameter. Orient this kernel from `[ℝ][op]` and `or` as the parametrized intersections are
  oriented, subspace first. Then a vector `(μ, v)` of the kernel is positive exactly when
  `-ε(y₀) ε(z₀) df₀ (F_p v) > 0`, where `ε(y₀)` is the sign of the trajectory and `ε(z₀)` that of
  the point (`basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken`, in the
  namespace `TauCeti.IsAdaptedPseudoGradient`).
  The linear algebra is `Orientation.basis_orientation_eq_shortExactLeft_ker_comp_prodMap_snd_iff`;
  the sign `-1`, absent for a single pair, is that of exchanging the parameter line with the
  direction of `f₀` at `p`.
* **The orientation of the arcs.** The orientations of the kernels of convergent surjections, read
  on vectors converging to a basis of the limiting kernel, are eventually that of the limit
  (`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`). So at the points `wₙ`,
  a vector of `ℝ × Vp` close to `(μ, v)` spanning the tangent line of the parametrized
  intersection is positive for its orientation exactly when `-ε(y₀) ε(z₀) df₀ (F_p v) > 0`
  (`eventually_parametrizedPairIntersectionOrientation_eq_iff_of_sourceBroken`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `tendsto_parametrizedPairComparison_of_sourceBroken`: the comparison maps near a configuration
  broken at the source tend to `C_{ar}(z₀) ∘ (id × snd ∘ C_{pa}(y₀))`.
* `surjective_parametrizedPairComparison_comp_prodMap_snd_trajectoryComparison`: for
  `ind p = ind a + 1 = ind r` this limit is onto, so its kernel is a line.
* `basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken`: the orientation of
  that kernel is given by minus the product of the signs of the trajectory and of the point.
* `eventually_parametrizedPairIntersectionOrientation_eq_iff_of_sourceBroken`: so is the
  orientation of the one-dimensional parametrized intersection near the configuration.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and of their
  broken ends) and §4.2 (homotopic continuations give chain homotopic continuation maps).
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

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p a r : M}
  {φp : MorseChart E f₀ p} {φa : MorseChart E f₀ a} {φr : MorseChart E f₁ r} {Φ : ℝ → M → M}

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

/-! ### The limit of the comparison maps -/

/-- **Comparison maps of a family of pairs near a configuration broken at the source.** Let `y₀`
be a point of `W^u_{X₀}(p) ∩ W^s_{X₀}(a)`, on a trajectory of `X₀` from `p` to `a`, and `z₀` a pair
with `z₀.2 ∈ W^u_{X₀}(a)` and `Φ z₀ ∈ W^s_{X₁}(r)`. Let `wₙ` be pairs with `wₙ.2 ∈ W^u_{X₀}(p)` and
`Φ wₙ ∈ W^s_{X₁}(r)` tending to `z₀`, and `Tₙ → ∞` with `Ψ_{-Tₙ} wₙ.2 → y₀` for the flow `Ψ` of
`X₀`. Then the comparison maps `C_{pr}(wₙ)` tend to

`C_{ar}(z₀) ∘ (id × snd ∘ C_{pa}(y₀))`,

the comparison map of `z₀` after the normal coordinates of `W^s_{X₀}(a)` along the unstable frame
of `W^u_{X₀}(p)` at `y₀`, the parameter velocity being kept. -/
theorem tendsto_parametrizedPairComparison_of_sourceBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ)) {y₀ : M} {z₀ : ℝ × M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l,
      w n ∈ univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r)
    (hT : Tendsto T l atTop) (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n).2) l (𝓝 y₀)) :
    Tendsto (fun n ↦ hX₀.parametrizedPairComparison hX₁ φp φr Φ (w n)) l
      (𝓝 ((hX₀.parametrizedPairComparison hX₁ φa φr Φ z₀).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap
          ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))))) := by
  -- Times of linear forward flow of `y₀` and of linear backward flow of `z₀.2` in the chart `φa`.
  obtain ⟨s, hs⟩ := hX₀.exists_eventually_mem_linearForwardTimes hφa hy₀.2
  obtain ⟨t, ht⟩ := hX₀.exists_eventually_mem_linearBackwardTimes hφa hf₀ hz₀.1.2
  replace hs := hs.self_of_nhds hy₀.2
  replace ht := ht.self_of_nhds hz₀.1.2
  -- Write `wₙ.2 = Ψ_{Tₙ} yₙ`, and apply the λ-lemma on frames near `a` to the extended chart of
  -- `M` at `z₀.2`: the unstable frames of `p` at `wₙ.2` converge to
  -- `F_a(z₀.2) ∘ N_a(y₀) ∘ F_p(y₀)`.
  have hyw (n : ι) : hX₀.flow (T n) (hX₀.flow (-T n) (w n).2) = (w n).2 := by
    simp only [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have hz : Tendsto (fun n ↦ hX₀.flow (T n) (hX₀.flow (-T n) (w n).2)) l (𝓝 z₀.2) := by
    simpa only [hyw] using hw.snd_nhds
  have hlam := hX₀.tendsto_mvfderiv_comp_unstableFrame_flow hφp hφa hf₀ hy₀.1 hs ht
    (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := 1) (x := z₀.2)) hy
    (hwl.mono fun n hn ↦ (Flow.apply_mem_unstableSet_iff _ _).1 ((hyw n).symm ▸ hn.1.2)) hT
    (eventually_forall_linearFlow_mem_target_of_broken hφa hf₀ hy₀.2 hs hz₀.1.2 ht hy hz) hz
  replace hlam : Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z₀.2) (w n).2).comp
      (hX₀.unstableFrame φp (w n).2)) l _ := hlam.congr fun n ↦ by rw [hyw n]
  -- Near `Φ z₀` on `W^s_{X₁}(r)` the comparison maps are read through `G = (φr ∘ Ψ¹_c) ∘ Φ`, at
  -- one time `c` of linear forward flow of `X₁`, and `G` is `C¹` at `z₀`.
  obtain ⟨c, hc⟩ := hX₁.exists_eventually_mem_linearForwardTimes hφr hz₀.2
  have hc₀ : c ∈ hX₁.linearForwardTimes φr (Φ z₀.1 z₀.2) := hc.self_of_nhds hz₀.2
  have hG : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1
      ((φr.toChart ∘ hX₁.flow c) ∘ uncurry Φ) z₀ :=
    ((hX₁.contMDiffAt_toChart_comp_flow ((hX₁.mem_linearForwardTimes φr).1 hc₀).1).of_le
      (by norm_cast)).comp z₀ (hΦ z₀)
  have hlim : (hX₀.parametrizedPairComparison hX₁ φa φr Φ z₀).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))) =
      (Real.exp (-c) • LinearMap.toContinuousLinearMap φr.negativeCoord).comp
        ((mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) ((φr.toChart ∘ hX₁.flow c) ∘ uncurry Φ) z₀).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap ((hX₀.unstableFrame φa z₀.2).comp
            ((hX₀.stableNormal φa y₀).comp (hX₀.unstableFrame φp y₀))))) := by
    have hK : (ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀) =
        (hX₀.stableNormal φa y₀).comp (hX₀.unstableFrame φp y₀) := by
      ext v : 1
      simp
    rw [parametrizedPairComparison_eq_comp_mvfderiv hφr (hΦ z₀) hc₀, hK]
    -- Both sides apply the same maps, by the componentwise definition of
    -- `ContinuousLinearMap.prodMap`.
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hlim]
  refine ((isBoundedBilinearMap_comp.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
    (tendsto_mvfderiv_comp_prodMap_of_tendsto hG hw hlam))).congr' ?_
  filter_upwards [hwl, hw.eventually (hΦ.continuous.continuousAt.eventually hc)] with n hn hcn
  exact (parametrizedPairComparison_eq_comp_mvfderiv hφr (hΦ (w n)) (hcn hn.2)).symm

/-! ### The orientation of the limiting kernel -/

section Orientation

variable {y₀ : M} {z₀ : ℝ × M}

/-- **The limit at a configuration broken at the source of a family is onto.** For a Morse–Smale
`X₀` and a Morse–Smale family, and `ind p = ind a + 1`, at points `y₀` of a trajectory of `X₀` from
`p` to `a` and `z₀` of the parametrized intersection from `a` to `r`, the map
`C_{ar}(z₀) ∘ (id × snd ∘ C_{pa}(y₀))` is onto. -/
theorem surjective_parametrizedPairComparison_comp_prodMap_snd_trajectoryComparison
    (h₀ : hX₀.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ a r) :
    Surjective ((hX₀.parametrizedPairComparison hX₁ φa φr Φ z₀).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀)))) :=
  (surjective_parametrizedPairComparison hφa hφr h hf₀ hz₀).comp
    (Prod.map_surjective.2 ⟨surjective_id,
      Prod.snd_surjective.comp (bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀).2⟩)

/-- **The orientation at a configuration broken at the source of a family.** Let `X₀` be
Morse–Smale, the family Morse–Smale, and `p`, `a`, `r` critical points with `ind p = ind a + 1` and
`ind r = ind a + 1`, with orientations `op`, `oa`, `or` of their unstable manifolds. Let `y₀` be a
point of a trajectory of `X₀` from `p` to `a` and `z₀` a point of the rigid parametrized
intersection from `a` to `r`. Orient the kernel of the limit
`G = C_{ar}(z₀) ∘ (id × snd ∘ C_{pa}(y₀))` of the comparison maps
(`TauCeti.IsAdaptedPseudoGradient.tendsto_parametrizedPairComparison_of_sourceBroken`) from
`[ℝ][op]` and `or`, subspace first, as
`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation` orients the parametrized
intersections. Then a vector `(μ, v)` spanning this kernel is positive exactly when
`-ε(y₀) ε(z₀) df₀ (F_p v) > 0`, where `ε(y₀)` is the sign of the trajectory, `ε(z₀)` the sign of
the point, and `F_p` the unstable frame of `W^u_{X₀}(p)` at `y₀`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken
    (h₀ : hX₀.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.parametrizedPairSlice hX₁ Φ a r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (b : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.parametrizedPairComparison hX₁ φa φr Φ z₀).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((ContinuousLinearMap.snd ℝ ℝ _).comp
          (hX₀.trajectoryComparison φp φa y₀)))).toLinearMap)) :
    b.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (surjective_parametrizedPairComparison_comp_prodMap_snd_trajectoryComparison hφp hφa hφr
          h₀ h hf₀ hpa hy₀ hz₀)
        (finrank_ker_prod_of_surjective
          (surjective_parametrizedPairComparison_comp_prodMap_snd_trajectoryComparison hφp hφa hφr
            h₀ h hf₀ hpa hy₀ hz₀) (by omega))
        φr.finrank_negativeWeight_fun
        (Orientation.reindex ℝ _ (finCongr (by omega))
          ((Basis.singleton (Fin 1) ℝ).orientation.prod op (finrank_self ℝ)
            φp.finrank_negativeWeight_fun)) or ↔
      0 < -(hX₀.trajectorySign φp φa op oa hpa y₀ *
          hX₀.parametrizedPairSign hX₁ φa φr Φ oa or har z₀ : ℝ) *
        mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ (b 0 : ℝ × _).2) := by
  have hA := bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀
  have hB := bijective_parametrizedPairComparison hφa hφr h hf₀ har hz₀
  obtain ⟨u₁, hu₁, h₁⟩ := exists_trajectorySign_eq_and_map_eq (op := op) (oq := oa) (hpq := hpa) hA
  obtain ⟨u₂, hu₂, h₂⟩ := exists_parametrizedPairSign_eq_and_map_eq (op := oa) (oq := or)
    (hpq := har) hB
  rw [MorseChart.trajectoryTargetOrientation_def] at h₁
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_comp_prodMap_snd_iff
    (LinearEquiv.ofBijective _ hA) (LinearEquiv.ofBijective _ hB)
    (fun _ ↦ by simp [LinearEquiv.ofBijective_apply]) _ _ φa.finrank_negativeWeight_fun
    (by omega) (by omega) _ op oa or h₁ h₂, hu₁, hu₂]
  simp [LinearEquiv.ofBijective_apply]

/-- **The orientation of the parametrized intersection near a configuration broken at the
source.** Let `X₀` be Morse–Smale, the family Morse–Smale, and `p`, `a`, `r` critical points with
`ind p = ind a + 1` and `ind r = ind a + 1`, so that the parametrized intersection from `p` to `r`
is one-dimensional, oriented by
`TauCeti.IsAdaptedPseudoGradient.parametrizedPairIntersectionOrientation`. Let `y₀` be a point of a
trajectory of `X₀` from `p` to `a`, `z₀` a point of the rigid parametrized intersection from `a` to
`r`, and `wₙ` pairs with `wₙ.2 ∈ W^u_{X₀}(p)` and `Φ wₙ ∈ W^s_{X₁}(r)` tending to `z₀`, with
`Ψ_{-Tₙ} wₙ.2 → y₀` for times `Tₙ → ∞` and the flow `Ψ` of `X₀`. Let `vₙ ∈ ℝ × Vp` tend to a vector
`(μ₀, v₀)` spanning the kernel of the limit `C_{ar}(z₀) ∘ (id × snd ∘ C_{pa}(y₀))`. Then eventually,
whenever `vₙ` spans the tangent line of the parametrized intersection at `wₙ`, it is positive for
its orientation exactly when `-ε(y₀) ε(z₀) df₀ (F_p v₀) > 0`, where `ε(y₀)` is the sign of the
trajectory, `ε(z₀)` that of the point and `F_p` the unstable frame of `W^u_{X₀}(p)` at `y₀`. -/
theorem eventually_parametrizedPairIntersectionOrientation_eq_iff_of_sourceBroken
    (h₀ : hX₀.IsMorseSmale) (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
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
          mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ (b₀ 0 : ℝ × _).2)) := by
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken` computes.
  have hz₀' : z₀ ∈ univ ×ˢ hX₀.flow.unstableSet a ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet r := by
    obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz₀
    exact ⟨⟨mem_univ _, hzu⟩, hzs⟩
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_parametrizedPairComparison_of_sourceBroken hφp hφa hφr hf₀ hΦ hy₀ hz₀' hw hwl hT hy)
    (surjective_parametrizedPairComparison_comp_prodMap_snd_trajectoryComparison hφp hφa hφr h₀ h
      hf₀ hpa hy₀ hz₀) b₀ hv φr.finrank_negativeWeight_fun
    (Orientation.reindex ℝ _ (finCongr (by omega))
      ((Basis.singleton (Fin 1) ℝ).orientation.prod op (finrank_self ℝ)
        φp.finrank_negativeWeight_fun)) or] with n hn hC b hb
  rw [eq_comm, parametrizedPairIntersectionOrientation_def]
  exact (hn hC (finrank_ker_parametrizedPairComparison hC (by omega)) b hb).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_parametrizedSourceBroken hφp hφa hφr h₀ h hf₀
      hpa har hy₀ hz₀ op oa or b₀)

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
