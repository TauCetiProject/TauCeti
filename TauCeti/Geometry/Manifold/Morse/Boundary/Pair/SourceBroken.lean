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
# Comparison maps of a Morse–Smale pair near a configuration broken at the source

Let `X₀` and `X₁` be pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
manifold, linear in Morse charts `φp`, `φa` of `f₀` at critical points `p`, `a` and `φr` of `f₁` at
a critical point `r`. At a point `w` of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` the comparison map
`C_{pr}(w) : Vp → Vr` (`TauCeti.IsAdaptedPseudoGradient.pairComparison`) reads the unstable frame of
`W^u_{X₀}(p)` through the normal coordinates of `W^s_{X₁}(r)`. Its kernel is the tangent space of
the intersection, which `TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation` orients.

When `ind p = ind r + 1` the intersection is one-dimensional, and its arcs break at the source:
they accumulate on configurations `(y₀, z₀)` of a trajectory of `X₀` from `p` to a critical point
`a` of index `ind r` through `y₀`, and a point `z₀` of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`
(`TauCeti.IsAdaptedPseudoGradient.morseSourceBrokenPairSet`). Comparing the orientation of the
arcs with the sign of such a configuration
(`TauCeti.IsAdaptedPseudoGradient.sourceBrokenPairSign`) is what the integral continuation chain
map identity `∂₁ ∘ Φ = Φ ∘ ∂₀` needs (`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Commutation`
reduces it to such signed counts). This file computes the orientation of the arcs near such a
configuration, through the limit of their comparison maps.

* **The comparison maps converge.** Let `wₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(r)` tend to `z₀`, with times
  `Tₙ → ∞` such that `Φ_{-Tₙ} wₙ → y₀` for the flow `Φ` of `X₀`. Then

  `C_{pr}(wₙ) → B ∘ A₂`,

  where `A = (A₁, A₂) = C_{pa}(y₀) : Vp → ℝ × Va` is the comparison map of the trajectory
  (`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison`) and `B = C_{ar}(z₀) : Va → Vr` that of
  the point `z₀` (`TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_sourceBroken`). This
  is the λ-lemma on frames
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_mvfderiv_comp_unstableFrame_flow`) near `z₀`, where
  the normal coordinates of `W^s_{X₁}(r)` are read through one chart `φr ∘ Ψ_c`, for the flow `Ψ`
  of `X₁`. Unlike the comparison maps of a single pseudo-gradient, those of a pair are not
  invariant under the flow of `X₀`, so they are read at the points `wₙ` near `z₀`.
* **The orientation of the limiting kernel.** When `ind p = ind a + 1` and `ind a = ind r`, under
  the Morse–Smale conditions `A` and `B` are isomorphisms
  (`TauCeti.IsAdaptedPseudoGradient.bijective_trajectoryComparison`,
  `TauCeti.IsAdaptedPseudoGradient.bijective_pairComparison`), so `B ∘ A₂` is onto with kernel the
  line `A⁻¹ (ℝ × 0)`, spanned by the vector `g` with `A g = (1, 0)`: the frame vector at `y₀`
  along which `f₀` increases and the normal coordinates of `W^s_{X₀}(a)` vanish, a positive
  multiple of `-X₀ y₀`. Orient this kernel from `op` and `or` as the intersections are oriented,
  subspace first. Then a vector `v` of the kernel is positive exactly when
  `ε(y₀) ε(z₀) df₀ (F_p v) > 0`, where `ε(y₀)` is the sign of the trajectory and `ε(z₀)` that of
  the point
  (`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_sourceBroken`):
  the limiting kernel is oriented by `ε(y₀) ε(z₀) g`. The linear algebra is
  `Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff`.
* **The orientation of the arcs.** The orientations of the kernels of convergent surjections, read
  on vectors converging to a basis of the limiting kernel, are eventually that of the limit
  (`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`). So at the points `wₙ`,
  a vector of `Vp` close to `v` spanning the tangent line of the intersection, read through the
  unstable frame, is positive for its orientation exactly when `ε(y₀) ε(z₀) df₀ (F_p v) > 0`
  (`TauCeti.IsAdaptedPseudoGradient.eventually_pairIntersectionOrientation_eq_iff_of_sourceBroken`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `tendsto_pairComparison_of_sourceBroken`: the comparison maps near a configuration broken at the
  source tend to `C_{ar}(z₀) ∘ snd ∘ C_{pa}(y₀)`.
* `surjective_pairComparison_comp_snd_trajectoryComparison`,
  `finrank_ker_pairComparison_comp_snd_trajectoryComparison`: for `ind p = ind a + 1 = ind r + 1`
  this limit is onto with a one-dimensional kernel.
* `basis_orientation_eq_shortExactLeft_ker_iff_of_sourceBroken`: the orientation of that kernel is
  given by the product of the signs of the trajectory and of the point.
* `eventually_pairIntersectionOrientation_eq_iff_of_sourceBroken`: so is the orientation of the
  one-dimensional intersection near the configuration.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and of their
  broken ends) and §4.1 (continuation maps).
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

/-! ### The limit of the comparison maps -/

/-- **Comparison maps of a pair near a configuration broken at the source.** Let `y₀` be a point
of `W^u_{X₀}(p) ∩ W^s_{X₀}(a)`, on a trajectory of `X₀` from `p` to `a`, and `z₀` a point of
`W^u_{X₀}(a) ∩ W^s_{X₁}(r)`. Let `wₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(r)` tend to `z₀`, and `Tₙ → ∞` with
`Φ_{-Tₙ} wₙ → y₀` for the flow `Φ` of `X₀`. Then the comparison maps `C_{pr}(wₙ)` tend to

`C_{ar}(z₀) ∘ snd ∘ C_{pa}(y₀)`,

the comparison map of `z₀` after the normal coordinates of `W^s_{X₀}(a)` along the unstable frame
of `W^u_{X₀}(p)` at `y₀`. -/
theorem tendsto_pairComparison_of_sourceBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r)
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n)) l (𝓝 y₀)) :
    Tendsto (fun n ↦ hX₀.pairComparison hX₁ φp φr (w n)) l
      (𝓝 ((hX₀.pairComparison hX₁ φa φr z₀).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀)))) := by
  -- Times of linear forward flow of `y₀` and of linear backward flow of `z₀` in the chart `φa`.
  obtain ⟨s, hs⟩ := hX₀.exists_eventually_mem_linearForwardTimes hφa hy₀.2
  obtain ⟨t, ht⟩ := hX₀.exists_eventually_mem_linearBackwardTimes hφa hf₀ hz₀.1
  replace hs := hs.self_of_nhds hy₀.2
  replace ht := ht.self_of_nhds hz₀.1
  -- Write `wₙ = Φ_{Tₙ} yₙ`. Near `z₀` on `W^s_{X₁}(r)` the normal coordinates are read at one
  -- time `c` of linear forward flow of `X₁`, through the function `φr ∘ Ψ_c`, and the λ-lemma on
  -- frames applies to it.
  have hyw (n : ι) : hX₀.flow (T n) (hX₀.flow (-T n) (w n)) = w n := by
    simp only [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have hz : Tendsto (fun n ↦ hX₀.flow (T n) (hX₀.flow (-T n) (w n))) l (𝓝 z₀) := by
    simpa only [hyw] using hw
  obtain ⟨c, hc⟩ := hX₁.exists_eventually_mem_linearForwardTimes hφr hz₀.2
  have hc₀ : c ∈ hX₁.linearForwardTimes φr z₀ := hc.self_of_nhds hz₀.2
  have hlam := hX₀.tendsto_mvfderiv_comp_unstableFrame_flow hφp hφa hf₀ hy₀.1 hs ht
    ((contMDiffAt_toChart_comp_flow ((hX₁.mem_linearForwardTimes φr).1 hc₀).1).of_le
      (by norm_cast)) hy
    (hwl.mono fun n hn ↦ (Flow.apply_mem_unstableSet_iff _ _).1 ((hyw n).symm ▸ hn.1)) hT
    (eventually_forall_linearFlow_mem_target_of_broken hφa hf₀ hy₀.2 hs hz₀.1 ht hy hz) hz
  replace hlam : Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX₁.flow c) (w n)).comp
      (hX₀.unstableFrame φp (w n))) l _ := hlam.congr fun n ↦ by rw [hyw n]
  have hlim : (hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀)) =
      (Real.exp (-c) • LinearMap.toContinuousLinearMap φr.negativeCoord).comp
        ((mvfderiv 𝓘(ℝ, E) (φr.toChart ∘ hX₁.flow c) z₀).comp ((hX₀.unstableFrame φa z₀).comp
          ((hX₀.stableNormal φa y₀).comp (hX₀.unstableFrame φp y₀)))) := by
    ext v : 1
    simp only [ContinuousLinearMap.comp_apply, pairComparison_apply, ContinuousLinearMap.coe_snd',
      trajectoryComparison_apply, stableNormal_eq_comp_mvfderiv hφr hc₀]
  rw [hlim]
  refine ((isBoundedBilinearMap_comp.continuous.tendsto _).comp
    (tendsto_const_nhds.prodMk_nhds hlam)).congr' ?_
  filter_upwards [hwl, hw.eventually hc] with n hn hcn
  ext v : 1
  simp only [comp_apply, ContinuousLinearMap.comp_apply, pairComparison_apply,
    stableNormal_eq_comp_mvfderiv hφr (hcn hn.2)]

/-! ### The orientation of the limiting kernel -/

section Orientation

variable {y₀ z₀ : M}

/-- **The limit at a configuration broken at the source is onto.** For a Morse–Smale `X₀`
forming a Morse–Smale pair with `X₁`, and `ind p = ind a + 1`, at points `y₀` of a trajectory of
`X₀` from `p` to `a` and `z₀` of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, the map
`C_{ar}(z₀) ∘ snd ∘ C_{pa}(y₀)` is onto. -/
theorem surjective_pairComparison_comp_snd_trajectoryComparison (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r) :
    Surjective ((hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))) :=
  (surjective_pairComparison hφa hφr h hf₀ hz₀).comp
    (Prod.snd_surjective.comp (bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀).2)

omit hφp hφa hφr in
/-- **The kernel of the limit is a line.** Where `C_{ar}(z₀) ∘ snd ∘ C_{pa}(y₀)` is onto, as at a
configuration broken at the source
(`TauCeti.IsAdaptedPseudoGradient.surjective_pairComparison_comp_snd_trajectoryComparison`), its
kernel is one-dimensional when `ind p = ind a + 1` and `ind a = ind r`. -/
theorem finrank_ker_pairComparison_comp_snd_trajectoryComparison
    (hG : Surjective ((hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))))
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ r) :
    finrank ℝ (LinearMap.ker ((hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap) =
      1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker ((hX₀.pairComparison hX₁ φa φr z₀).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap
  rw [LinearMap.range_eq_top.2 hG, finrank_top, φr.finrank_negativeWeight_fun,
    φp.finrank_negativeWeight_fun] at hrk
  omega

/-- **The orientation at a configuration broken at the source.** Let `X₀` be Morse–Smale, forming
a Morse–Smale pair with `X₁`, and `p`, `a`, `r` critical points with `ind p = ind a + 1` and
`ind a = ind r`, with orientations `op`, `oa`, `or` of their unstable manifolds. Let `y₀` be a
point of a trajectory of `X₀` from `p` to `a` and `z₀` a point of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`.
Orient the kernel of the limit `G = C_{ar}(z₀) ∘ snd ∘ C_{pa}(y₀)` of the comparison maps
(`TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_sourceBroken`) from `op` and `or`,
subspace first, as `TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation` orients the
intersections. Then a vector `v` spanning this kernel is positive exactly when
`ε(y₀) ε(z₀) df₀ (F_p v) > 0`, where `ε(y₀)` is the sign of the trajectory, `ε(z₀)` the sign of
the point, and `F_p` the unstable frame of `W^u_{X₀}(p)` at `y₀`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_sourceBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (b : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap)) :
    b.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (surjective_pairComparison_comp_snd_trajectoryComparison hφp hφa hφr h₀ h hf₀ hpa hy₀ hz₀)
        (finrank_ker_pairComparison_comp_snd_trajectoryComparison
          (surjective_pairComparison_comp_snd_trajectoryComparison hφp hφa hφr h₀ h hf₀ hpa hy₀
            hz₀) hpa har)
        φr.finrank_negativeWeight_fun
        (Orientation.reindex ℝ _ (finCongr (by omega)) op) or ↔
      0 < (hX₀.trajectorySign φp φa op oa hpa y₀ * hX₀.pairSign hX₁ φa φr oa or har z₀ : ℝ) *
        mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ (b 0)) := by
  have hA := bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀
  have hB := bijective_pairComparison hφa hφr h hf₀ har hz₀
  obtain ⟨u₁, hu₁, h₁⟩ := exists_trajectorySign_eq_and_map_eq (op := op) (oq := oa) (hpq := hpa) hA
  obtain ⟨u₂, hu₂, h₂⟩ := exists_pairSign_eq_and_map_eq (op := oa) (oq := or) (hpq := har) hB
  -- Read the two signs as the units by which the comparison maps of the trajectory and of the
  -- point carry the orientations, with the indices recast to that of `r`.
  have h₁' : Orientation.map _ (LinearEquiv.ofBijective _ hA)
      (Orientation.reindex ℝ _ (finCongr (by omega)) op) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₁ •
        (Basis.singleton (Fin 1) ℝ).orientation.prod
          (Orientation.reindex ℝ _ (finCongr har) oa) (finrank_self ℝ)
          (φa.finrank_negativeWeight_fun.trans har) := by
    rw [Orientation.map_reindex, h₁, MorseChart.trajectoryTargetOrientation_def,
      Orientation.reindex_units_smul, Orientation.reindex_finCongr_reindex_finCongr,
      Orientation.prod_reindex_finCongr_right]
  have h₂' : Orientation.map _ (LinearEquiv.ofBijective _ hB)
      (Orientation.reindex ℝ _ (finCongr har) oa) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u₂ • or := by
    rw [Orientation.map_reindex, h₂, Orientation.reindex_units_smul,
      Orientation.reindex_finCongr_reindex_finCongr, finCongr_refl, Orientation.reindex_refl,
      Equiv.refl_apply]
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_comp_snd_iff _ _
    (fun _ ↦ by simp [LinearEquiv.ofBijective_apply]) _ _ _ _ _ _ h₁' h₂', hu₁, hu₂]
  simp

/-- **The orientation of the intersection near a configuration broken at the source.** Let `X₀`
be Morse–Smale, forming a Morse–Smale pair with `X₁`, and `p`, `a`, `r` critical points with
`ind p = ind a + 1` and `ind a = ind r`, so that `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` is one-dimensional,
oriented by `TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`. Let `y₀` be a point of
a trajectory of `X₀` from `p` to `a`, `z₀` a point of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, and
`wₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(r)` points tending to `z₀` with `Φ_{-Tₙ} wₙ → y₀` for times
`Tₙ → ∞`. Let `vₙ ∈ Vp` tend to a vector `v₀` spanning the kernel of the limit
`C_{ar}(z₀) ∘ snd ∘ C_{pa}(y₀)`. Then eventually, whenever `vₙ` spans the tangent line of the
intersection at `wₙ`, read through the unstable frame, it is positive for the orientation of the
intersection exactly when `ε(y₀) ε(z₀) df₀ (F_p v₀) > 0`, where `ε(y₀)` is the sign of the
trajectory, `ε(z₀)` that of the point and `F_p` the unstable frame of `W^u_{X₀}(p)` at `y₀`. -/
theorem eventually_pairIntersectionOrientation_eq_iff_of_sourceBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ r)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n)) l (𝓝 y₀))
    {v : ι → Fin 1 → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v l (𝓝 fun i ↦ (b₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr (w n)))
      (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr (w n)).toLinearMap)),
      (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = v n i) →
      (hX₀.pairIntersectionOrientation hX₁ φp φr op or (by omega) (w n) hC = b.orientation ↔
        0 < (hX₀.trajectorySign φp φa op oa hpa y₀ * hX₀.pairSign hX₁ φa φr oa or har z₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ (b₀ 0))) := by
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_sourceBroken` computes.
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_pairComparison_of_sourceBroken hφp hφa hφr hf₀ hy₀ hz₀ hw hwl hT hy)
    (surjective_pairComparison_comp_snd_trajectoryComparison hφp hφa hφr h₀ h hf₀ hpa hy₀ hz₀) b₀
    hv φr.finrank_negativeWeight_fun (Orientation.reindex ℝ _ (finCongr (by omega)) op) or]
    with n hn hC b hb
  rw [eq_comm, pairIntersectionOrientation_def]
  exact (hn hC (finrank_ker_pairComparison hC (by omega)) b hb).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_sourceBroken hφp hφa hφr h₀ h hf₀ hpa har hy₀
      hz₀ op oa or b₀)

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
