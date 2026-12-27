/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Direction
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.OrientingCoordinates
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Breaking

/-!
# The orientation of a tree slice near broken trees, read through crossing times

Let `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` be pseudo-gradients adapted to Morse functions `f₀`, `f₁`,
`f₂`, `f₃`, `g` and `g'` on a compact manifold, Morse–Smale for trees, and `p`, `q`, `r` and `s`
critical points of `f₀`, `f₁`, `f₂` and `f₃` with `ind p = ind q + ind r + ind s`. The trees from
`p` to `q`, `r` and `s` then form a one-dimensional slice of `ℝ × M`, oriented by
`TauCeti.IsAdaptedPseudoGradient.morseTreeSliceOrientation`, whose ends of bounded length are trees
broken at the root or at one of the three leaves. This file turns the sign criteria of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Direction` into orders along the
slice near these ends. It is the analogue for trees of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.CrossingTime`.

Let `wₙ` be trees of the slice, along any filter, tending to the tree of a broken tree.

* **At the root.** Let the broken tree consist of a trajectory of `X₀` from `p` to `a`, through
  `y₀`, and a rigid tree `x₀` from `a`. If the points of the orbits of the root vertices of `wₙ` on
  a level `c₀` below `p` tend to that of the trajectory, then the times `σ` at which these orbits
  cross `c₀` tend to `-∞`, and near `wₙ` the function `-ε(y₀) ε(x₀) σ` increases along the oriented
  slice.
* **At a leaf.** Let the broken tree consist of a rigid tree `x₀` ending at a critical point `b` in
  place of a leaf, and a trajectory from `b` to that leaf, through `z₀`. If the points of the orbits
  of the starting vertices of the leaf of `wₙ` on a level above the leaf tend to that of the
  trajectory, then the crossing times `τ` tend to `+∞`, and near `wₙ` the function `κ ε(x₀) ε(z₀) τ`
  increases along the oriented slice, where `κ` is the Koszul sign `1`, `(-1) ^ ind q` or
  `(-1) ^ (ind q + ind r)` at the first, second or third leaf.

The orders are compared with functions increasing along the orientation of the slice
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.IsIncreasingAlongOrientation`), such as its
orienting coordinates.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`:

* `tendsto_and_eventually_mul_lt_iff_of_rootBroken`,
  `tendsto_and_eventually_mul_lt_iff_of_firstLeafBroken`,
  `tendsto_and_eventually_mul_lt_iff_of_secondLeafBroken`,
  `tendsto_and_eventually_mul_lt_iff_of_thirdLeafBroken`: near a broken tree the crossing times tend
  to `∓∞`, are continuous on the slice, and order it, up to the sign of the broken tree, as its
  orientation does.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (the boundary of the
  one-dimensional moduli spaces of metric trees with three leaves and its orientation).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the moduli spaces at their broken ends).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### Crossing times near a broken leaf -/

section Leaf

variable {f : M → ℝ} {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hZ : IsAdaptedPseudoGradient f Z)
  {W : Type*} [TopologicalSpace W] {V : W → M} (hV : Continuous V) {c : ℝ}
include hZ hV

/-- Let `V` be continuous and send `S` into the stable manifold of `r`, and `c` a level separating
`r` from the higher critical points. At a point `x` of `S` with `V x` above `c`, the crossing time
of `c` from `V` is continuous along `S`, and near `x` the orbits from `V` cross `c` with `f`
strictly decreasing. -/
private theorem continuousWithinAt_and_eventually_of_mapsTo_stableSet {r : M} (hrc : f r < c)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f r < f x → c < f x) {S : Set W}
    (hS : MapsTo V S (hZ.flow.stableSet r)) {x : W} (hx : x ∈ S) (hcx : c < f (V x)) :
    ContinuousWithinAt (fun y ↦ Flow.levelCrossingTime hZ.flow f c (V y)) S x ∧
      ∀ᶠ y in 𝓝[S] x, (StrictAnti fun t ↦ f (hZ.flow t (V y))) ∧ ∃ t, f (hZ.flow t (V y)) = c := by
  have hev : ∀ᶠ y in 𝓝[S] x, V y ∈ hZ.flow.stableSet r ∧ c < f (V y) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (((hZ.mdifferentiable.continuous.comp hV).tendsto x).eventually (lt_mem_nhds hcx))]
      with y hy hcy
    exact ⟨hS hy, hcy⟩
  exact ⟨(hZ.continuousOn_levelCrossingTime_stableSet hrc hgap _
      ⟨hS hx, hrc.trans hcx⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hV.continuousWithinAt, hev.mono fun y hy ↦ ⟨hy.1, hrc.trans hy.2⟩⟩),
    hev.mono fun y hy ↦ hZ.strictAnti_flow_and_exists_flow_eq_of_mem_stableSet hy.1 hrc hy.2⟩

/-- **Crossing times near a broken leaf.** Let `wₙ → x₀` with `V x₀` on the stable manifold of `b`,
and let the lower level points of `V wₙ` on a level `c < f b` tend to the level point of a point
`z₀` of a trajectory from `b` to `r`, below `b`. Then the orbits of `V wₙ`, eventually starting
above `c`, cross it at times tending to `∞` and at points tending to the level point of `z₀`. -/
private theorem tendsto_levelCrossingTime_of_leafBroken {b r : M} (hbr : b ≠ r) (hrc : f r < c)
    (hcb : c < f b) {x₀ : W} (hx₀ : V x₀ ∈ hZ.flow.stableSet b) {z₀ : M}
    (hz₀ : z₀ ∈ hZ.flow.unstableSet b ∩ hZ.flow.stableSet r) {ι : Type*} {l : Filter ι} {w : ι → W}
    (hw : Tendsto w l (𝓝 x₀))
    (hz : Tendsto (fun n ↦ hZ.lowerLevelPoint c (V (w n))) l (𝓝 (hZ.levelPoint c z₀))) :
    Tendsto (fun n ↦ Flow.levelCrossingTime hZ.flow f c (V (w n))) l atTop ∧
      Tendsto (fun n ↦ hZ.flow (Flow.levelCrossingTime hZ.flow f c (V (w n))) (V (w n))) l
        (𝓝 (hZ.levelPoint c z₀)) ∧ ∀ᶠ n in l, c < f (V (w n)) := by
  have hcont : Continuous f := hZ.mdifferentiable.continuous
  obtain ⟨hz₁, hz₁c⟩ := hZ.mapsTo_levelPoint hbr hrc hcb hz₀
  have hlt : c < f (V x₀) := hcb.trans_le
    (Flow.le_of_mem_stableSet_of_antitone hx₀ hcont.continuousAt (hZ.antitone_flow _))
  have hVw := (hV.tendsto x₀).comp hw
  have hev : ∀ᶠ n in l, c < f (V (w n)) := ((hcont.tendsto _).comp hVw).eventually (lt_mem_nhds hlt)
  have hz' := hz.congr' (hev.mono fun n hn ↦ by rw [hZ.lowerLevelPoint_of_lt hn, levelPoint_def])
  exact ⟨hZ.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hx₀ hz₁.1 (hz₁c.trans_lt hlt) hVw hz',
    hz', hev⟩

end Leaf

/-! ### Orders on the tree slice near broken trees -/

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'} {p q r s : M}
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {φr : MorseChart E f₂ r}
  {φs : MorseChart E f₃ s}

/-- Near a tree of nonzero length, the starting vertices of the three leaves are differentiable
functions of the tree. -/
private theorem eventually_mdifferentiableAt_leafStart {x₀ : ℝ × M} (ht : x₀.1 ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, x.1 ≠ 0 ∧
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (morseTreeFirstLeafStart hY) x ∧
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (morseTreeSecondLeafStart hY hY') x ∧
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (morseTreeThirdLeafStart hY') x := by
  obtain ⟨Φ₁, Φ₂, Φ₃, h₁, h₂, h₃, hΦ, -⟩ :=
    exists_eventually_morseTreeComparison_eq_prod hY hY hY hY hY hY' ht
  filter_upwards [hΦ.eventually_nhds, (isOpen_ne_fun continuous_fst continuous_const).mem_nhds ht]
    with x hx hxt
  exact ⟨hxt, (h₁.mdifferentiable one_ne_zero x).congr_of_eventuallyEq
      (hx.mono fun y hy ↦ hy.1.symm),
    (h₂.mdifferentiable one_ne_zero x).congr_of_eventuallyEq (hx.mono fun y hy ↦ hy.2.1.symm),
    (h₃.mdifferentiable one_ne_zero x).congr_of_eventuallyEq (hx.mono fun y hy ↦ hy.2.2.symm)⟩

namespace IsMorseSmaleTree

/-- **The crossing time orders the tree slice near a tree.** Let `G` be increasing along the
orientation of the one-dimensional tree slice, `x` a tree of nonzero length, and `V` a function
differentiable at `x`. Suppose that near `x` in the slice the orbits from `V` of a pseudo-gradient
adapted to `f` cross a level `c`, with `f` strictly decreasing along them, and that the positive
vectors at `x` are those along which `ε f ∘ Ψ_{σ x} ∘ V` increases, `σ` being the crossing time and
`ε = ±1`. Then near `x` the function `ε σ` orders the slice as `G x` does. -/
private theorem eventually_mul_levelCrossingTime_lt_iff
    {hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i)}
    {hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i)}
    {hφr : ∀ y ∈ φr.toChart.source,
      φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
        fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i)}
    {hφs : ∀ y ∈ φs.toChart.source,
      φs.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φs.toChart y (X₃ y)) =
        fun i ↦ -(φs.weight i * φs.coord (φs.toChart y) i)}
    {h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY'} {hf₀ : IsMorse 𝓘(ℝ, E) f₀}
    {o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
    {o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
    {o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r))}
    {o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}
    {hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}
    {G : ℝ × M → ℝ × M → ℝ}
    (hG : h.IsIncreasingAlongOrientation hφp hφq hφr hφs hf₀ o₀ o₁ o₂ o₃ hk G) {x : ℝ × M}
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : x.1 ≠ 0) {f : M → ℝ}
    {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hZ : IsAdaptedPseudoGradient f Z) {V : ℝ × M → M}
    (hV : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) V x) {c : ℝ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1)
    (hex : ∀ᶠ y in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] x,
      (StrictAnti fun t ↦ f (hZ.flow t (V y))) ∧ ∃ t, f (hZ.flow t (V y)) = c)
    (hdir : ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x))
      (e : Basis (Fin 1) ℝ (LinearMap.ker
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap)),
      e.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk
          x hC ↔
        0 < (ε : ℝ) * mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E))
          (f ∘ hZ.flow (Flow.levelCrossingTime hZ.flow f c (V x)) ∘ V) x
            ((e 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1,
              hX₀.unstableFrame φp x.2 (e 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).2)) :
    ∀ᶠ y in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] x,
      ((ε : ℝ) * Flow.levelCrossingTime hZ.flow f c (V x) <
          ε * Flow.levelCrossingTime hZ.flow f c (V y) ↔ G x x < G x y) ∧
        ((ε : ℝ) * Flow.levelCrossingTime hZ.flow f c (V y) <
          ε * Flow.levelCrossingTime hZ.flow f c (V x) ↔ G x y < G x x) := by
  have hC := surjective_morseTreeComparison hφp hφq hφr hφs h hf₀ hx
  obtain ⟨b, hb⟩ := exists_basis_orientation_eq o₀ o₁ o₂ o₃ hk hC
  have hFx : (f ∘ hZ.flow (Flow.levelCrossingTime hZ.flow f c (V x)) ∘ V) x = c :=
    Flow.apply_flow_levelCrossingTime (hex.self_of_nhdsWithin hx).2
  refine eventually_mul_lt_iff_and_of_mvfderiv_pos hφp hφq hφr hφs h hf₀ hk hx ht
    (κ := fun y ↦ Flow.levelCrossingTime hZ.flow f c (V y))
    (hZ.mdifferentiable.mdifferentiableAt.comp _
      (((hZ.contMDiff_flow_apply _).mdifferentiableAt (by simp)).comp _ hV))
    (hG.mdifferentiableAt hx) (b 0).property hε
    (by rw [mvfderiv_comp_prodMap_apply]; exact (hdir hC b).1 hb) (hG.mvfderiv_pos hx b hb) ?_
  -- `f ∘ Ψ_{σ x} ∘ V` exceeds its value `c` at `x` exactly at the trees crossing `c` later.
  filter_upwards [hex] with y ⟨hanti, hcross⟩
  rw [hFx, Function.comp_apply, Function.comp_apply]
  exact ⟨Flow.lt_levelCrossingTime_iff hanti hcross, Flow.levelCrossingTime_lt_iff hanti hcross⟩

section Broken

variable
  {hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i)}
  {hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i)}
  {hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i)}
  {hφs : ∀ y ∈ φs.toChart.source,
    φs.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φs.toChart y (X₃ y)) =
      fun i ↦ -(φs.weight i * φs.coord (φs.toChart y) i)}
  (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  {o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r))}
  {o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}
  {G : ℝ × M → ℝ × M → ℝ} {ι : Type*} {l : Filter ι} {w : ι → ℝ × M} {x₀ : ℝ × M} {c : ℝ}

/-- **Near a tree broken at the root, the crossing time orders the tree slice.** Let `ind p = ind a
+ 1 = ind q + ind r + ind s`, `y₀` a point of a trajectory of `X₀` from `p` to `a`, and `x₀` a rigid
tree from `a` to `q`, `r` and `s`, and let `ε` be the opposite of the product of their signs. Let `c
< f₀ p` be a level above the lower critical points, and `wₙ` trees from `p` to `q`, `r` and `s`
tending to `x₀`, such that the points of the orbits of their root vertices on the level `c` tend to
that of the orbit of `y₀`. Then the times `σ` at which these orbits cross `c` tend to `-∞`, and
eventually `σ` is continuous on the tree slice at `wₙ` and `ε σ` orders the slice near `wₙ` as
functions `G` increasing along its orientation do. -/
theorem tendsto_and_eventually_mul_lt_iff_of_rootBroken {a : M} {φa : MorseChart E f₀ a}
    (hφa : ∀ y ∈ φa.toChart.source,
      φa.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φa.toChart y (X₀ y)) =
        fun i ↦ -(φa.weight i * φa.coord (φa.toChart y) i))
    (h₀ : hX₀.IsMorseSmale)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (hG : h.IsIncreasingAlongOrientation hφp hφq hφr hφs hf₀ o₀ o₁ o₂ o₃ (by omega) G)
    (hcp : c < f₀ p) (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c) {y₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a q r s) (hw : Tendsto w l (𝓝 x₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (hy : Tendsto (fun n ↦ hX₀.upperLevelPoint c (w n).2) l (𝓝 (hX₀.levelPoint c y₀))) {ε : ℤ}
    (hε : ε = -(hX₀.trajectorySign φp φa o₀ oa hpa y₀ *
      hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φa φq φr φs oa o₁ o₂ o₃ hind x₀))
    {σ : ℝ × M → ℝ} (hσ : ∀ x, σ x = Flow.levelCrossingTime hX₀.flow f₀ c x.2) :
    Tendsto (fun n ↦ σ (w n)) l atBot ∧
      ∀ᶠ n in l, ContinuousWithinAt σ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (w n) ∧
        ∀ᶠ y in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] (w n),
          ((ε : ℝ) * σ (w n) < ε * σ y ↔ G (w n) (w n) < G (w n) y) ∧
            ((ε : ℝ) * σ y < ε * σ (w n) ↔ G (w n) y < G (w n) (w n)) := by
  obtain rfl := funext hσ
  have hcont : Continuous f₀ := hX₀.mdifferentiable.continuous
  obtain ⟨hpa', hac⟩ := hX₀.ne_and_apply_lt_of_manifoldMorseIndex_eq_add_one hgap hpa hy₀
  obtain ⟨hy₁, hy₁c⟩ := hX₀.mapsTo_levelPoint hpa' hac hcp hy₀
  have hxa := (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx₀).1
  have hxc : f₀ x₀.2 < c := (Flow.le_of_mem_unstableSet_of_antitone hxa hcont.continuousAt
    (hX₀.antitone_flow _)).trans_lt hac
  have hw₂ : Tendsto (fun n ↦ (w n).2) l (𝓝 x₀.2) := (continuous_snd.tendsto x₀).comp hw
  have hev : ∀ᶠ n in l, f₀ (w n).2 < c :=
    ((hcont.tendsto _).comp hw₂).eventually (gt_mem_nhds hxc)
  -- The orbits of the root vertices, followed backwards, reach the level `c` near `y₀`.
  have hy' := hy.congr' (hev.mono fun n hn ↦ by rw [hX₀.upperLevelPoint_of_lt hn, levelPoint_def])
  have hσ : Tendsto (fun n ↦ Flow.levelCrossingTime hX₀.flow f₀ c (w n).2) l atBot :=
    tendsto_neg_atTop_iff.1 (hX₀.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hy₁.2 hxa
      (by rw [hy₁c]; exact hxc) hy' (by simpa only [Flow.map_neg_apply_map] using hw₂))
  refine ⟨hσ, ?_⟩
  have ht := h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind.le hx₀
  have hdir := eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_rootBroken hφp hφa
    hφq hφr hφs h₀ h hf₀ hpa hind hy₁ hx₀ o₀ oa o₁ o₂ o₃ hw hwl (tendsto_neg_atBot_atTop.comp hσ)
    (by simpa only [comp_apply, neg_neg] using hy')
  rw [levelPoint_def, trajectorySign_flow hφp hφa h₀ hf₀ hy₀] at hdir
  filter_upwards [hev, hwl, hdir, hw.eventually ((isOpen_ne_fun continuous_fst
    continuous_const).mem_nhds ht)] with n hnc hnS hnd hnt
  -- Near `wₙ`, the root vertices of the trees lie on `W^u(p)` below the level `c`.
  have hnear : ∀ᶠ y in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] (w n),
      y.2 ∈ hX₀.flow.unstableSet p ∧ f₀ y.2 < c := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (((hcont.comp continuous_snd).tendsto (w n)).eventually (gt_mem_nhds hnc))] with y hy hyc
    exact ⟨(mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy).1, hyc⟩
  refine ⟨(hX₀.continuousOn_levelCrossingTime_unstableSet hcp hgap _
      ⟨(hnear.self_of_nhdsWithin hnS).1, hnc.trans hcp⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨continuous_snd.continuousWithinAt, hnear.mono fun y hy ↦ ⟨hy.1, hy.2.trans hcp⟩⟩),
    eventually_mul_levelCrossingTime_lt_iff hG hnS hnt hX₀ mdifferentiableAt_snd ?_
      (hnear.mono fun y hy ↦
        hX₀.strictAnti_flow_and_exists_flow_eq_of_mem_unstableSet hy.1 hcp hy.2) fun hC e ↦ ?_⟩
  · rcases trajectorySign_eq_one_or_eq_neg_one hφp hφa h₀ hf₀ (op := o₀) (oq := oa) (hpq := hpa) hy₀
      with hs₁ | hs₁ <;>
      rcases h.morseTreeSign_eq_one_or_eq_neg_one hφa hφq hφr hφs hf₀ (o₀ := oa) (o₁ := o₁)
        (o₂ := o₂) (o₃ := o₃) (hind := hind) hx₀ with hs₂ | hs₂ <;> simp [hε, hs₁, hs₂]
  · simp only [comp_apply, neg_neg] at hnd
    exact (hnd hC e).trans (Iff.of_eq (congrArg₂ (0 < · * ·) (by simp [hε])
      (mvfderiv_comp_snd_apply (I := 𝓘(ℝ)) (J := 𝓘(ℝ, E))
        (f₀ ∘ hX₀.flow (Flow.levelCrossingTime hX₀.flow f₀ c (w n).2)) (w n)
        ((e 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1, (hX₀.unstableFrame φp (w n).2
          (e 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).2 : E))).symm))

/-- **Near a tree broken at the first leaf, the crossing time orders the tree slice.** Let `ind p =
ind q + ind r + ind s` and `ind b = ind q + 1`, `x₀` a rigid tree from `p` to `b`, `r` and `s`, and
`z₀` a point of a trajectory of `X₁` from `b` to `q`, and let `ε` be the product of their signs. Let
`c > f₁ q` be a level below the higher critical points, and `wₙ` trees from `p` to `q`, `r` and `s`
tending to `x₀`, such that the points of the orbits of the starting vertices of their first leaves
on the level `c` tend to that of the orbit of `z₀`. Then the times `σ` at which these orbits cross
`c` tend to `∞`, and eventually `σ` is continuous on the tree slice at `wₙ` and `ε σ` orders the
slice near `wₙ` as functions `G` increasing along its orientation do. -/
theorem tendsto_and_eventually_mul_lt_iff_of_firstLeafBroken {b : M} {φb : MorseChart E f₁ b}
    (hφb : ∀ y ∈ φb.toChart.source,
      φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₁ y)) =
        fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
    (h₁ : hX₁.IsMorseSmale) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (hG : h.IsIncreasingAlongOrientation hφp hφq hφr hφs hf₀ o₀ o₁ o₂ o₃ (by omega) G)
    (hc : f₁ q < c) (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c < f₁ x)
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s) {z₀ : M}
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q) (hw : Tendsto w l (𝓝 x₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (hz : Tendsto (fun n ↦ hX₁.lowerLevelPoint c (morseTreeFirstLeafStart hY (w n))) l
      (𝓝 (hX₁.levelPoint c z₀))) {ε : ℤ}
    (hε : ε = (hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φb φr φs o₀ ob o₂ o₃ hind x₀ *
        hX₁.trajectorySign φb φq ob o₁ hb z₀))
    {σ : ℝ × M → ℝ}
    (hσ : ∀ x, σ x = Flow.levelCrossingTime hX₁.flow f₁ c (morseTreeFirstLeafStart hY x)) :
    Tendsto (fun n ↦ σ (w n)) l atTop ∧
      ∀ᶠ n in l, ContinuousWithinAt σ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (w n) ∧
        ∀ᶠ y in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] (w n),
          ((ε : ℝ) * σ (w n) < ε * σ y ↔ G (w n) (w n) < G (w n) y) ∧
            ((ε : ℝ) * σ y < ε * σ (w n) ↔ G (w n) y < G (w n) (w n)) := by
  obtain rfl := funext hσ
  have hV := continuous_morseTreeFirstLeafStart hY
  obtain ⟨hb', hcb⟩ := hX₁.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap hb hz₀
  have hz₁ := (hX₁.mapsTo_levelPoint hb' hc hcb hz₀).1
  obtain ⟨hτ, hz', hev⟩ := hX₁.tendsto_levelCrossingTime_of_leafBroken hV hb' hc hcb
    (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx₀).2.1 hz₀ hw hz
  refine ⟨hτ, ?_⟩
  have hdir := eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_firstLeafBroken
    hφp hφb hφq hφr hφs h₁ h hf₀ hf₁ hind hb hx₀ hz₁ o₀ o₁ o₂ o₃ ob hw hwl hτ hz'
  rw [levelPoint_def, trajectorySign_flow hφb hφq h₁ hf₁ hz₀] at hdir
  filter_upwards [hev, hwl, hdir, hw.eventually (eventually_mdifferentiableAt_leafStart (hY := hY)
    (hY' := hY') (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind.le hx₀))] with n hnc hnS hnd hnt
  obtain ⟨hκ, hex⟩ := hX₁.continuousWithinAt_and_eventually_of_mapsTo_stableSet hV hc hgap
    (fun y hy ↦ (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy).2.1) hnS hnc
  refine ⟨hκ, eventually_mul_levelCrossingTime_lt_iff hG hnS hnt.1 hX₁ hnt.2.1 ?_ hex
    fun hC e ↦ ?_⟩
  · rcases h.morseTreeSign_eq_one_or_eq_neg_one hφp hφb hφr hφs hf₀ (o₀ := o₀) (o₁ := ob)
        (o₂ := o₂) (o₃ := o₃) (hind := hind) hx₀ with hs₁ | hs₁ <;>
      rcases trajectorySign_eq_one_or_eq_neg_one hφb hφq h₁ hf₁ (op := ob) (oq := o₁)
        (hpq := hb) hz₀ with hs₂ | hs₂ <;> simp [hε, hs₁, hs₂]
  · exact (hnd hC e).trans (Iff.of_eq (congrArg (0 < · * _) (by simp [hε])))

/-- **Near a tree broken at the second leaf, the crossing time orders the tree slice.** Let `ind p =
ind q + ind r + ind s` and `ind b = ind r + 1`, `x₀` a rigid tree from `p` to `q`, `b` and `s`, and
`z₀` a point of a trajectory of `X₂` from `b` to `r`, and let `ε` be `(-1) ^ ind q` times the
product of their signs. Let `c > f₂ r` be a level below the higher critical points, and `wₙ` trees
from `p` to `q`, `r` and `s` tending to `x₀`, such that the points of the orbits of the starting
vertices of their second leaves on the level `c` tend to that of the orbit of `z₀`. Then the times
`σ` at which these orbits cross `c` tend to `∞`, and eventually `σ` is continuous on the tree slice
at `wₙ` and `ε σ` orders the slice near `wₙ` as functions `G` increasing along its orientation do.
-/
theorem tendsto_and_eventually_mul_lt_iff_of_secondLeafBroken {b : M} {φb : MorseChart E f₂ b}
    (hφb : ∀ y ∈ φb.toChart.source,
      φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₂ y)) =
        fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
    (h₂ : hX₂.IsMorseSmale) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ b + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hb : manifoldMorseIndex 𝓘(ℝ, E) f₂ b = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ b)))
    (hG : h.IsIncreasingAlongOrientation hφp hφq hφr hφs hf₀ o₀ o₁ o₂ o₃ (by omega) G)
    (hc : f₂ r < c) (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c < f₂ x)
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q b s) {z₀ : M}
    (hz₀ : z₀ ∈ hX₂.flow.unstableSet b ∩ hX₂.flow.stableSet r) (hw : Tendsto w l (𝓝 x₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (hz : Tendsto (fun n ↦ hX₂.lowerLevelPoint c (morseTreeSecondLeafStart hY hY' (w n))) l
      (𝓝 (hX₂.levelPoint c z₀))) {ε : ℤ}
    (hε : ε = (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
      (hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φb φs o₀ o₁ ob o₃ hind x₀ *
        hX₂.trajectorySign φb φr ob o₂ hb z₀))
    {σ : ℝ × M → ℝ}
    (hσ : ∀ x, σ x = Flow.levelCrossingTime hX₂.flow f₂ c (morseTreeSecondLeafStart hY hY' x)) :
    Tendsto (fun n ↦ σ (w n)) l atTop ∧
      ∀ᶠ n in l, ContinuousWithinAt σ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (w n) ∧
        ∀ᶠ y in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] (w n),
          ((ε : ℝ) * σ (w n) < ε * σ y ↔ G (w n) (w n) < G (w n) y) ∧
            ((ε : ℝ) * σ y < ε * σ (w n) ↔ G (w n) y < G (w n) (w n)) := by
  obtain rfl := funext hσ
  have hV := continuous_morseTreeSecondLeafStart hY hY'
  obtain ⟨hb', hcb⟩ := hX₂.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap hb hz₀
  have hz₁ := (hX₂.mapsTo_levelPoint hb' hc hcb hz₀).1
  obtain ⟨hτ, hz', hev⟩ := hX₂.tendsto_levelCrossingTime_of_leafBroken hV hb' hc hcb
    (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx₀).2.2.1 hz₀ hw hz
  refine ⟨hτ, ?_⟩
  have hdir := eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_secondLeafBroken
    hφp hφq hφb hφr hφs h₂ h hf₀ hf₂ hind hb hx₀ hz₁ o₀ o₁ o₂ o₃ ob hw hwl hτ hz'
  rw [levelPoint_def, trajectorySign_flow hφb hφr h₂ hf₂ hz₀] at hdir
  filter_upwards [hev, hwl, hdir, hw.eventually (eventually_mdifferentiableAt_leafStart (hY := hY)
    (hY' := hY') (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind.le hx₀))] with n hnc hnS hnd hnt
  obtain ⟨hκ, hex⟩ := hX₂.continuousWithinAt_and_eventually_of_mapsTo_stableSet hV hc hgap
    (fun y hy ↦ (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy).2.2.1) hnS hnc
  refine ⟨hκ, eventually_mul_levelCrossingTime_lt_iff hG hnS hnt.1 hX₂ hnt.2.2.1 ?_ hex
    fun hC e ↦ ?_⟩
  · rcases neg_one_pow_eq_or ℤ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q) with hs₀ | hs₀ <;>
      rcases h.morseTreeSign_eq_one_or_eq_neg_one hφp hφq hφb hφs hf₀ (o₀ := o₀) (o₁ := o₁)
        (o₂ := ob) (o₃ := o₃) (hind := hind) hx₀ with hs₁ | hs₁ <;>
      rcases trajectorySign_eq_one_or_eq_neg_one hφb hφr h₂ hf₂ (op := ob) (oq := o₂)
        (hpq := hb) hz₀ with hs₂ | hs₂ <;> simp [hε, hs₀, hs₁, hs₂]
  · exact (hnd hC e).trans (Iff.of_eq (congrArg (0 < · * _) (by simp [hε, mul_assoc])))

/-- **Near a tree broken at the third leaf, the crossing time orders the tree slice.** Let `ind p =
ind q + ind r + ind s` and `ind b = ind s + 1`, `x₀` a rigid tree from `p` to `q`, `r` and `b`, and
`z₀` a point of a trajectory of `X₃` from `b` to `s`, and let `ε` be `(-1) ^ (ind q + ind r)` times
the product of their signs. Let `c > f₃ s` be a level below the higher critical points, and `wₙ`
trees from `p` to `q`, `r` and `s` tending to `x₀`, such that the points of the orbits of the
starting vertices of their third leaves on the level `c` tend to that of the orbit of `z₀`. Then the
times `σ` at which these orbits cross `c` tend to `∞`, and eventually `σ` is continuous on the tree
slice at `wₙ` and `ε σ` orders the slice near `wₙ` as functions `G` increasing along its orientation
do. -/
theorem tendsto_and_eventually_mul_lt_iff_of_thirdLeafBroken {b : M} {φb : MorseChart E f₃ b}
    (hφb : ∀ y ∈ φb.toChart.source,
      φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₃ y)) =
        fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
    (h₃ : hX₃.IsMorseSmale) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ b)
    (hb : manifoldMorseIndex 𝓘(ℝ, E) f₃ b = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1)
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ b)))
    (hG : h.IsIncreasingAlongOrientation hφp hφq hφr hφs hf₀ o₀ o₁ o₂ o₃ (by omega) G)
    (hc : f₃ s < c) (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c < f₃ x)
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r b) {z₀ : M}
    (hz₀ : z₀ ∈ hX₃.flow.unstableSet b ∩ hX₃.flow.stableSet s) (hw : Tendsto w l (𝓝 x₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (hz : Tendsto (fun n ↦ hX₃.lowerLevelPoint c (morseTreeThirdLeafStart hY' (w n))) l
      (𝓝 (hX₃.levelPoint c z₀))) {ε : ℤ}
    (hε : ε = (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) *
      (hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φb o₀ o₁ o₂ ob hind x₀ *
        hX₃.trajectorySign φb φs ob o₃ hb z₀))
    {σ : ℝ × M → ℝ}
    (hσ : ∀ x, σ x = Flow.levelCrossingTime hX₃.flow f₃ c (morseTreeThirdLeafStart hY' x)) :
    Tendsto (fun n ↦ σ (w n)) l atTop ∧
      ∀ᶠ n in l, ContinuousWithinAt σ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (w n) ∧
        ∀ᶠ y in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] (w n),
          ((ε : ℝ) * σ (w n) < ε * σ y ↔ G (w n) (w n) < G (w n) y) ∧
            ((ε : ℝ) * σ y < ε * σ (w n) ↔ G (w n) y < G (w n) (w n)) := by
  obtain rfl := funext hσ
  have hV := continuous_morseTreeThirdLeafStart hY'
  obtain ⟨hb', hcb⟩ := hX₃.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap hb hz₀
  have hz₁ := (hX₃.mapsTo_levelPoint hb' hc hcb hz₀).1
  obtain ⟨hτ, hz', hev⟩ := hX₃.tendsto_levelCrossingTime_of_leafBroken hV hb' hc hcb
    (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx₀).2.2.2 hz₀ hw hz
  refine ⟨hτ, ?_⟩
  have hdir := eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_thirdLeafBroken
    hφp hφq hφr hφb hφs h₃ h hf₀ hf₃ hind hb hx₀ hz₁ o₀ o₁ o₂ o₃ ob hw hwl hτ hz'
  rw [levelPoint_def, trajectorySign_flow hφb hφs h₃ hf₃ hz₀] at hdir
  filter_upwards [hev, hwl, hdir, hw.eventually (eventually_mdifferentiableAt_leafStart (hY := hY)
    (hY' := hY') (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind.le hx₀))] with n hnc hnS hnd hnt
  obtain ⟨hκ, hex⟩ := hX₃.continuousWithinAt_and_eventually_of_mapsTo_stableSet hV hc hgap
    (fun y hy ↦ (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy).2.2.2) hnS hnc
  refine ⟨hκ, eventually_mul_levelCrossingTime_lt_iff hG hnS hnt.1 hX₃ hnt.2.2.2 ?_ hex
    fun hC e ↦ ?_⟩
  · rcases neg_one_pow_eq_or ℤ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r) with hs₀ | hs₀ <;>
      rcases h.morseTreeSign_eq_one_or_eq_neg_one hφp hφq hφr hφb hf₀ (o₀ := o₀) (o₁ := o₁)
        (o₂ := o₂) (o₃ := ob) (hind := hind) hx₀ with hs₁ | hs₁ <;>
      rcases trajectorySign_eq_one_or_eq_neg_one hφb hφs h₃ hf₃ (op := ob) (oq := o₃)
        (hpq := hb) hz₀ with hs₂ | hs₂ <;> simp [hε, hs₀, hs₁, hs₂]
  · exact (hnd hC e).trans (Iff.of_eq (congrArg (0 < · * _) (by simp [hε, mul_assoc])))

end Broken

end IsMorseSmaleTree

end IsAdaptedPseudoGradient

end TauCeti
