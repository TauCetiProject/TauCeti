/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.EndSign
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Direction
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.OrientingCoordinates
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Breaking

/-!
# The signs of the ends of the one-dimensional tree slices

Let `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` be pseudo-gradients adapted to functions `f₀`, `f₁`, `f₂`,
`f₃`, `g` and `g'` on a compact boundaryless manifold, Morse–Smale for trees
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`), and let `p`, `q`, `r` and `s` be critical
points of `f₀`, `f₁`, `f₂` and `f₃` with `ind p = ind q + ind r + ind s`. The metric flow trees from
`p` to `q`, `r` and `s` form a one-dimensional tree slice, oriented by
`TauCeti.IsAdaptedPseudoGradient.morseTreeSliceOrientation`. Let `K` be a space with a map `π` to
`ℝ × M`, and `y` a point of `K` near which `π` takes the other points to trees, as in a
compactification of the tree slice. This file computes the sign of the end `y`
(`TauCeti.IsEndSign`), for coordinates of the tree slice increasing along its orientation.

**Broken trees.** Suppose that `π y` is the rigid tree of a tree broken at the root or at a leaf,
and that near `y` the trees `π w` follow the broken trajectory. The time `κ` at which the orbit
through the root vertex of `π w`, or through the vertex at which the leaf starts, crosses a level
just below `f₀ p`, or just above the end of the leaf, tends to `-∞`, or to `∞`, as `w → y`. The
value of the function of the trajectory at a fixed time decreases along the flow, so nearby trees
are ordered by their crossing times like by their values at the crossing time of one of them. The
derivative of that value along the orientation has the sign computed in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Direction`. So `κ` orients the tree
slice near `y`, up to that sign, and `y` has as sign the product of the signs of its trajectory and
of its rigid tree, with the Koszul sign of the leaf.

**Trees of extremal length.** Suppose that `π y` is a tree of nonzero length `t` at which the
comparison map restricts to an isomorphism at fixed length. The length, times the sign of `π y` at
fixed length, increases along the orientation. So if `t` is the maximal length near `y`, the end `y`
has the sign of `π y` at fixed length, and if `t` is the minimal length, the opposite sign.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isEndSign_of_rootBroken`, `isEndSign_of_firstLeafBroken`, `isEndSign_of_secondLeafBroken`,
  `isEndSign_of_thirdLeafBroken`: the signs of the trees broken at the root and at the leaves.
* `isEndSign_morseTreeFixedLengthSign`: the signs of the ends of maximal and of minimal length.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (the orientations of
  the moduli spaces of metric trees with three leaves and the signs of their ends).
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the signs of the boundary points of an oriented one-manifold).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

/-! ### Crossing times near a broken end -/

section Crossing

variable {φ : M → ℝ} {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hZ : IsAdaptedPseudoGradient φ Z)
  {S : Set (ℝ × M)} {V : ℝ × M → M} (hV : Continuous V) {b b' : M} {c : ℝ}
  {α : Type*} {l : Filter α} {u : α → ℝ × M} {x₀ : ℝ × M} {a₁ : M}

include hV in
/-- **Crossing times at a breaking leaf.** Let the orbits of `Z` through `V y`, for `y ∈ S`, end at
`b`, and let the points `u n` of `S` tend to `x₀`, where the orbit of `V x₀` ends at a point `b'`
above a level `c` just above `b`, while the points of the orbits of `V (u n)` on the level `c` tend
to a point `a₁` leaving `b'`. Then these orbits cross the level at times tending to `∞`, and the
crossing time is continuous along `S` near `u n`, where all orbits cross the level. -/
private theorem tendsto_levelCrossingTime_of_leaf (hbc : φ b < c) (hcb' : c < φ b')
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) φ, φ b < φ x → c < φ x)
    (hVS : ∀ y ∈ S, V y ∈ hZ.flow.stableSet b) (hx₀ : V x₀ ∈ hZ.flow.stableSet b')
    (ha₁ : a₁ ∈ hZ.flow.unstableSet b') (ha₁c : φ a₁ = c) (hu : Tendsto u l (𝓝 x₀))
    (huS : ∀ᶠ n in l, u n ∈ S)
    (hlim : Tendsto (fun n ↦ hZ.lowerLevelPoint c (V (u n))) l (𝓝 a₁)) :
    let κ := fun y ↦ Flow.levelCrossingTime hZ.flow φ c (V y)
    Tendsto (fun n ↦ κ (u n)) l atTop ∧
      Tendsto (fun n ↦ hZ.flow (κ (u n)) (V (u n))) l (𝓝 a₁) ∧
      ∀ᶠ n in l, ContinuousWithinAt κ S (u n) ∧ ∀ᶠ y in 𝓝[S] u n,
        (StrictAnti fun t ↦ φ (hZ.flow t (V y))) ∧ ∃ t, φ (hZ.flow t (V y)) = c := by
  intro κ
  have hcont : Continuous φ := hZ.mdifferentiable.continuous
  have hO : IsOpen {y | c < φ (V y)} := isOpen_lt continuous_const (hcont.comp hV)
  have hxc : c < φ (V x₀) := hcb'.trans_le
    (Flow.le_of_mem_stableSet_of_antitone hx₀ hcont.continuousAt (hZ.antitone_flow _))
  have huO : ∀ᶠ n in l, c < φ (V (u n)) := hu.eventually (hO.mem_nhds hxc)
  have hflow : Tendsto (fun n ↦ hZ.flow (κ (u n)) (V (u n))) l (𝓝 a₁) :=
    hlim.congr' (huO.mono fun n hn ↦ by rw [hZ.lowerLevelPoint_of_lt hn, levelPoint_def])
  refine ⟨hZ.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hx₀ ha₁ (by rwa [ha₁c])
    ((hV.tendsto x₀).comp hu) hflow, hflow, ?_⟩
  filter_upwards [huO, huS] with n hn hnS
  have hev : ∀ᶠ y in 𝓝[S] u n, y ∈ S ∧ c < φ (V y) :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (hO.mem_nhds hn))
  refine ⟨?_, hev.mono fun y hy ↦
    hZ.strictAnti_flow_and_exists_flow_eq_of_mem_stableSet (hVS y hy.1) hbc hy.2⟩
  exact ((hZ.continuousOn_levelCrossingTime_stableSet hbc hgap _
    ⟨hVS _ hnS, hbc.trans hn⟩).comp (s := {y | y ∈ S ∧ c < φ (V y)}) hV.continuousWithinAt
      fun y hy ↦ ⟨hVS y hy.1, hbc.trans hy.2⟩).mono_of_mem_nhdsWithin hev

/-- **Crossing times at the breaking root.** Let the second components of the points of `S` leave
`b`, and let the points `u n` of `S` tend to `x₀`, where `x₀.2` leaves a point `b'` below a level
`c` just below `b`, while the points of the orbits of `(u n).2` on the level `c` tend to a point
`a₁` ending at `b'`. Then these orbits cross the level at times tending to `-∞`, and the crossing
time is continuous along `S` near `u n`, where all orbits cross the level. -/
private theorem tendsto_levelCrossingTime_of_root (hcb : c < φ b) (hb'c : φ b' < c)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) φ, φ x < φ b → φ x < c)
    (hS : ∀ y ∈ S, y.2 ∈ hZ.flow.unstableSet b) (hx₀ : x₀.2 ∈ hZ.flow.unstableSet b')
    (ha₁ : a₁ ∈ hZ.flow.stableSet b') (ha₁c : φ a₁ = c) (hu : Tendsto u l (𝓝 x₀))
    (huS : ∀ᶠ n in l, u n ∈ S)
    (hlim : Tendsto (fun n ↦ hZ.upperLevelPoint c (u n).2) l (𝓝 a₁)) :
    let κ := fun y : ℝ × M ↦ Flow.levelCrossingTime hZ.flow φ c y.2
    Tendsto (fun n ↦ κ (u n)) l atBot ∧
      Tendsto (fun n ↦ hZ.flow (κ (u n)) (u n).2) l (𝓝 a₁) ∧
      ∀ᶠ n in l, ContinuousWithinAt κ S (u n) ∧ ∀ᶠ y in 𝓝[S] u n,
        (StrictAnti fun t ↦ φ (hZ.flow t y.2)) ∧ ∃ t, φ (hZ.flow t y.2) = c := by
  intro κ
  have hcont : Continuous φ := hZ.mdifferentiable.continuous
  have hO : IsOpen {y : ℝ × M | φ y.2 < c} :=
    isOpen_lt (hcont.comp continuous_snd) continuous_const
  have hxc : φ x₀.2 < c := (Flow.le_of_mem_unstableSet_of_antitone hx₀ hcont.continuousAt
    (hZ.antitone_flow _)).trans_lt hb'c
  have huO : ∀ᶠ n in l, φ (u n).2 < c := hu.eventually (hO.mem_nhds hxc)
  have hflow : Tendsto (fun n ↦ hZ.flow (κ (u n)) (u n).2) l (𝓝 a₁) :=
    hlim.congr' (huO.mono fun n hn ↦ by rw [hZ.upperLevelPoint_of_lt hn, levelPoint_def])
  refine ⟨tendsto_neg_atTop_iff.1 (hZ.tendsto_atTop_of_tendsto_flow_of_mem_stableSet ha₁ hx₀
    (by rwa [ha₁c]) hflow (by simpa only [Flow.map_neg_apply_map] using hu.snd_nhds)), hflow, ?_⟩
  filter_upwards [huO, huS] with n hn hnS
  have hev : ∀ᶠ y in 𝓝[S] u n, y ∈ S ∧ φ y.2 < c :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (hO.mem_nhds hn))
  refine ⟨?_, hev.mono fun y hy ↦
    hZ.strictAnti_flow_and_exists_flow_eq_of_mem_unstableSet (hS y hy.1) hcb hy.2⟩
  exact ((hZ.continuousOn_levelCrossingTime_unstableSet hcb hgap _
    ⟨hS _ hnS, hn.trans hcb⟩).comp (s := {y | y ∈ S ∧ φ y.2 < c}) continuous_snd.continuousWithinAt
      fun y hy ↦ ⟨hS y hy.1, hy.2.trans hcb⟩).mono_of_mem_nhdsWithin hev

end Crossing

/-! ### The signs of the ends -/

/-- The vertices at which the leaves of a tree start depend differentiably on the tree away from
length zero. -/
private theorem eventually_mdifferentiableAt_leafStart
    {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
    (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y') {x₀ : ℝ × M}
    (hx₀ : x₀.1 ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (morseTreeFirstLeafStart hY) x ∧
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (morseTreeSecondLeafStart hY hY') x ∧
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (morseTreeThirdLeafStart hY') x := by
  obtain ⟨Φ₁, Φ₂, Φ₃, h₁, h₂, h₃, heq, -⟩ := exists_eventually_morseTreeComparison_eq_prod
    (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂) (hX₃ := hX₃) (hY := hY) (hY' := hY') hx₀
  filter_upwards [heq.eventually_nhds] with x hx
  exact ⟨((h₁.mdifferentiable one_ne_zero) x).congr_of_eventuallyEq (hx.mono fun _ h ↦ h.1.symm),
    ((h₂.mdifferentiable one_ne_zero) x).congr_of_eventuallyEq (hx.mono fun _ h ↦ h.2.1.symm),
    ((h₃.mdifferentiable one_ne_zero) x).congr_of_eventuallyEq (hx.mono fun _ h ↦ h.2.2.symm)⟩

section EndSign

variable {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
  {p q r s : M} {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {φr : MorseChart E f₂ r}
  {φs : MorseChart E f₃ s}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφs : ∀ y ∈ φs.toChart.source,
    φs.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φs.toChart y (X₃ y)) =
      fun i ↦ -(φs.weight i * φs.coord (φs.toChart y) i))
  (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  {o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r))}
  {o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}
  {hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
    (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}
  {G : ↥(hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) → ℝ × M → ℝ}
  (hG : ∀ z : ↥(hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s),
    MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) (G z) z ∧
      ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z))
        (b : Basis (Fin 1) ℝ (LinearMap.ker
          (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z).toLinearMap)),
        b.orientation =
            hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk z hC →
          0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (G z) z).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (z : ℝ × M).2)) (b 0))
  {K : Type*} [TopologicalSpace K] {π : K → ℝ × M} {y : K} (hπ : ContinuousAt π y)
  (hnear : ∀ᶠ w in 𝓝[≠] y, π w ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
include hφp hφq hφr hφs h hf₀ hG

/-- A signed function `ε ρ` with positive derivative along the oriented tree slice at a tree `z` of
nonzero length orders the tree slice near `z` like the coordinate at `z`. -/
private theorem eventually_mul_lt_iff_and_of_forall_basis
    {z : ↥(hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)} (hz : (z : ℝ × M).1 ≠ 0) {ρ : ℝ × M → ℝ}
    (hρ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ρ z) {ε : ℝ}
    (hdir : ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z))
      (b : Basis (Fin 1) ℝ (LinearMap.ker
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs z).toLinearMap)),
      b.orientation =
          hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk z hC →
        0 < ε * mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) ρ z
          ((b 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1,
            hX₀.unstableFrame φp (z : ℝ × M).2 (b 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).2)) :
    ∀ᶠ w in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] z,
      (ε * ρ z < ε * ρ w ↔ G z z < G z w) ∧ (ε * ρ w < ε * ρ z ↔ G z w < G z z) := by
  have hC := h.surjective_morseTreeComparison hφp hφq hφr hφs hf₀ z.property
  obtain ⟨b, hb⟩ := exists_basis_orientation_eq_morseTreeSliceOrientation o₀ o₁ o₂ o₃ hk hC
  have hρ' : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) (ε • ρ) (z : ℝ × M) := hρ.const_smul ε
  have hpos := (hG z).2 hC b hb
  have hpos' : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (ε • ρ) (z : ℝ × M)).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (z : ℝ × M).2)) (b 0) := by
    rw [mvfderiv_comp_prodMap_apply, _root_.mvfderiv_const_smul]
    exact hdir hC b hb
  have hneg {F : ℝ × M → ℝ} {v : ℝ × ({i // φp.weight i < 0} → ℝ)}
      (hF : 0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) F (z : ℝ × M)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (z : ℝ × M).2)) v) :
      0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (-F) (z : ℝ × M)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame φp (z : ℝ × M).2)) (-v) := by
    rw [map_neg, mvfderiv_neg]
    exact hF.trans_eq (neg_neg _).symm
  filter_upwards [h.eventually_lt_iff_lt_of_mvfderiv_pos hφp hφq hφr hφs hf₀ hk z.property hz hρ'
      (hG z).1 (b 0).property hpos' hpos,
    h.eventually_lt_iff_lt_of_mvfderiv_pos hφp hφq hφr hφs hf₀ hk z.property hz hρ'.neg
      (hG z).1.neg (Submodule.neg_mem _ (b 0).property) (hneg hpos') (hneg hpos)] with w hw hw'
  exact ⟨hw, by simpa using hw'⟩

include hπ in
/-- **The sign of an end at which a crossing time tends to infinity.** Let `π y` be a point outside
the tree slice, of nonzero length, such that the points `π w`, for `w ≠ y` near `y`, are trees. Let
`κ` be the time at which the orbit of `Z` through `V` crosses a level, with `σ κ → -∞` at `y` for a
sign `σ`. If a vector of the kernel of the comparison map at `π w` is positive exactly when the
derivative along it of the value at the crossing time of `π w` has the sign `ε`, then the end `y`
has the sign `-(ε σ)`. -/
private theorem isEndSign_of_tendsto_levelCrossingTime {φ : M → ℝ}
    {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hZ : IsAdaptedPseudoGradient φ Z)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) {V : ℝ × M → M} {c : ℝ} {ε σ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hσ : σ = 1 ∨ σ = -1) (hy : π y ∉ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (hy₀ : (π y).1 ≠ 0)
    (hlim : Tendsto (fun w ↦ (σ : ℝ) * Flow.levelCrossingTime hZ.flow φ c (V (π w))) (𝓝[≠] y) atBot)
    (hκ : ∀ᶠ w in 𝓝[≠] y,
      ContinuousWithinAt (fun x ↦ Flow.levelCrossingTime hZ.flow φ c (V x))
          (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (π w) ∧
        ∀ᶠ x in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] π w,
          (StrictAnti fun t ↦ φ (hZ.flow t (V x))) ∧ ∃ t, φ (hZ.flow t (V x)) = c)
    (hV : ∀ᶠ x in 𝓝 (π y), MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) V x)
    (hdir : ∀ᶠ w in 𝓝[≠] y,
      ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (π w)))
        (b : Basis (Fin 1) ℝ (LinearMap.ker
          (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (π w)).toLinearMap)),
        b.orientation = hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃
            hk (π w) hC ↔
          0 < (ε : ℝ) * mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E))
            (φ ∘ hZ.flow (Flow.levelCrossingTime hZ.flow φ c (V (π w))) ∘ V) (π w)
              ((b 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1,
                hX₀.unstableFrame φp (π w).2 (b 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).2)) :
    IsEndSign π (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G y (-(ε * σ)) := by
  refine .escape (κ := fun x ↦ Flow.levelCrossingTime hZ.flow φ c (V x)) hy hε hσ hlim ?_
  have hπ' : Tendsto π (𝓝[≠] y) (𝓝 (π y)) := hπ.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hκ, hπ'.eventually hV, hdir,
    hπ'.eventually ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds hy₀)]
    with w ⟨hwc, hwS⟩ hwV hw hw₀
  refine ⟨hwc, fun hwmem ↦ ?_⟩
  have hflow (t : ℝ) : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) (hZ.flow t) :=
    (hZ.contMDiff_flow_uncurry.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hρ := ((hφ.mdifferentiable (by simp) _).comp _ (hflow (Flow.levelCrossingTime hZ.flow φ c
    (V (π w))) (V (π w)))).comp (π w) hwV
  filter_upwards [eventually_mul_lt_iff_and_of_forall_basis hφp hφq hφr hφs h hf₀ hG
    (z := ⟨π w, hwmem⟩) hw₀ hρ fun hC b hb ↦ (hw hC b).1 hb, hwS] with x hx hxS
  have hord (δ : ℝ) := Flow.pos_mul_apply_flow_levelCrossingTime_sub_iff
    (hwS.self_of_nhdsWithin hwmem).2 hxS.1 hxS.2 δ
  refine ⟨Iff.trans ?_ hx.1, Iff.trans ?_ hx.2⟩
  · simpa only [mul_sub, sub_pos, comp_apply] using (hord ε).symm
  · simpa only [neg_mul, mul_sub, sub_pos, neg_lt_neg_iff, comp_apply] using (hord (-ε)).symm

include hπ hnear in
/-- **The sign of a tree broken at the root** is the product of the signs of its trajectory and of
its rigid tree. -/
theorem isEndSign_of_rootBroken {a : M} {φa : MorseChart E f₀ a}
    (hφa : ∀ y ∈ φa.toChart.source,
      φa.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φa.toChart y (X₀ y)) =
        fun i ↦ -(φa.weight i * φa.coord (φa.toChart y) i))
    (h₀ : hX₀.IsMorseSmale)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    {y₀ : M} (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hx₀ : π y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a q r s) {c₀ : ℝ} (hc₀ : c₀ < f₀ p)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
    (hlim : Tendsto (fun w ↦ hX₀.upperLevelPoint c₀ (π w).2) (𝓝[≠] y)
      (𝓝 (hX₀.levelPoint c₀ y₀))) :
    IsEndSign π (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G y
      (hX₀.trajectorySign φp φa o₀ oa hpa y₀ *
        hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φa φq φr φs oa o₁ o₂ o₃ hind (π y)) := by
  have hπ' : Tendsto π (𝓝[≠] y) (𝓝 (π y)) := hπ.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨hpa', hac⟩ := hX₀.ne_and_apply_lt_of_manifoldMorseIndex_eq_add_one hgap hpa hy₀
  obtain ⟨ha₁, ha₁c⟩ := hX₀.mapsTo_levelPoint hpa' hac hc₀ hy₀
  have ha' := (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx₀).1
  obtain ⟨hκ, hy, hκc⟩ := hX₀.tendsto_levelCrossingTime_of_root hc₀ hac hgap
    (fun x hx ↦ (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx).1) ha' ha₁.2
    ha₁c hπ' hnear hlim
  have hdir := eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_rootBroken
    hφp hφa hφq hφr hφs h₀ h hf₀ hpa hind ha₁ hx₀ o₀ oa o₁ o₂ o₃ hπ' hnear
    (tendsto_neg_atBot_atTop.comp hκ) (by simpa using hy)
  rw [levelPoint_def, trajectorySign_flow hφp hφa h₀ hf₀ hy₀] at hdir
  have hsign : hX₀.trajectorySign φp φa o₀ oa hpa y₀ *
      hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φa φq φr φs oa o₁ o₂ o₃ hind (π y) = 1 ∨
      hX₀.trajectorySign φp φa o₀ oa hpa y₀ *
        hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φa φq φr φs oa o₁ o₂ o₃ hind (π y) = -1 := by
    rcases trajectorySign_eq_one_or_eq_neg_one hφp hφa h₀ hf₀ (op := o₀) (oq := oa) (hpq := hpa)
      hy₀ with h' | h' <;> rcases h.morseTreeSign_eq_one_or_eq_neg_one hφa hφq hφr hφs hf₀
        (o₀ := oa) (o₁ := o₁) (o₂ := o₂) (o₃ := o₃) (hind := hind) hx₀ with h'' | h'' <;>
      simp [h', h'']
  set η := hX₀.trajectorySign φp φa o₀ oa hpa y₀ *
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φa φq φr φs oa o₁ o₂ o₃ hind (π y)
  have key := isEndSign_of_tendsto_levelCrossingTime hφp hφq hφr hφs h hf₀ hG hπ hX₀
    hf₀.contMDiff (V := Prod.snd) (c := c₀) (ε := -η) (σ := 1) (by omega) (.inl rfl)
    (fun hy ↦ (Flow.disjoint_unstableSet hpa').notMem_of_mem_left
      (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy).1 ha')
    (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind.le hx₀) (by simpa using hκ) hκc
    (.of_forall fun _ ↦ mdifferentiableAt_snd) ?_
  · simpa using key
  filter_upwards [hdir] with w hw hC b
  have hd := mvfderiv_comp_snd_apply (I := 𝓘(ℝ)) (J := 𝓘(ℝ, E))
    (f₀ ∘ hX₀.flow (Flow.levelCrossingTime hX₀.flow f₀ c₀ (π w).2)) (π w)
    ((b 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).1,
      hX₀.unstableFrame φp (π w).2 (b 0 : ℝ × ({i // φp.weight i < 0} → ℝ)).2)
  refine (hw hC b).trans (Iff.trans ?_
    (iff_of_eq (congrArg (fun x : ℝ ↦ 0 < ((-η : ℤ) : ℝ) * x) hd.symm)))
  simp [η]

include hπ hnear in
/-- **The sign of a tree broken at the first leaf** is the product of the signs of its rigid
tree and of its trajectory. -/
theorem isEndSign_of_firstLeafBroken {b : M} {φb : MorseChart E f₁ b}
    (hφb : ∀ y ∈ φb.toChart.source,
      φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₁ y)) =
        fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
    (h₁ : hX₁.IsMorseSmale) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (hx₀ : π y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s) {z₀ : M}
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q) {c₁ : ℝ} (hc₁ : f₁ q < c₁)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
    (hlim : Tendsto (fun w ↦ hX₁.lowerLevelPoint c₁ (morseTreeFirstLeafStart hY (π w))) (𝓝[≠] y)
      (𝓝 (hX₁.levelPoint c₁ z₀))) :
    IsEndSign π (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G y
      (hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φb φr φs o₀ ob o₂ o₃ hind (π y) *
        hX₁.trajectorySign φb φq ob o₁ hb z₀) := by
  have hπ' : Tendsto π (𝓝[≠] y) (𝓝 (π y)) := hπ.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨hbs, hcb⟩ := hX₁.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap hb hz₀
  obtain ⟨ha₁, ha₁c⟩ := hX₁.mapsTo_levelPoint hbs hc₁ hcb hz₀
  have hb' := (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx₀).2.1
  have hx₀' := h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind.le hx₀
  obtain ⟨hκ, hz, hκc⟩ := hX₁.tendsto_levelCrossingTime_of_leaf
    (continuous_morseTreeFirstLeafStart hY) hc₁ hcb hgap
    (fun x hx ↦ (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx).2.1) hb'
    ha₁.1 ha₁c hπ' hnear hlim
  have hdir := eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_firstLeafBroken
    hφp hφb hφq hφr hφs h₁ h hf₀ hf₁ hind hb hx₀ ha₁ o₀ o₁ o₂ o₃ ob hπ' hnear hκ hz
  rw [levelPoint_def, trajectorySign_flow hφb hφq h₁ hf₁ hz₀] at hdir
  set η := hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φb φr φs o₀ ob o₂ o₃ hind (π y) *
    hX₁.trajectorySign φb φq ob o₁ hb z₀ with hη
  have hsign : η = 1 ∨ η = -1 := by
    rcases h.morseTreeSign_eq_one_or_eq_neg_one hφp hφb hφr hφs hf₀
        (o₀ := o₀) (o₁ := ob) (o₂ := o₂) (o₃ := o₃) (hind := hind) hx₀ with h₁' | h₁' <;>
    rcases trajectorySign_eq_one_or_eq_neg_one hφb hφq h₁ hf₁ (op := ob) (oq := o₁)
        (hpq := hb) hz₀ with h₂' | h₂' <;>
    simp [hη, h₁', h₂']
  have key := isEndSign_of_tendsto_levelCrossingTime hφp hφq hφr hφs h hf₀ hG hπ hX₁
    hf₁.contMDiff (V := morseTreeFirstLeafStart hY) (c := c₁) (ε := η) (σ := -1) hsign
    (.inr rfl) (fun hy ↦ (Flow.disjoint_stableSet hbs).notMem_of_mem_left hb'
      (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy).2.1) hx₀'
    (by simpa using hκ) hκc
    ((eventually_mdifferentiableAt_leafStart hX₀ hX₁ hX₂ hX₃ hY hY' hx₀').mono fun _ hx ↦ hx.1) ?_
  · simpa using key
  filter_upwards [hdir] with w hw hC b
  refine (hw hC b).trans (iff_of_eq (congrArg (fun x : ℝ ↦ 0 < x * _) ?_))
  simp [hη]

include hπ hnear in
/-- **The sign of a tree broken at the second leaf** is `(-1) ^ ind q` times the product of the
signs of its rigid tree and of its trajectory. -/
theorem isEndSign_of_secondLeafBroken {b : M} {φb : MorseChart E f₂ b}
    (hφb : ∀ y ∈ φb.toChart.source,
      φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₂ y)) =
        fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
    (h₂ : hX₂.IsMorseSmale) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ b + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hb : manifoldMorseIndex 𝓘(ℝ, E) f₂ b = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ b)))
    (hx₀ : π y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q b s) {z₀ : M}
    (hz₀ : z₀ ∈ hX₂.flow.unstableSet b ∩ hX₂.flow.stableSet r) {c₂ : ℝ} (hc₂ : f₂ r < c₂)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x)
    (hlim : Tendsto (fun w ↦ hX₂.lowerLevelPoint c₂ (morseTreeSecondLeafStart hY hY' (π w)))
      (𝓝[≠] y) (𝓝 (hX₂.levelPoint c₂ z₀))) :
    IsEndSign π (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G y
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
        hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φb φs o₀ o₁ ob o₃ hind (π y) *
        hX₂.trajectorySign φb φr ob o₂ hb z₀) := by
  have hπ' : Tendsto π (𝓝[≠] y) (𝓝 (π y)) := hπ.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨hbs, hcb⟩ := hX₂.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap hb hz₀
  obtain ⟨ha₁, ha₁c⟩ := hX₂.mapsTo_levelPoint hbs hc₂ hcb hz₀
  have hb' := (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx₀).2.2.1
  have hx₀' := h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind.le hx₀
  obtain ⟨hκ, hz, hκc⟩ := hX₂.tendsto_levelCrossingTime_of_leaf
    (continuous_morseTreeSecondLeafStart hY hY') hc₂ hcb hgap
    (fun x hx ↦ (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx).2.2.1) hb'
    ha₁.1 ha₁c hπ' hnear hlim
  have hdir := eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_secondLeafBroken
    hφp hφq hφb hφr hφs h₂ h hf₀ hf₂ hind hb hx₀ ha₁ o₀ o₁ o₂ o₃ ob hπ' hnear hκ hz
  rw [levelPoint_def, trajectorySign_flow hφb hφr h₂ hf₂ hz₀] at hdir
  set η := (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q *
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φb φs o₀ o₁ ob o₃ hind (π y) *
    hX₂.trajectorySign φb φr ob o₂ hb z₀ with hη
  have hsign : η = 1 ∨ η = -1 := by
    rcases h.morseTreeSign_eq_one_or_eq_neg_one hφp hφq hφb hφs hf₀
        (o₀ := o₀) (o₁ := o₁) (o₂ := ob) (o₃ := o₃) (hind := hind) hx₀ with h₁' | h₁' <;>
    rcases trajectorySign_eq_one_or_eq_neg_one hφb hφr h₂ hf₂ (op := ob) (oq := o₂)
        (hpq := hb) hz₀ with h₂' | h₂' <;>
    rcases neg_one_pow_eq_or ℤ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q) with h₃' | h₃' <;>
    simp [hη, h₁', h₂', h₃']
  have key := isEndSign_of_tendsto_levelCrossingTime hφp hφq hφr hφs h hf₀ hG hπ hX₂
    hf₂.contMDiff (V := morseTreeSecondLeafStart hY hY') (c := c₂) (ε := η) (σ := -1) hsign
    (.inr rfl) (fun hy ↦ (Flow.disjoint_stableSet hbs).notMem_of_mem_left hb'
      (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy).2.2.1) hx₀'
    (by simpa using hκ) hκc
    ((eventually_mdifferentiableAt_leafStart hX₀ hX₁ hX₂ hX₃ hY hY' hx₀').mono fun _ hx ↦ hx.2.1) ?_
  · simpa using key
  filter_upwards [hdir] with w hw hC b
  refine (hw hC b).trans (iff_of_eq (congrArg (fun x : ℝ ↦ 0 < x * _) ?_))
  simp [hη]

include hπ hnear in
/-- **The sign of a tree broken at the third leaf** is `(-1) ^ (ind q + ind r)` times the product
of the signs of its rigid tree and of its trajectory. -/
theorem isEndSign_of_thirdLeafBroken {b : M} {φb : MorseChart E f₃ b}
    (hφb : ∀ y ∈ φb.toChart.source,
      φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₃ y)) =
        fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
    (h₃ : hX₃.IsMorseSmale) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ b)
    (hb : manifoldMorseIndex 𝓘(ℝ, E) f₃ b = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1)
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ b)))
    (hx₀ : π y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r b) {z₀ : M}
    (hz₀ : z₀ ∈ hX₃.flow.unstableSet b ∩ hX₃.flow.stableSet s) {c₃ : ℝ} (hc₃ : f₃ s < c₃)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c₃ < f₃ x)
    (hlim : Tendsto (fun w ↦ hX₃.lowerLevelPoint c₃ (morseTreeThirdLeafStart hY' (π w))) (𝓝[≠] y)
      (𝓝 (hX₃.levelPoint c₃ z₀))) :
    IsEndSign π (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G y
      ((-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) *
        hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φb o₀ o₁ o₂ ob hind (π y) *
        hX₃.trajectorySign φb φs ob o₃ hb z₀) := by
  have hπ' : Tendsto π (𝓝[≠] y) (𝓝 (π y)) := hπ.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨hbs, hcb⟩ := hX₃.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap hb hz₀
  obtain ⟨ha₁, ha₁c⟩ := hX₃.mapsTo_levelPoint hbs hc₃ hcb hz₀
  have hb' := (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx₀).2.2.2
  have hx₀' := h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hind.le hx₀
  obtain ⟨hκ, hz, hκc⟩ := hX₃.tendsto_levelCrossingTime_of_leaf
    (continuous_morseTreeThirdLeafStart hY') hc₃ hcb hgap
    (fun x hx ↦ (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx).2.2.2) hb'
    ha₁.1 ha₁c hπ' hnear hlim
  have hdir := eventually_basis_orientation_eq_morseTreeSliceOrientation_iff_of_thirdLeafBroken
    hφp hφq hφr hφb hφs h₃ h hf₀ hf₃ hind hb hx₀ ha₁ o₀ o₁ o₂ o₃ ob hπ' hnear hκ hz
  rw [levelPoint_def, trajectorySign_flow hφb hφs h₃ hf₃ hz₀] at hdir
  set η := (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) *
    hX₀.morseTreeSign hX₁ hX₂ hX₃ hY hY' φp φq φr φb o₀ o₁ o₂ ob hind (π y) *
    hX₃.trajectorySign φb φs ob o₃ hb z₀ with hη
  have hsign : η = 1 ∨ η = -1 := by
    rcases h.morseTreeSign_eq_one_or_eq_neg_one hφp hφq hφr hφb hf₀
        (o₀ := o₀) (o₁ := o₁) (o₂ := o₂) (o₃ := ob) (hind := hind) hx₀ with h₁' | h₁' <;>
    rcases trajectorySign_eq_one_or_eq_neg_one hφb hφs h₃ hf₃ (op := ob) (oq := o₃)
        (hpq := hb) hz₀ with h₂' | h₂' <;>
    rcases neg_one_pow_eq_or ℤ (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r) with h₃' | h₃' <;>
    simp [hη, h₁', h₂', h₃']
  have key := isEndSign_of_tendsto_levelCrossingTime hφp hφq hφr hφs h hf₀ hG hπ hX₃
    hf₃.contMDiff (V := morseTreeThirdLeafStart hY') (c := c₃) (ε := η) (σ := -1) hsign
    (.inr rfl) (fun hy ↦ (Flow.disjoint_stableSet hbs).notMem_of_mem_left hb'
      (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy).2.2.2) hx₀'
    (by simpa using hκ) hκc
    ((eventually_mdifferentiableAt_leafStart hX₀ hX₁ hX₂ hX₃ hY hY' hx₀').mono fun _ hx ↦ hx.2.2) ?_
  · simpa using key
  filter_upwards [hdir] with w hw hC b
  refine (hw hC b).trans (iff_of_eq (congrArg (fun x : ℝ ↦ 0 < x * _) ?_))
  simp [hη]

omit hnear in
include hπ in
/-- **The signs of the ends of maximal and of minimal length.** Let `π y` be a tree of nonzero
length `t` at which the comparison map restricts to an isomorphism at fixed length, and let the
points `π w`, for `w ≠ y` near `y`, be trees. If they have length at most `t`, then the sign of the
end `y` is the sign of `π y` at fixed length; if they have length at least `t`, it is its
opposite. -/
theorem isEndSign_morseTreeFixedLengthSign
    (hnear : ∀ᶠ w in 𝓝 y, π w ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (hy₀ : (π y).1 ≠ 0)
    (hL : Bijective ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (π y)).toLinearMap ∘ₗ
      LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ))) :
    ((∀ᶠ w in 𝓝 y, (π w).1 ≤ (π y).1) →
      IsEndSign π (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G y
        (hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk (π y))) ∧
    ((∀ᶠ w in 𝓝 y, (π y).1 ≤ (π w).1) →
      IsEndSign π (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G y
        (-hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk (π y))) := by
  have hy := hnear.self_of_nhds
  set σ := hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk (π y)
  -- Near `y`, the coordinate orders the points `π w` like `σ` times the length.
  have hord := (tendsto_nhdsWithin_iff.2 ⟨hπ, hnear⟩).eventually
    (eventually_mul_lt_iff_and_of_forall_basis hφp hφq hφr hφs h hf₀ hG (z := ⟨π y, hy⟩) hy₀
      (ρ := fun x ↦ (σ : ℝ) * x.1) (ε := 1) (mdifferentiableAt_const.mul mdifferentiableAt_fst)
      fun hC b hb ↦ by
        rw [one_mul]
        exact ((basis_orientation_eq_morseTreeSliceOrientation_iff hL hC b).1 hb).trans_eq
          (mvfderiv_const_mul_fst_apply (I := 𝓘(ℝ, E)) (σ : ℝ) (π y)
            ((b 0).val.1, hX₀.unstableFrame φp (π y).2 (b 0).val.2)).symm)
  simp only [one_mul] at hord
  have hmax (hle : ∀ᶠ w in 𝓝 y, (σ : ℝ) * (π w).1 ≤ σ * (π y).1) :
      IsEndSign π (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G y 1 := by
    refine .isLocalMax hy ?_
    filter_upwards [hord, hle] with w hw hwy
    exact not_lt.1 fun hlt ↦ hwy.not_gt (hw.1.2 hlt)
  have hmin (hle : ∀ᶠ w in 𝓝 y, (σ : ℝ) * (π y).1 ≤ σ * (π w).1) :
      IsEndSign π (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) G y (-1) := by
    refine .isLocalMin hy ?_
    filter_upwards [hord, hle] with w hw hwy
    exact not_lt.1 fun hlt ↦ hwy.not_gt (hw.2.2 hlt)
  rcases morseTreeFixedLengthSign_eq_one_or_eq_neg_one_of_bijective (o₀ := o₀) (o₁ := o₁)
    (o₂ := o₂) (o₃ := o₃) (hk := hk) hL with hσ | hσ <;>
  rw [show σ = _ from hσ] at hmax hmin ⊢ <;>
  simp only [Int.cast_one, Int.cast_neg, neg_mul, one_mul, neg_le_neg_iff, neg_neg] at hmax hmin ⊢
  exacts [⟨hmax, hmin⟩, ⟨hmin, hmax⟩]

end EndSign

end IsAdaptedPseudoGradient

end TauCeti
