/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Transverse
public import TauCeti.Geometry.Manifold.Morse.Gluing.FixedTime

/-!
# Gluing metric flow trees along a long internal edge

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold `M`,
with pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them. The associativity
homotopy of the Morse cup product counts the metric flow trees from a critical point `p` of `f₀` to
critical points `q`, `r` and `s` of `f₁`, `f₂` and `f₃`, recorded by their signed internal length
`t` and their root vertex: the points of the tree slice
`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`. When `ind p = ind q + ind r + ind s` the tree
slice is one-dimensional, and as the signed length tends to `+∞` or `-∞` its trees break along the
internal edge into a pair of rigid Y-flow lines meeting at a critical point `e` of `g'` or `g`
(`TauCeti.IsAdaptedPseudoGradient.exists_mem_morseRightBrokenTreeSet_of_tendsto_atTop` and
`TauCeti.IsAdaptedPseudoGradient.exists_mem_morseLeftBrokenTreeSet_of_tendsto_atBot`). This file
proves the converse: every such broken tree is a limit of trees of the tree slice, and near it the
trees of each large length form exactly one point. So the trees whose lengths tend to `+∞` or `-∞`
and which converge to a given broken tree are eventually these glued trees. That the glued trees
depend continuously on their length, which makes each broken tree an end of the compactified tree
slice, is not proved here.

**Gluing two Y-flow lines.** Let `Z` be a pseudo-gradient adapted to `g`, with
Morse–Smale triples `(X₀; X₁, Z)` and `(Z; X₂, X₃)`, and let `e` be a critical point of `g` with
`ind p = ind q + ind e` and `ind e = ind r + ind s`. Take `v` in the Y-slice
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_Z(e)` and `w` in the Y-slice
`W^u_Z(e) ∩ W^s_{X₂}(r) ∩ W^s_{X₃}(s)`.
At `v` the set `A = W^u_{X₀}(p) ∩ W^s_{X₁}(q)` is flattened by a chart, has dimension `ind e` and
is transverse to `W^s_Z(e)`; at `w` the set `C = W^s_{X₂}(r) ∩ W^s_{X₃}(s)` is flattened by a
chart, has dimension `n - ind e` and is transverse to `W^u_Z(e)`
(`IsMorseSmaleTriple.exists_isSliceChart_unstableSet_inter_stableSet` and
`IsMorseSmaleTriple.exists_isSliceChart_stableSet_inter_stableSet`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`, like the declarations named below).
These are the hypotheses of the gluing in a fixed time at the critical point `e`
(`exists_tendsto_eventually_flow_mem_of_isSliceChart` and
`eventually_eq_of_flow_mem_of_isSliceChart`). Hence there are
points `u t` with `u t → v` and `Φ_Z^t (u t) → w`, and neighbourhoods `Nv` of `v` and `Nw` of `w`
such that, for every large `t`, `u t` is the only point of `A ∩ Nv` carried by the flow of `Z` in
time `t` into `C ∩ Nw`
(`IsMorseSmaleTriple.exists_tendsto_eventually_setOf_eq_singleton_of_mem_morseYSlice`).

**Trees.** For a tree broken along the internal edge of the second shape this is the gluing with
`Z = Y'`, the trees of length `t ≥ 0` with root vertex `u` being the points
`u ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with `Φ_{Y'}^t u ∈ W^s_{X₂}(r) ∩ W^s_{X₃}(s)`
(`exists_tendsto_eventually_eq_singleton_of_mem_morseRightBrokenTreeSet`).
For a tree broken along the internal edge of the first shape it is the gluing with `Z = Y` in time
`-t`, the leaves to `q` and `r` being carried by the internal edge and the leaf to `s` starting at
the root vertex
(`exists_tendsto_eventually_eq_singleton_of_mem_morseLeftBrokenTreeSet`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleTriple.exists_tendsto_eventually_setOf_eq_singleton_of_mem_morseYSlice`:
  two rigid Y-flow lines meeting at a critical point of `g` are glued by exactly one orbit of `Z`
  of each large length near them.
* `exists_tendsto_eventually_eq_singleton_of_mem_morseRightBrokenTreeSet`,
  `exists_tendsto_eventually_eq_singleton_of_mem_morseLeftBrokenTreeSet`:
  every tree broken along its internal edge is a limit of trees of the one-dimensional tree slice
  whose length tends to `+∞` or `-∞`, which near it form one point of each large length.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§4–5 (gluing of metric trees with three leaves at infinite internal length).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' Z : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
  {hZ : IsAdaptedPseudoGradient g Z} {v w : M}

namespace IsAdaptedPseudoGradient

/-! ### Gluing two Y-flow lines along a trajectory -/

/-- **Gluing two rigid Y-flow lines along a long trajectory.** Let `(X₀; X₁, Z)` and
`(Z; X₂, X₃)` be Morse–Smale triples, with `f₀` and `g` Morse, and let `e` be a point with
`ind p = ind q + ind e` and `ind e = ind r + ind s`. Let `v` be a point of the Y-slice
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_Z(e)` and `w` one of the Y-slice
`W^u_Z(e) ∩ W^s_{X₂}(r) ∩ W^s_{X₃}(s)`. Then there are points `u t` with `u t → v` and
`Φ_Z^t (u t) → w` as `t → ∞`, and neighbourhoods `Nv` of `v` and `Nw` of `w`, such that for all
large `t` the points `u'` of `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ Nv` with
`Φ_Z^t u' ∈ W^s_{X₂}(r) ∩ W^s_{X₃}(s) ∩ Nw` are exactly `u t`. -/
theorem IsMorseSmaleTriple.exists_tendsto_eventually_setOf_eq_singleton_of_mem_morseYSlice
    (h : IsMorseSmaleTriple hX₀ hX₁ hZ) (h' : IsMorseSmaleTriple hZ hX₂ hX₃)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg : IsMorse 𝓘(ℝ, E) g) {p q e r s : M}
    (hpe : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g e)
    (her : manifoldMorseIndex 𝓘(ℝ, E) g e =
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hv : v ∈ hX₀.morseYSlice hX₁ hZ p q e) (hw : w ∈ hZ.morseYSlice hX₂ hX₃ e r s) :
    ∃ u : ℝ → M, Tendsto u atTop (𝓝 v) ∧ Tendsto (fun t ↦ hZ.flow t (u t)) atTop (𝓝 w) ∧
      ∃ Nv ∈ 𝓝 v, ∃ Nw ∈ 𝓝 w, ∀ᶠ t in atTop,
        {u' | u' ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q ∩ Nv ∧
          hZ.flow t u' ∈ hX₂.flow.stableSet r ∩ hX₃.flow.stableSet s ∩ Nw} = {u t} := by
  obtain ⟨hvp, hvq, hve⟩ := (hX₀.mem_morseYSlice hX₁ hZ).1 hv
  obtain ⟨hwe, hwr, hws⟩ := (hZ.mem_morseYSlice hX₂ hX₃).1 hw
  -- At `v`, `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` has dimension `ind e` and is transverse to `W^s_Z(e)`; at
  -- `w`, `W^s_{X₂}(r) ∩ W^s_{X₃}(s)` has dimension `n - ind e` and is transverse to `W^u_Z(e)`.
  obtain ⟨LA, φA, hvφA, hφA, hA, hdimA, htrA⟩ :=
    h.swap.exists_isSliceChart_unstableSet_inter_stableSet hf₀
      (by rwa [hX₀.morseYSlice_comm hX₁ hZ]) (by omega)
  obtain ⟨LC, φC, hwφC, hφC, hC, hdimC, htrC⟩ :=
    h'.exists_isSliceChart_stableSet_inter_stableSet hw her
  obtain ⟨u, hu, hu', hmem⟩ := hZ.exists_tendsto_eventually_flow_mem_of_isSliceChart hg hve hwe
    hφA hA hvφA ⟨hvp, hvq⟩ htrA hφC hC hwφC ⟨hwr, hws⟩ htrC
  obtain ⟨Nv, hNv, Nw, hNw, huniq⟩ := hZ.eventually_eq_of_flow_mem_of_isSliceChart hg hve hwe
    hφA hA hvφA ⟨hvp, hvq⟩ htrA hφC hC hwφC ⟨hwr, hws⟩ htrC hdimA.le hdimC.le
  refine ⟨u, hu, hu', Nv, hNv, Nw, hNw, ?_⟩
  filter_upwards [huniq, hmem, hu.eventually hNv, hu'.eventually hNw] with t ht ⟨huA, huC⟩ hut hut'
  ext u'
  simp only [mem_ofPred_eq, mem_singleton_iff, mem_inter_iff]
  refine ⟨fun h ↦ ht u' ⟨h.1.1, h.1.2⟩ (u t) ⟨huA, hut⟩ ⟨h.2.1, h.2.2⟩ ⟨huC, hut'⟩, ?_⟩
  rintro rfl
  exact ⟨⟨huA, hut⟩, huC, hut'⟩

/-! ### Gluing trees broken along their internal edge -/

/-- **Gluing a tree broken along the internal edge of the second shape.** Let `(X₀; X₁, Y')` and
`(Y'; X₂, X₃)` be Morse–Smale triples, with `f₀` and `g'` Morse, and let `(e, v, w)` be a tree from
`p` to `q`, `r` and `s` broken along the internal edge of the second shape: a point of
`TauCeti.morseRightBrokenTreeSet` for the Y-slices of `(X₀; X₁, Y')` and `(Y'; X₂, X₃)`. Then there
are points `u t` with `u t → v` and `Φ_{Y'}^t (u t) → w` as `t → +∞`, and neighbourhoods `Nv` of `v`
and `Nw` of `w`, such that for all large `t` the trees of the tree slice of signed length `t` with
root vertex in `Nv` and inner vertex in `Nw` are exactly the tree with root vertex `u t`. -/
theorem exists_tendsto_eventually_eq_singleton_of_mem_morseRightBrokenTreeSet
    (hYᵣ : IsMorseSmaleTriple hX₀ hX₁ hY') (hYᵣ' : IsMorseSmaleTriple hY' hX₂ hX₃)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg' : IsMorse 𝓘(ℝ, E) g') {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃} {e : criticalPoints 𝓘(ℝ, E) g'}
    (hx : (e, v, w) ∈ morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' (hX₀.morseYSlice hX₁ hY')
      (hY'.morseYSlice hX₂ hX₃) p q r s) :
    ∃ u : ℝ → M, Tendsto u atTop (𝓝 v) ∧ Tendsto (fun t ↦ hY'.flow t (u t)) atTop (𝓝 w) ∧
      ∃ Nv ∈ 𝓝 v, ∃ Nw ∈ 𝓝 w, ∀ᶠ t in atTop,
        {u' | (t, u') ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧ u' ∈ Nv ∧
          hY'.flow t u' ∈ Nw} = {u t} := by
  obtain ⟨hpe, her, hv, hw⟩ := mem_morseRightBrokenTreeSet.1 hx
  obtain ⟨u, hu, hu', Nv, hNv, Nw, hNw, hglue⟩ :=
    hYᵣ.exists_tendsto_eventually_setOf_eq_singleton_of_mem_morseYSlice hYᵣ' hf₀ hg' hpe her hv hw
  refine ⟨u, hu, hu', Nv, hNv, Nw, hNw, ?_⟩
  -- The trees of length `t ≥ 0` are those of the second shape, with internal edge along `Y'`.
  filter_upwards [hglue, eventually_ge_atTop 0] with t ht ht₀
  rw [← ht]
  ext u'
  simp only [mem_ofPred_eq, mem_inter_iff,
    hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' ht₀]
  tauto

/-- **Gluing a tree broken along the internal edge of the first shape.** Let `(X₀; Y, X₃)` and
`(Y; X₁, X₂)` be Morse–Smale triples, with `f₀` and `g` Morse, and let `(e, v, w)` be a tree from
`p` to `q`, `r` and `s` broken along the internal edge of the first shape: a point of
`TauCeti.morseLeftBrokenTreeSet` for the Y-slices of `(X₀; Y, X₃)` and `(Y; X₁, X₂)`. Then there are
points `u t` with `u t → v` and `Φ_Y^{-t} (u t) → w` as `t → -∞`, and neighbourhoods `Nv` of `v` and
`Nw` of `w`, such that for all `t` negative enough the trees of the tree slice of signed length `t`
with root vertex in `Nv` and inner vertex in `Nw` are exactly the tree with root vertex `u t`. -/
theorem exists_tendsto_eventually_eq_singleton_of_mem_morseLeftBrokenTreeSet
    (hYₗ : IsMorseSmaleTriple hX₀ hY hX₃) (hYₗ' : IsMorseSmaleTriple hY hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg : IsMorse 𝓘(ℝ, E) g) {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃} {e : criticalPoints 𝓘(ℝ, E) g}
    (hx : (e, v, w) ∈ morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hY hX₃)
      (hY.morseYSlice hX₁ hX₂) p q r s) :
    ∃ u : ℝ → M, Tendsto u atBot (𝓝 v) ∧ Tendsto (fun t ↦ hY.flow (-t) (u t)) atBot (𝓝 w) ∧
      ∃ Nv ∈ 𝓝 v, ∃ Nw ∈ 𝓝 w, ∀ᶠ t in atBot,
        {u' | (t, u') ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧ u' ∈ Nv ∧
          hY.flow (-t) u' ∈ Nw} = {u t} := by
  obtain ⟨hpe, heq, hv, hw⟩ := mem_morseLeftBrokenTreeSet.1 hx
  dsimp only at hpe heq hv hw
  -- Glue along `Y` in time `-t`, with the leaf to `s` at the root vertex and the leaves to `q` and
  -- `r` carried by the internal edge.
  obtain ⟨u, hu, hu', Nv, hNv, Nw, hNw, hglue⟩ :=
    hYₗ.swap.exists_tendsto_eventually_setOf_eq_singleton_of_mem_morseYSlice hYₗ' hf₀ hg
      (p := p) (q := s) (r := q) (s := r) (by omega) heq
      (by rwa [hX₀.morseYSlice_comm hY hX₃]) hw
  refine ⟨fun t ↦ u (-t), hu.comp tendsto_neg_atBot_atTop,
    hu'.comp tendsto_neg_atBot_atTop, Nv, hNv, Nw, hNw, ?_⟩
  -- The trees of length `t ≤ 0` are those of the first shape, with internal edge along `Y`.
  filter_upwards [tendsto_neg_atBot_atTop.eventually hglue, eventually_le_atBot 0] with t ht ht₀
  rw [← ht]
  ext u'
  simp only [mem_ofPred_eq, mem_inter_iff,
    hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht₀]
  tauto

end IsAdaptedPseudoGradient

end TauCeti
