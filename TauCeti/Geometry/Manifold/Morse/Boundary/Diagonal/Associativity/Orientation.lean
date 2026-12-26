/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Manifold
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Sign
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Orientation
public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.Orientation
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Orientations of the tree slices

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold
`M`, with pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them, and let `p`, `q`,
`r` and `s` be critical points of `f₀`, `f₁`, `f₂` and `f₃`. The tree slice
(`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`) records the metric flow trees from `p` to `q`,
`r` and `s` by their signed internal length `t` and their root vertex `v`. For data that are
Morse–Smale for trees (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`), its trees of nonzero
length form a manifold of dimension `ind p - ind q - ind r - ind s + 1`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.exists_morseTreeSlice_fst_ne_zero_isManifold`):
rigid trees when `ind p + 1 = ind q + ind r + ind s`, counted with the signs
`TauCeti.IsAdaptedPseudoGradient.morseTreeSign` by the integral associativity homotopy, and arcs
when `ind p = ind q + ind r + ind s`, whose ends are the broken trees entering the associativity
homotopy formula. Comparing the signed counts of these ends needs the arcs oriented. This file
orients the tangent space of the tree slice at each of its trees of nonzero length, following the
convention

`ℝ ⊕ T W^u_{X₀}(p) = T (tree slice) ⊕ T W^u_{X₁}(q) ⊕ T W^u_{X₂}(r) ⊕ T W^u_{X₃}(s)`,

with the line of signed lengths first, the tree slice before the unstable manifolds of the leaves,
and the unstable manifolds of the leaves, in their order, standing for the normal spaces of their
stable manifolds. This is the convention of the signs of rigid trees, whose comparison maps go from
the line of signed lengths followed by the root to the ordered leaves. No orientation of `M` is
used.

Fix Morse charts `φp`, `φq`, `φr` and `φs` at `p`, `q`, `r` and `s` in which the pseudo-gradients
are linear, and orientations `o₀`, `o₁`, `o₂` and `o₃` of their spaces `Vp`, `Vq`, `Vr` and `Vs` of
coordinates of negative weight. At a tree `x`, the comparison map `C : ℝ × Vp → Vq × Vr × Vs`
(`TauCeti.IsAdaptedPseudoGradient.morseTreeComparison`) reads a velocity of the signed length and a
vector of the unstable frame of `W^u_{X₀}(p)` through the normal coordinates of the stable
manifolds of the three leaves, each at the vertex where its leaf starts.

* For `t < 0` its first two components are the comparison maps of the one-parameter family
  `(t, v) ↦ Φ_Y^{-t}(v)` for the leaves `q` and `r`, and its third is the comparison map of the pair
  `(X₀, X₃)` at the root vertex (`morseTreeComparison_eq_prod_of_neg`); for `t ≥ 0` the first
  component is the comparison map of the pair `(X₀, X₁)` and the last two are those of the family
  `(t, v) ↦ Φ_{Y'}^t(v)` (`morseTreeComparison_eq_prod_of_nonneg`). So the comparison maps vary
  continuously along the trees of nonzero length
  (`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_morseTreeComparison`). At length zero they
  jump in the direction of the length, but their restrictions to `0 × Vp` vary continuously along
  all trees, across length zero
  (`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_morseTreeComparison_comp_inr`): in the limit
  both shapes give the normal coordinates of the three leaves at the four-valent vertex.
* Its kernel is the tree tangent space `TauCeti.treeTangent` of the shape of `x`, read through the
  unstable frame (`mem_ker_morseTreeComparison_iff_of_neg`,
  `mem_ker_morseTreeComparison_iff_of_nonneg`), and for data that are Morse–Smale for trees it is
  the tangent space of the tree slice at every tree of nonzero length
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.mem_ker_morseTreeComparison_iff`).

For data that are Morse–Smale for trees, `C` is onto at every tree
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.surjective_morseTreeComparison`). So
`0 → ker C → ℝ × Vp → Vq × Vr × Vs → 0` is a short exact sequence, and the standard orientation of
`ℝ` followed by `o₀`, together with the ordered product orientation `o₁ × o₂ × o₃`, induces an
orientation of `ker C`, subspace first (`Orientation.shortExactLeft`). This is the orientation of
the tree slice at `x` (`TauCeti.IsAdaptedPseudoGradient.morseTreeSliceOrientation`). It reverses
when any one of `o₀`, `o₁`, `o₂` and `o₃` does, it does not depend on the Morse charts
(`TauCeti.IsAdaptedPseudoGradient.morseTreeSliceOrientation_map_negativeChange`), and it is locally
constant along the trees of nonzero length
(`TauCeti.IsAdaptedPseudoGradient.eventually_morseTreeSliceOrientation_eq_iff`), which makes the
pointwise orientations an orientation of the arcs of the one-dimensional tree slices. That these
orientations agree across the trees of length zero is shown in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.OrientingCoordinates`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseTreeSliceOrientation`: the orientation of the tangent space
  of a tree slice at one of its trees.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseTreeComparison_eq_prod_of_neg`, `morseTreeComparison_eq_prod_of_nonneg`: the comparison
  map of a tree through the comparison maps of its edges.
* `morseTreeComparison_apply_zero_mk_of_fst_eq_zero`: at a tree of length zero, the comparison map
  on `(0, w)` consists of the normal coordinates of the three leaves at the four-valent vertex.
* `mem_ker_morseTreeComparison_iff_of_neg`, `mem_ker_morseTreeComparison_iff_of_nonneg`: the kernel
  of the comparison map is the tree tangent space.
* `IsMorseSmaleTree.mem_ker_morseTreeComparison_iff`: for data that are Morse–Smale for trees, it
  is the tangent space of the tree slice at a tree of nonzero length.
* `finrank_ker_prod_of_surjective_prod_prod`: a surjection `ℝ × Vp → Vq × Vr × Vs` has a kernel of
  dimension `ind p - ind q - ind r - ind s + 1`.
* `continuousWithinAt_morseTreeComparison`: the comparison maps vary continuously along the trees
  of nonzero length.
* `continuousWithinAt_morseTreeComparison_comp_inr`: their restrictions to `0 × Vp` vary
  continuously along all trees.
* `shortExact_morseTreeSliceOrientation`, `morseTreeSliceOrientation_eq_iff`: the orientation is
  the unique one inducing the orientation `[ℝ][o₀]` with the subspace first.
* `morseTreeSliceOrientation_eq_orientation_iff`: its positive bases.
* `morseTreeSliceOrientation_neg_root` and its analogues for the three leaves: reversing an
  orientation of an unstable manifold reverses it.
* `eventually_morseTreeSliceOrientation_eq_iff`: the orientation is locally constant along the
  trees of nonzero length.
* `morseTreeComparison_negativeChange`, `map_ker_morseTreeComparison_negativeChange`,
  `morseTreeSliceOrientation_map_negativeChange`: it does not depend on the Morse charts.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (moduli spaces of
  metric trees with three leaves and their orientations by the unstable orientation of the root and
  the coorientations of the leaves).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the descending manifolds and of the
  moduli spaces).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'} {p q r s : M}
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {φr : MorseChart E f₂ r}
  {φs : MorseChart E f₃ s} {x : ℝ × M}

/-! ### The comparison map through the edges of the tree -/

/-- **The comparison map of a tree of the first shape, through its edges.** For `t < 0`, the first
two components of the comparison map are the comparison maps of the one-parameter family
`(t, v) ↦ Φ_Y^{-t}(v)` for the leaves `q` and `r`, and the third is the comparison map of the pair
`(X₀, X₃)` at the root vertex, on the vectors of `Vp`. -/
theorem morseTreeComparison_eq_prod_of_neg (hx : x.1 < 0) :
    hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x =
      (hX₀.parametrizedPairComparison hX₁ φp φq (fun t v ↦ hY.flow (-t) v) x).prod
        ((hX₀.parametrizedPairComparison hX₂ φp φr (fun t v ↦ hY.flow (-t) v) x).prod
          ((hX₀.pairComparison hX₃ φp φs x.2).comp
            (ContinuousLinearMap.snd ℝ ℝ ({i // φp.weight i < 0} → ℝ)))) := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  rw [morseTreeComparison_apply_of_neg _ _ _ _ _ _ _ _ _ _ hx, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', parametrizedPairComparison_apply,
    parametrizedPairComparison_apply, pairComparison_apply]
  -- The family `(t, v) ↦ Φ_Y^{-t}(v)` is uncurried to `y ↦ Φ_Y^{-y.1}(y.2)` by definition.
  rfl

/-- **The comparison map of a tree of the second shape, through its edges.** For `t ≥ 0`, the first
component of the comparison map is the comparison map of the pair `(X₀, X₁)` at the root vertex, on
the vectors of `Vp`, and the last two are the comparison maps of the one-parameter family
`(t, v) ↦ Φ_{Y'}^t(v)` for the leaves `r` and `s`. -/
theorem morseTreeComparison_eq_prod_of_nonneg (hx : 0 ≤ x.1) :
    hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x =
      ((hX₀.pairComparison hX₁ φp φq x.2).comp
          (ContinuousLinearMap.snd ℝ ℝ ({i // φp.weight i < 0} → ℝ))).prod
        ((hX₀.parametrizedPairComparison hX₂ φp φr (fun t v ↦ hY'.flow t v) x).prod
          (hX₀.parametrizedPairComparison hX₃ φp φs (fun t v ↦ hY'.flow t v) x)) := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  rw [morseTreeComparison_apply_of_nonneg _ _ _ _ _ _ _ _ _ _ hx, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', parametrizedPairComparison_apply,
    parametrizedPairComparison_apply, pairComparison_apply]
  -- The family `(t, v) ↦ Φ_{Y'}^t(v)` is uncurried to `y ↦ Φ_{Y'}^{y.1}(y.2)` by definition.
  rfl

/-- **The comparison map at a four-valent vertex, at fixed length.** At `x = (0, v)` the comparison
map on `(0, w)` consists of the normal coordinates of the three leaves of the vector `Fp w` of the
unstable frame, all at the vertex `v`. -/
theorem morseTreeComparison_apply_zero_mk_of_fst_eq_zero (hx : x.1 = 0)
    (w : {i // φp.weight i < 0} → ℝ) :
    hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x (0, w) =
      (hX₀.pairComparison hX₁ φp φq x.2 w, hX₀.pairComparison hX₂ φp φr x.2 w,
        hX₀.pairComparison hX₃ φp φs x.2 w) := by
  obtain ⟨t, v⟩ := x
  obtain rfl : t = 0 := hx
  have hd := MDifferentiableAt.mfderiv_apply_zero_mk_of_forall_eq
    (τ := fun y : ℝ × M ↦ hY'.flow y.1 y.2)
    ((hY'.contMDiff_flow_uncurry.mdifferentiable (by simp)) (0, v)) (by simp)
    (hX₀.unstableFrame φp v w)
  rw [morseTreeComparison_apply_of_nonneg _ _ _ _ _ _ _ _ _ _ le_rfl, pairComparison_apply,
    pairComparison_apply, pairComparison_apply]
  dsimp only
  rw [hd, Flow.map_zero_apply]

/-- The first shape's formula for the comparison map, read at length zero on `(0, w)`, also gives
the comparison map at the four-valent vertex. -/
private theorem prod_apply_zero_mk_eq_of_nonpos (hx : x.1 ≤ 0)
    (w : {i // φp.weight i < 0} → ℝ) :
    ((hX₀.parametrizedPairComparison hX₁ φp φq (fun t v ↦ hY.flow (-t) v) x).prod
      ((hX₀.parametrizedPairComparison hX₂ φp φr (fun t v ↦ hY.flow (-t) v) x).prod
        ((hX₀.pairComparison hX₃ φp φs x.2).comp
          (ContinuousLinearMap.snd ℝ ℝ ({i // φp.weight i < 0} → ℝ))))) (0, w) =
      hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x (0, w) := by
  rcases hx.lt_or_eq with hx | hx
  · rw [morseTreeComparison_eq_prod_of_neg hx]
  · rw [morseTreeComparison_apply_zero_mk_of_fst_eq_zero hx]
    obtain ⟨t, v⟩ := x
    obtain rfl : t = 0 := hx
    have hd := MDifferentiableAt.mfderiv_apply_zero_mk_of_forall_eq
      (τ := uncurry fun (t : ℝ) (v : M) ↦ hY.flow (-t) v)
      ((hY.contMDiff_flow_neg_fst.mdifferentiable (by simp)) (0, v)) (by simp [uncurry])
      (hX₀.unstableFrame φp v w)
    rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      parametrizedPairComparison_apply, parametrizedPairComparison_apply]
    dsimp only
    rw [hd, neg_zero, Flow.map_zero_apply, pairComparison_apply, pairComparison_apply,
      pairComparison_apply]

/-! ### The kernel of the comparison map -/

section Kernel

variable (hφp : ∀ y ∈ φp.toChart.source,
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
include hφp hφq hφr hφs

/-- **The kernel of the comparison map of a tree of the first shape.** At a tree `x` of negative
length, a velocity `τ` of the signed length and a vector `w` of `Vp` lie in the kernel of the
comparison map exactly when `τ` followed by the vector of the unstable frame of `W^u_{X₀}(p)` on `w`
lies in the tree tangent space of `(t, v) ↦ Φ_Y^{-t}(v)` for
`W^u_{X₀}(p) × W^s_{X₃}(s) × W^s_{X₁}(q) × W^s_{X₂}(r)`. No transversality is needed. -/
theorem mem_ker_morseTreeComparison_iff_of_neg (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : x.1 < 0)
    (z : ℝ × ({i // φp.weight i < 0} → ℝ)) :
    z ∈ LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ↔
      ((z.1, (hX₀.unstableFrame φp x.2 z.2 : E)) : ℝ × E) ∈
        treeTangent E (fun y : ℝ × M ↦ hY.flow (-y.1) y.2) (hX₀.flow.unstableSet p)
          (hX₃.flow.stableSet s) (hX₁.flow.stableSet q) (hX₂.flow.stableSet r) x := by
  obtain ⟨hp, hs, hq, hr⟩ :=
    (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (t := x.1) (v := x.2)
      ht.le).1 hx
  have hu : hX₀.unstableFrame φp x.2 z.2 ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) x.2) :=
    (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hp) _).1 ⟨z.2, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    morseTreeComparison_apply_of_neg _ _ _ _ _ _ _ _ _ _ ht, mem_treeTangent, Prod.mk_eq_zero,
    Prod.mk_eq_zero, stableNormal_eq_zero_iff hφq hq, stableNormal_eq_zero_iff hφr hr,
    stableNormal_eq_zero_iff hφs hs]
  exact ⟨fun h ↦ ⟨hu, h.2.2, h.1, h.2.1⟩, fun h ↦ ⟨h.2.2.1, h.2.2.2, h.2.1⟩⟩

/-- **The kernel of the comparison map of a tree of the second shape.** At a tree `x` of
nonnegative length, a velocity `τ` of the signed length and a vector `w` of `Vp` lie in the kernel
of the comparison map exactly when `τ` followed by the vector of the unstable frame of
`W^u_{X₀}(p)` on `w` lies in the tree tangent space of `(t, v) ↦ Φ_{Y'}^t(v)` for
`W^u_{X₀}(p) × W^s_{X₁}(q) × W^s_{X₂}(r) × W^s_{X₃}(s)`. No transversality is needed. -/
theorem mem_ker_morseTreeComparison_iff_of_nonneg (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : 0 ≤ x.1)
    (z : ℝ × ({i // φp.weight i < 0} → ℝ)) :
    z ∈ LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ↔
      ((z.1, (hX₀.unstableFrame φp x.2 z.2 : E)) : ℝ × E) ∈
        treeTangent E (fun y : ℝ × M ↦ hY'.flow y.1 y.2) (hX₀.flow.unstableSet p)
          (hX₁.flow.stableSet q) (hX₂.flow.stableSet r) (hX₃.flow.stableSet s) x := by
  obtain ⟨hp, hq, hr, hs⟩ :=
    (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (t := x.1) (v := x.2) ht).1 hx
  have hu : hX₀.unstableFrame φp x.2 z.2 ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) x.2) :=
    (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hp) _).1 ⟨z.2, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    morseTreeComparison_apply_of_nonneg _ _ _ _ _ _ _ _ _ _ ht, mem_treeTangent, Prod.mk_eq_zero,
    Prod.mk_eq_zero, stableNormal_eq_zero_iff hφq hq, stableNormal_eq_zero_iff hφr hr,
    stableNormal_eq_zero_iff hφs hs]
  exact ⟨fun h ↦ ⟨hu, h⟩, fun h ↦ h.2⟩

/-- **The kernel of the comparison map is the tangent space of the tree slice.** For data that are
Morse–Smale for trees, with `f₀` Morse, at a tree `x` of nonzero length a velocity `τ` of the signed
length and a vector `w` of `Vp` lie in the kernel of the comparison map exactly when `τ` followed by
the vector of the unstable frame of `W^u_{X₀}(p)` on `w` is tangent to the tree slice at `x`. -/
theorem IsMorseSmaleTree.mem_ker_morseTreeComparison_iff
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : x.1 ≠ 0)
    (z : ℝ × ({i // φp.weight i < 0} → ℝ)) :
    z ∈ LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ↔
      ((z.1, (hX₀.unstableFrame φp x.2 z.2 : E)) : ℝ × E) ∈
        Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E))
          (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) x) := by
  rcases ht.lt_or_gt with ht | ht
  · -- Near `x` the tree slice is the set of trees of the first shape, whose tangent space is the
    -- tree tangent space.
    have hmem := (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (t := x.1)
      (v := x.2) ht.le).1 hx
    obtain ⟨-, -, -, -, hspan, -⟩ := exists_isSliceChart_morseTree hX₀ hX₃ hX₁ hX₂ hf₀
      (hY.contMDiff_flow_neg_fst.of_le (by simp)) hmem (h.isTreeTransverseAt_of_fst_neg hx ht)
    have hO : {y : ℝ × M | y.1 < 0} ∈ 𝓝 x := (isOpen_lt continuous_fst continuous_const).mem_nhds ht
    have hS : hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y : ℝ × M | y.1 < 0} =
        {y : ℝ × M | y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₃.flow.stableSet s ∧
          hY.flow (-y.1) y.2 ∈ hX₁.flow.stableSet q ∧
          hY.flow (-y.1) y.2 ∈ hX₂.flow.stableSet r} ∩ {y : ℝ × M | y.1 < 0} := by
      ext y
      exact and_congr_left fun (hy : y.1 < 0) ↦
        hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (t := y.1) (v := y.2) hy.le
    rw [← mtangentConeAt_inter_nhds hO, hS, mtangentConeAt_inter_nhds hO, hspan]
    exact mem_ker_morseTreeComparison_iff_of_neg hφp hφq hφr hφs hf₀ hx ht z
  · -- Near `x` the tree slice is the set of trees of the second shape.
    have hmem := (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (t := x.1)
      (v := x.2) ht.le).1 hx
    obtain ⟨-, -, -, -, hspan, -⟩ := exists_isSliceChart_morseTree hX₀ hX₁ hX₂ hX₃ hf₀
      (hY'.contMDiff_flow_uncurry.of_le (by simp)) hmem (h.isTreeTransverseAt_of_fst_pos hx ht)
    have hO : {y : ℝ × M | 0 < y.1} ∈ 𝓝 x := (isOpen_lt continuous_const continuous_fst).mem_nhds ht
    have hS : hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y : ℝ × M | 0 < y.1} =
        {y : ℝ × M | y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₁.flow.stableSet q ∧
          hY'.flow y.1 y.2 ∈ hX₂.flow.stableSet r ∧
          hY'.flow y.1 y.2 ∈ hX₃.flow.stableSet s} ∩ {y : ℝ × M | 0 < y.1} := by
      ext y
      exact and_congr_left fun (hy : 0 < y.1) ↦
        hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (t := y.1) (v := y.2) hy.le
    rw [← mtangentConeAt_inter_nhds hO, hS, mtangentConeAt_inter_nhds hO, hspan]
    exact mem_ker_morseTreeComparison_iff_of_nonneg hφp hφq hφr hφs hf₀ hx ht.le z

end Kernel

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **The dimension of the kernel of a map onto the leaf directions.** A surjective linear map
`G : ℝ × Vp → Vq × Vr × Vs`, such as the comparison map at a tree of nonzero length of data that are
Morse–Smale for trees, has a kernel of dimension `k` when
`1 + ind p = k + (ind q + (ind r + ind s))`. -/
theorem finrank_ker_prod_of_surjective_prod_prod {k : ℕ}
    {G : ℝ × ({i // φp.weight i < 0} → ℝ) →L[ℝ]
      ({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ) × ({i // φs.weight i < 0} → ℝ)}
    (hG : Surjective G)
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) :
    Module.finrank ℝ (LinearMap.ker G.toLinearMap) = k := by
  have h := LinearMap.finrank_range_add_finrank_ker G.toLinearMap
  rw [LinearMap.range_eq_top.2 hG, finrank_top, φq.finrank_negativeWeight_fun_prod_prod φr φs,
    φp.finrank_prod_negativeWeight_fun] at h
  omega

/-! ### Continuity of the comparison maps -/

section Continuity

variable (hφp : ∀ y ∈ φp.toChart.source,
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
include hφp hφq hφr hφs

/-- The first shape's formula for the comparison map varies continuously along the trees of
nonpositive length: its three components are comparison maps of the family `(t, v) ↦ Φ_Y^{-t}(v)`
and of the pair `(X₀, X₃)`. -/
private theorem continuousWithinAt_prod_of_nonpos (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {x₀ : ℝ × M} (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : x₀.1 ≤ 0) :
    ContinuousWithinAt (fun x ↦
      (hX₀.parametrizedPairComparison hX₁ φp φq (fun t v ↦ hY.flow (-t) v) x).prod
        ((hX₀.parametrizedPairComparison hX₂ φp φr (fun t v ↦ hY.flow (-t) v) x).prod
          ((hX₀.pairComparison hX₃ φp φs x.2).comp
            (ContinuousLinearMap.snd ℝ ℝ ({i // φp.weight i < 0} → ℝ)))))
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y : ℝ × M | y.1 ≤ 0}) x₀ := by
  have hmem {y : ℝ × M} (hy : y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩
      {y : ℝ × M | y.1 ≤ 0}) := (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY'
    (t := y.1) (v := y.2) hy.2).1 hy.1
  have hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry fun t v ↦ hY.flow (-t) v) :=
    hY.contMDiff_flow_neg_fst.of_le (by simp)
  obtain ⟨hp, hs, hq, hr⟩ := hmem ⟨hx₀, ht⟩
  have h₁ := (continuousWithinAt_parametrizedPairComparison hφp hφq hf₀ hΦ
    (z₀ := x₀) ⟨⟨mem_univ _, hp⟩, hq⟩).mono
    (s := hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y : ℝ × M | y.1 ≤ 0})
    fun y hy ↦ ⟨⟨mem_univ _, (hmem hy).1⟩, (hmem hy).2.2.1⟩
  have h₂ := (continuousWithinAt_parametrizedPairComparison hφp hφr hf₀ hΦ
    (z₀ := x₀) ⟨⟨mem_univ _, hp⟩, hr⟩).mono
    (s := hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y : ℝ × M | y.1 ≤ 0})
    fun y hy ↦ ⟨⟨mem_univ _, (hmem hy).1⟩, (hmem hy).2.2.2⟩
  have h₃ := (continuousWithinAt_pairComparison hφp hφs hf₀ ⟨hp, hs⟩).comp
    continuousWithinAt_snd
    (s := hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y : ℝ × M | y.1 ≤ 0})
    fun y hy ↦ ⟨(hmem hy).1, (hmem hy).2.1⟩
  refine continuousWithinAt_clm_apply.2 fun z ↦ ?_
  refine ((continuousWithinAt_clm_apply.1 h₁ z).prodMk
    ((continuousWithinAt_clm_apply.1 h₂ z).prodMk
      (continuousWithinAt_clm_apply.1 h₃ z.2))).congr_of_mem (fun y _ ↦ ?_) ⟨hx₀, ht⟩
  rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Function.comp_apply]

/-- The comparison maps vary continuously along the trees of nonnegative length: their three
components are comparison maps of the pair `(X₀, X₁)` and of the family
`(t, v) ↦ Φ_{Y'}^t(v)`. -/
private theorem continuousWithinAt_morseTreeComparison_of_nonneg (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {x₀ : ℝ × M} (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : 0 ≤ x₀.1) :
    ContinuousWithinAt (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs)
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y : ℝ × M | 0 ≤ y.1}) x₀ := by
  have hmem {y : ℝ × M} (hy : y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩
      {y : ℝ × M | 0 ≤ y.1}) := (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY'
    (t := y.1) (v := y.2) hy.2).1 hy.1
  have hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry fun t v ↦ hY'.flow t v) :=
    hY'.contMDiff_flow_uncurry.of_le (by simp)
  obtain ⟨hp, hq, hr, hs⟩ := hmem ⟨hx₀, ht⟩
  have h₁ := (continuousWithinAt_pairComparison hφp hφq hf₀ ⟨hp, hq⟩).comp
    continuousWithinAt_snd
    (s := hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y : ℝ × M | 0 ≤ y.1})
    fun y hy ↦ ⟨(hmem hy).1, (hmem hy).2.1⟩
  have h₂ := (continuousWithinAt_parametrizedPairComparison hφp hφr hf₀ hΦ
    (z₀ := x₀) ⟨⟨mem_univ _, hp⟩, hr⟩).mono
    (s := hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y : ℝ × M | 0 ≤ y.1})
    fun y hy ↦ ⟨⟨mem_univ _, (hmem hy).1⟩, (hmem hy).2.2.1⟩
  have h₃ := (continuousWithinAt_parametrizedPairComparison hφp hφs hf₀ hΦ
    (z₀ := x₀) ⟨⟨mem_univ _, hp⟩, hs⟩).mono
    (s := hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y : ℝ × M | 0 ≤ y.1})
    fun y hy ↦ ⟨⟨mem_univ _, (hmem hy).1⟩, (hmem hy).2.2.2⟩
  refine continuousWithinAt_clm_apply.2 fun z ↦ ?_
  refine ((continuousWithinAt_clm_apply.1 h₁ z.2).prodMk
    ((continuousWithinAt_clm_apply.1 h₂ z).prodMk
      (continuousWithinAt_clm_apply.1 h₃ z))).congr_of_mem (fun y hy ↦ ?_) ⟨hx₀, ht⟩
  rw [morseTreeComparison_eq_prod_of_nonneg hy.2, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    Function.comp_apply]

/-- **The comparison maps vary continuously along the trees of nonzero length.** The comparison map
at `x` is continuous at every tree `x₀` of nonzero length, within the tree slice, as a function of
`x` with values in the fixed space of linear maps from `ℝ × Vp` to `Vq × Vr × Vs`. No index or
transversality condition is needed. -/
theorem continuousWithinAt_morseTreeComparison (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {x₀ : ℝ × M}
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : x₀.1 ≠ 0) :
    ContinuousWithinAt (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs)
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) x₀ := by
  -- Near `x₀` the trees have the sign of length of `x₀`.
  rcases ht.lt_or_gt with ht | ht
  · refine (continuousWithinAt_inter ((isOpen_lt continuous_fst continuous_const).mem_nhds ht)).1 ?_
    have hsub : {y : ℝ × M | y.1 < 0} ⊆ {y : ℝ × M | y.1 ≤ 0} :=
      fun y (hy : y.1 < 0) ↦ mem_ofPred.2 hy.le
    exact ((continuousWithinAt_prod_of_nonpos hφp hφq hφr hφs hf₀ hx₀ ht.le).mono
      (inter_subset_inter_right _ hsub)).congr_of_mem
        (fun y hy ↦ morseTreeComparison_eq_prod_of_neg hy.2) ⟨hx₀, ht⟩
  · refine (continuousWithinAt_inter ((isOpen_lt continuous_const continuous_fst).mem_nhds ht)).1 ?_
    have hsub : {y : ℝ × M | 0 < y.1} ⊆ {y : ℝ × M | 0 ≤ y.1} :=
      fun y (hy : 0 < y.1) ↦ mem_ofPred.2 hy.le
    exact (continuousWithinAt_morseTreeComparison_of_nonneg hφp hφq hφr hφs hf₀ hx₀ ht.le).mono
      (inter_subset_inter_right _ hsub)

/-- **At fixed length the comparison maps vary continuously along all trees**, those of length zero
included: the restriction of the comparison map at `x` to `0 × Vp` is continuous at every tree `x₀`,
within the tree slice. At a tree of length zero the comparison map itself jumps in the direction of
the length, as the internal edge changes from a trajectory of `Y` to one of `Y'`, but on `0 × Vp`
the two shapes have the same limit, the normal coordinates of the three leaves at the four-valent
vertex. No index or transversality condition is needed. -/
theorem continuousWithinAt_morseTreeComparison_comp_inr (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {x₀ : ℝ × M}
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :
    ContinuousWithinAt (fun x ↦ (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).comp
        (ContinuousLinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)))
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) x₀ := by
  by_cases ht : x₀.1 = 0
  · -- The trees near `x₀` have nonpositive or nonnegative length.
    rw [← inter_union_compl (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
      {y : ℝ × M | y.1 ≤ 0}]
    refine ContinuousWithinAt.union ?_ ?_
    · refine ((continuousWithinAt_prod_of_nonpos hφp hφq hφr hφs hf₀ hx₀ ht.le).clm_comp
        (continuousWithinAt_const (b := ContinuousLinearMap.inr ℝ ℝ _))).congr_of_mem
          (fun y hy ↦ ?_) ⟨hx₀, ht.le⟩
      exact ContinuousLinearMap.ext fun w ↦ (prod_apply_zero_mk_eq_of_nonpos hy.2 w).symm
    · have hsub : {y : ℝ × M | y.1 ≤ 0}ᶜ ⊆ {y : ℝ × M | 0 ≤ y.1} :=
        fun y (hy : ¬y.1 ≤ 0) ↦ mem_ofPred.2 (not_le.1 hy).le
      exact ((continuousWithinAt_morseTreeComparison_of_nonneg hφp hφq hφr hφs hf₀ hx₀ ht.ge).mono
        (inter_subset_inter_right _ hsub)).clm_comp continuousWithinAt_const
  · exact (continuousWithinAt_morseTreeComparison hφp hφq hφr hφs hf₀ hx₀ ht).clm_comp
      continuousWithinAt_const

end Continuity

/-! ### The orientation of the tree slice -/

section Orientation

variable {k : ℕ}

variable (hX₀ hX₁ hX₂ hX₃ hY hY' φp φq φr φs) in
/-- The **orientation of the tree slice** from `p` to `q`, `r` and `s` at one of its trees `x`: the
orientation of the kernel of the comparison map `C : ℝ × Vp → Vq × Vr × Vs` induced, subspace first,
by the standard orientation of the line of signed lengths followed by the orientation `o₀` of `Vp`,
and by the ordered product orientation `o₁ × o₂ × o₃` of `Vq × Vr × Vs`. This is the convention
`ℝ ⊕ T W^u_{X₀}(p) = T (tree slice) ⊕ T W^u_{X₁}(q) ⊕ T W^u_{X₂}(r) ⊕ T W^u_{X₃}(s)`. It is
defined when `C` is onto, which holds at every tree for data that are Morse–Smale for trees
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.surjective_morseTreeComparison`), and `k` is
the dimension `ind p - ind q - ind r - ind s + 1` of the tree slice. -/
noncomputable def morseTreeSliceOrientation
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) (x : ℝ × M)
    (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    Orientation ℝ
      (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap)
      (Fin k) :=
  Orientation.shortExactLeft
    (LinearMap.ker
      (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap).subtype_injective
    (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_prod_of_surjective_prod_prod hC hk)
    (φq.finrank_negativeWeight_fun_prod_prod φr φs)
    (Orientation.reindex ℝ _ (finCongr hk)
      ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (Module.finrank_self ℝ)
        φp.finrank_negativeWeight_fun))
    (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
      φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs))

variable (hX₀ hX₁ hX₂ hX₃ hY hY' φp φq φr φs) in
/-- The defining formula of the orientation of a tree slice,
`TauCeti.IsAdaptedPseudoGradient.morseTreeSliceOrientation`. -/
theorem morseTreeSliceOrientation_def
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))) (x : ℝ × M)
    (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC =
      Orientation.shortExactLeft
        (LinearMap.ker
          (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_prod_of_surjective_prod_prod hC hk)
        (φq.finrank_negativeWeight_fun_prod_prod φr φs)
        (Orientation.reindex ℝ _ (finCongr hk)
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (Module.finrank_self ℝ)
            φp.finrank_negativeWeight_fun))
        (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
          φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs)) :=
  (rfl)

variable
  {o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r))}
  {o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}
  {hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
    (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))}

/-- The orientation of the tree slice, followed by `o₁ × o₂ × o₃`, induces the standard orientation
of the line of signed lengths followed by `o₀` on `ℝ × Vp`. -/
@[simp]
theorem shortExact_morseTreeSliceOrientation
    (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x))
    (ha : Module.finrank ℝ
      (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap) = k)
    (hc : Module.finrank ℝ (({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ) ×
        ({i // φs.weight i < 0} → ℝ)) =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)) :
    Orientation.shortExact
        (LinearMap.ker
          (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC
        (hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC)
        (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
          φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs)) ha hc =
      Orientation.reindex ℝ _ (finCongr hk)
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun) :=
  Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- **The characterization of the orientation of the tree slice**: it is the unique orientation of
the kernel of the comparison map which, followed by `o₁ × o₂ × o₃`, induces the standard orientation
of the line of signed lengths followed by `o₀`. -/
theorem morseTreeSliceOrientation_eq_iff
    (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x))
    (ha : Module.finrank ℝ
      (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap) = k)
    (hc : Module.finrank ℝ (({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ) ×
        ({i // φs.weight i < 0} → ℝ)) =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s))
    (o : Orientation ℝ
      (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap)
      (Fin k)) :
    hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC = o ↔
      Orientation.shortExact
        (LinearMap.ker
          (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap).subtype_injective
          (LinearMap.exact_subtype_ker_map _) hC o
          (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
            φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs)) ha hc =
        Orientation.reindex ℝ _ (finCongr hk)
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (Module.finrank_self ℝ)
            φp.finrank_negativeWeight_fun) :=
  Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _

/-- **The positive bases of the tree slice.** Let `b` be a basis of the kernel of the comparison map
`C`, `e₁`, `e₂` and `e₃` bases of `Vq`, `Vr` and `Vs`, and `B` a basis of `ℝ × Vp` made of `b`
followed by lifts along `C` of the vectors of the ordered basis of `Vq × Vr × Vs` made of `e₁`, `e₂`
and `e₃`. Then `b` is positive for the orientation of the tree slice defined by `o₀` and the
orientations of `e₁`, `e₂` and `e₃` exactly when `B` is positive for the standard orientation of the
line of signed lengths followed by `o₀`. -/
theorem morseTreeSliceOrientation_eq_orientation_iff
    (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x))
    (b : Module.Basis (Fin k) ℝ
      (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap))
    (e₁ : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)) ℝ ({i // φq.weight i < 0} → ℝ))
    (e₂ : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) ℝ ({i // φr.weight i < 0} → ℝ))
    (e₃ : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)) ℝ ({i // φs.weight i < 0} → ℝ))
    (B : Module.Basis (Fin (k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))) ℝ
      (ℝ × ({i // φp.weight i < 0} → ℝ)))
    (hB₁ : ∀ i, B (Fin.castAdd _ i) = b i)
    (hB₂ : ∀ j, hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x (B (Fin.natAdd k j)) =
      (e₁.prod ((e₂.prod e₃).reindex finSumFinEquiv)).reindex finSumFinEquiv j) :
    hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ e₁.orientation e₂.orientation
        e₃.orientation hk x hC = b.orientation ↔
      B.orientation = Orientation.reindex ℝ _ (finCongr hk)
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun) := by
  rw [morseTreeSliceOrientation_eq_iff hC (finrank_ker_prod_of_surjective_prod_prod hC hk)
      (φq.finrank_negativeWeight_fun_prod_prod φr φs), Orientation.prod_basis_orientation e₂ e₃,
    Orientation.prod_basis_orientation,
    Orientation.shortExact_basis_orientation _ _ _ _ _ b _ B hB₁ hB₂]

/-- **Reversing the orientation at the root reverses the orientation of the tree slice.** -/
@[simp]
theorem morseTreeSliceOrientation_neg_root
    (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs (-o₀) o₁ o₂ o₃ hk x hC =
      -hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC := by
  rw [morseTreeSliceOrientation_def, morseTreeSliceOrientation_def, Orientation.prod_neg_right,
    Orientation.reindex_neg, Orientation.shortExactLeft_neg_left]

/-- **Reversing the orientation at the first leaf reverses the orientation of the tree slice.** -/
@[simp]
theorem morseTreeSliceOrientation_neg_firstLeaf
    (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ (-o₁) o₂ o₃ hk x hC =
      -hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC := by
  rw [morseTreeSliceOrientation_def, morseTreeSliceOrientation_def, Orientation.prod_neg_left,
    Orientation.shortExactLeft_neg_right]

/-- **Reversing the orientation at the second leaf reverses the orientation of the tree slice.** -/
@[simp]
theorem morseTreeSliceOrientation_neg_secondLeaf
    (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ (-o₂) o₃ hk x hC =
      -hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC := by
  rw [morseTreeSliceOrientation_def, morseTreeSliceOrientation_def, Orientation.prod_neg_left,
    Orientation.prod_neg_right, Orientation.shortExactLeft_neg_right]

/-- **Reversing the orientation at the third leaf reverses the orientation of the tree slice.** -/
@[simp]
theorem morseTreeSliceOrientation_neg_thirdLeaf
    (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x)) :
    hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ (-o₃) hk x hC =
      -hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC := by
  rw [morseTreeSliceOrientation_def, morseTreeSliceOrientation_def, Orientation.prod_neg_right,
    Orientation.prod_neg_right, Orientation.shortExactLeft_neg_right]

variable (hφp : ∀ y ∈ φp.toChart.source,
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
include hφp hφq hφr hφs

/-- **The orientation of the tree slice is locally constant.** Let `x₀` be a tree of nonzero length
at which the comparison map is onto, `b₀` a basis of its kernel, and `v x` families of vectors of
`ℝ × Vp` tending to `b₀` as `x` tends to `x₀` in the tree slice. Then at the trees `x` near `x₀`, a
basis of the kernel of the comparison map at `x` made of the vectors `v x` is positive for the
orientation of the tree slice at `x` exactly when `b₀` is positive for the orientation at `x₀`. -/
theorem eventually_morseTreeSliceOrientation_eq_iff
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {x₀ : ℝ × M}
    (hx₀ : x₀ ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) (ht : x₀.1 ≠ 0)
    (hC₀ : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x₀))
    (b₀ : Module.Basis (Fin k) ℝ
      (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x₀).toLinearMap))
    {v : ℝ × M → Fin k → ℝ × ({i // φp.weight i < 0} → ℝ)}
    (hv : Tendsto v (𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] x₀)
      (𝓝 fun i ↦ (b₀ i : ℝ × ({i // φp.weight i < 0} → ℝ)))) :
    ∀ᶠ x in 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s] x₀,
      ∀ (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x))
        (b : Module.Basis (Fin k) ℝ
          (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap)),
        (∀ i, (b i : ℝ × ({i // φp.weight i < 0} → ℝ)) = v x i) →
        (hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC =
            b.orientation ↔
          hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x₀ hC₀ =
            b₀.orientation) := by
  -- The local constancy of the orientations of the kernels of a continuous family of surjections.
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (continuousWithinAt_morseTreeComparison hφp hφq hφr hφs hf₀ hx₀ ht) hC₀ b₀ hv
    (φq.finrank_negativeWeight_fun_prod_prod φr φs)
    (Orientation.reindex ℝ _ (finCongr hk)
      ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (Module.finrank_self ℝ)
        φp.finrank_negativeWeight_fun))
    (o₁.prod (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
      φq.finrank_negativeWeight_fun (φr.finrank_negativeWeight_fun_prod φs))]
    with x hx hC b hb
  rw [eq_comm, eq_comm (a := hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂
    o₃ hk x₀ hC₀)]
  exact hx hC (finrank_ker_prod_of_surjective_prod_prod hC hk) b hb

end Orientation

/-! ### Changing the Morse charts -/

section ChartChange

variable {φp' : MorseChart E f₀ p} {φq' : MorseChart E f₁ q} {φr' : MorseChart E f₂ r}
  {φs' : MorseChart E f₃ s} {k : ℕ}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφp' : ∀ y ∈ φp'.toChart.source,
    φp'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp'.toChart y (X₀ y)) =
      fun i ↦ -(φp'.weight i * φp'.coord (φp'.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφq' : ∀ y ∈ φq'.toChart.source,
    φq'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq'.toChart y (X₁ y)) =
      fun i ↦ -(φq'.weight i * φq'.coord (φq'.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφr' : ∀ y ∈ φr'.toChart.source,
    φr'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr'.toChart y (X₂ y)) =
      fun i ↦ -(φr'.weight i * φr'.coord (φr'.toChart y) i))
  (hφs : ∀ y ∈ φs.toChart.source,
    φs.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φs.toChart y (X₃ y)) =
      fun i ↦ -(φs.weight i * φs.coord (φs.toChart y) i))
  (hφs' : ∀ y ∈ φs'.toChart.source,
    φs'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φs'.toChart y (X₃ y)) =
      fun i ↦ -(φs'.weight i * φs'.coord (φs'.toChart y) i))
include hφp hφp' hφq hφq' hφr hφr' hφs hφs'

/-- **The comparison map in other Morse charts.** At a tree from `p` to `q`, `r` and `s`, replacing
the Morse charts `φp`, `φq`, `φr` and `φs` by `φp'`, `φq'`, `φr'` and `φs'` composes the comparison
map with `id × (change of negative coordinates)` at the source and the product of the changes of
negative coordinates of the three leaves at the target. -/
theorem morseTreeComparison_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (z : ℝ × ({i // φp.weight i < 0} → ℝ)) :
    hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp' φq' φr' φs' x
        ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp') z) =
      ((φq.negativeChange φq').prodCongr
          ((φr.negativeChange φr').prodCongr (φs.negativeChange φs')))
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x z) := by
  rcases lt_or_ge x.1 0 with ht | ht
  · obtain ⟨hp, hs, hq, hr⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (t := x.1) (v := x.2)
        ht.le).1 hx
    simp only [morseTreeComparison_apply_of_neg _ _ _ _ _ _ _ _ _ _ ht,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
      unstableFrame_negativeChange hφp hφp' hf₀ hp, negativeChange_stableNormal hφq hφq' hq,
      negativeChange_stableNormal hφr hφr' hr, negativeChange_stableNormal hφs hφs' hs]
  · obtain ⟨hp, hq, hr, hs⟩ :=
      (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (t := x.1) (v := x.2) ht).1 hx
    simp only [morseTreeComparison_apply_of_nonneg _ _ _ _ _ _ _ _ _ _ ht,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
      unstableFrame_negativeChange hφp hφp' hf₀ hp, negativeChange_stableNormal hφq hφq' hq,
      negativeChange_stableNormal hφr hφr' hr, negativeChange_stableNormal hφs hφs' hs]

/-- **The kernel of the comparison map in other Morse charts.** At a tree from `p` to `q`, `r` and
`s`, the identity of the line of signed lengths times the change of negative coordinates at `p`
carries the kernel of the comparison map in the charts `φp`, `φq`, `φr`, `φs` onto the kernel of the
comparison map in the charts `φp'`, `φq'`, `φr'`, `φs'`. -/
theorem map_ker_morseTreeComparison_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :
    (LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap).map
        ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp') :
          ℝ × ({i // φp.weight i < 0} → ℝ) →ₗ[ℝ] ℝ × ({i // φp'.weight i < 0} → ℝ)) =
      LinearMap.ker (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp' φq' φr' φs' x).toLinearMap := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext z
  obtain ⟨z, rfl⟩ := ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp')).surjective z
  simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe,
    morseTreeComparison_negativeChange hφp hφp' hφq hφq' hφr hφr' hφs hφs' hf₀ hx,
    LinearEquiv.map_eq_zero_iff]

/-- **The orientation of the tree slice does not depend on the Morse charts.** At a tree from `p`
to `q`, `r` and `s`, replacing the Morse charts `φp`, `φq`, `φr` and `φs` by `φp'`, `φq'`, `φr'`
and `φs'` and transporting `o₀`, `o₁`, `o₂` and `o₃` along the changes of negative coordinates
transports the orientation of the tree slice along the isomorphism of the kernels of the comparison
maps induced by the identity of the line of signed lengths times the change of negative coordinates
at `p`. -/
theorem morseTreeSliceOrientation_map_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hC : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x))
    (hC' : Surjective (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp' φq' φr' φs' x)) :
    hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp' φq' φr' φs'
        (Orientation.map _ (φp.negativeChange φp') o₀)
        (Orientation.map _ (φq.negativeChange φq') o₁)
        (Orientation.map _ (φr.negativeChange φr') o₂)
        (Orientation.map _ (φs.negativeChange φs') o₃) hk x hC' =
      Orientation.map _ (((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp')).ofSubmodules
          _ _ (map_ker_morseTreeComparison_negativeChange hφp hφp' hφq hφq' hφr hφr' hφs hφs' hf₀
            hx))
        (hX₀.morseTreeSliceOrientation hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk x hC) := by
  have hK := map_ker_morseTreeComparison_negativeChange hφp hφp' hφq hφq' hφr hφr' hφs hφs' hf₀ hx
  set eK := ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp')).ofSubmodules _ _ hK
  have hroot : (Module.Basis.singleton (Fin 1) ℝ).orientation.prod
      (Orientation.map _ (φp.negativeChange φp') o₀) (Module.finrank_self ℝ)
        φp'.finrank_negativeWeight_fun =
      Orientation.map _ ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp'))
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod o₀ (Module.finrank_self ℝ)
          φp.finrank_negativeWeight_fun) := by
    rw [Orientation.map_prod, Orientation.map_refl, Equiv.refl_apply]
  rw [morseTreeSliceOrientation_eq_iff hC' (finrank_ker_prod_of_surjective_prod_prod hC' hk)
      (φq'.finrank_negativeWeight_fun_prod_prod φr' φs'),
    ← Orientation.map_prod o₂ o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun,
    ← Orientation.map_prod o₁ _ φq.finrank_negativeWeight_fun
      (φr.finrank_negativeWeight_fun_prod φs),
    ← Orientation.map_shortExact
      (LinearMap.ker
        (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap).subtype_injective
      (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_prod_of_surjective_prod_prod hC hk)
      (φq.finrank_negativeWeight_fun_prod_prod φr φs) _ _ _ eK
      ((LinearEquiv.refl ℝ ℝ).prodCongr (φp.negativeChange φp'))
      ((φq.negativeChange φq').prodCongr
        ((φr.negativeChange φr').prodCongr (φs.negativeChange φs')))
      (LinearMap.ext fun z ↦ (LinearEquiv.ofSubmodules_apply _ hK z).symm)
      (LinearMap.ext fun z ↦
        morseTreeComparison_negativeChange hφp hφp' hφq hφq' hφr hφr' hφs hφs' hf₀ hx z),
    shortExact_morseTreeSliceOrientation, hroot, Orientation.map_reindex]

end ChartChange

end IsAdaptedPseudoGradient

end TauCeti
