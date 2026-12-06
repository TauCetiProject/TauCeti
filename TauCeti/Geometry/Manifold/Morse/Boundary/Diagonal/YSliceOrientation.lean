/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.CupProduct
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Transverse
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Orientation
import TauCeti.Analysis.Normed.Module.Orientation

/-!
# Orientations of the Y-slices of a Morse–Smale triple

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them forming a Morse–Smale triple
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`), and let `p`, `q` and `r` be critical points
of `f₀`, `f₁` and `f₂`. The Y-slice `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`
(`TauCeti.IsAdaptedPseudoGradient.morseYSlice`) is a manifold of dimension
`k = ind p - ind q - ind r`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.exists_morseYSlice_isManifold`). Its points
are the vertices of the Y-shaped flow lines counted by the Morse diagonal and the Morse cup
product: rigid ones when `k = 0`, counted with the signs
`TauCeti.IsAdaptedPseudoGradient.morseYSign` by the integral Morse diagonal, and arcs when
`k = 1`, whose ends are the Y-flow lines broken at the root or at one of the two leaves
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.closure_morseYSlice_subset`). Comparing the
signed counts of these ends needs the arcs oriented. This file constructs the orientation of the
tangent space of the Y-slice at each of its points, following the convention

`T W^u_{X₀}(p) = T (W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)) ⊕ T W^u_{X₁}(q) ⊕ T W^u_{X₂}(r)`,

with the Y-slice first and the unstable manifolds of the two leaves, in their order, standing for
the normal spaces of their stable manifolds. The orientation of the Y-slice comes from the unstable
orientation of the root and the ordered coorientations of the two stable manifolds; no orientation
of `M` is used.

Fix Morse charts `φp`, `φq` and `φr` at `p`, `q` and `r` in which the pseudo-gradients are linear,
and orientations `o₀`, `o₁` and `o₂` of their spaces `Vp`, `Vq` and `Vr` of coordinates of negative
weight. At a point `y` of the Y-slice, the comparison map `C : Vp → Vq × Vr`
(`TauCeti.IsAdaptedPseudoGradient.morseYComparison`) reads the vector `Fp v` of the unstable frame
of `W^u_{X₀}(p)` through the normal coordinates of `W^s_{X₁}(q)` and of `W^s_{X₂}(r)`. For a
Morse–Smale triple:

* `C` is onto (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.surjective_morseYComparison`).
  Given normal coordinates `(w₁, w₂)`, transversality of `W^u_{X₀}(p)` and `W^s_{X₁}(q)` gives a
  tangent vector `a₁` of `W^u_{X₀}(p)` with normal coordinates `w₁` for `W^s_{X₁}(q)`, and
  transversality of their intersection to `W^s_{X₂}(r)` corrects it, within that intersection, to
  one with normal coordinates `w₂` for `W^s_{X₂}(r)`;
* its kernel is the tangent space of the Y-slice, read through the unstable frame
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.mem_ker_morseYComparison_iff`), of dimension
  `k` (`TauCeti.IsAdaptedPseudoGradient.finrank_ker_morseYComparison`).

So `0 → ker C → Vp → Vq × Vr → 0` is a short exact sequence, and `o₀` and the ordered product
orientation `o₁ × o₂` (`Orientation.prod`) induce an orientation of `ker C`, subspace first
(`Orientation.shortExactLeft`). This is the orientation of the Y-slice at `y`
(`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`). Concretely, a basis of `ker C` is
positive exactly when it is followed to an `o₀`-positive basis of `Vp` by lifts along `C` of an
`o₁`-positive basis of `Vq` and then of an `o₂`-positive basis of `Vr`
(`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation_eq_orientation_iff`).

When `k = 0` the comparison map is an isomorphism
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.bijective_morseYComparison`), and whether it
carries `o₀` to `o₁ × o₂` is the sign `TauCeti.IsAdaptedPseudoGradient.morseYSign` of the point,
which is therefore `±1` at every point of a rigid Y-slice. Hence for a Morse–Smale triple of
Morse–Smale pseudo-gradients the integral Morse diagonal and the integral cup product reduce modulo
two to the mod-two ones of the Y-slices, without further hypotheses
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.signedMorseDiagonalMap_zmod_two`,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.signedMorseCupProduct_zmod_two`).

The orientation reverses when any of `o₀`, `o₁` and `o₂` does
(`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation_neg_root`,
`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation_neg_firstLeaf`,
`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation_neg_secondLeaf`), and it does not depend on
the Morse charts: changing them and transporting `o₀`, `o₁` and `o₂` along the changes of negative
coordinates transports the orientation along the induced isomorphism of the kernels
(`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation_map_negativeChange`).

The comparison map depends continuously on the point of the Y-slice
(`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_morseYComparison`), so the orientation is
locally constant along the Y-slice
(`TauCeti.IsAdaptedPseudoGradient.eventually_morseYSliceOrientation_eq_iff`). This is what makes the
pointwise orientations an orientation of the arcs of the one-dimensional Y-slices, whose oriented
ends the integral Leibniz rule of the cup product needs. Near those ends the orientation is
computed in `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.RootBroken` and
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.LeafBroken`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`: the orientation of the tangent space of
  `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` at one of its points.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`:

* `surjective_morseYComparison`, `bijective_morseYComparison`: the comparison map is onto, and an
  isomorphism on rigid Y-slices.
* `mem_ker_morseYComparison_iff`: its kernel is the tangent space of the Y-slice.
* `morseYSign_eq_one_or_eq_neg_one`, `intCast_signedMorseYCount`: the signs of the points of a rigid
  Y-slice are `±1`, and the signed count reduces modulo two to the number of points.
* `signedMorseDiagonalMap_zmod_two`, `signedMorseCupProduct_zmod_two`: the mod-two reductions of the
  integral Morse diagonal and cup product.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `tendsto_morseYComparison_of_tendsto_pairComparison`: the comparison maps converge when their
  two pair components do.
* `finrank_ker_add_of_surjective_prod`, `finrank_ker_of_surjective_prod`: a surjection
  `Vp → Vq × Vr` has a kernel of dimension `ind p - ind q - ind r`.
* `finrank_ker_morseYComparison_add`, `finrank_ker_morseYComparison`: where it is onto, the kernel
  of the comparison map has dimension `ind p - ind q - ind r`.
* `shortExact_morseYSliceOrientation`, `morseYSliceOrientation_eq_iff`: the orientation is the
  unique one inducing `o₀` with the subspace first.
* `morseYSliceOrientation_eq_orientation_iff`: its positive bases.
* `morseYSliceOrientation_neg_root`, `morseYSliceOrientation_neg_firstLeaf`,
  `morseYSliceOrientation_neg_secondLeaf`: reversing an orientation of an unstable manifold reverses
  it.
* `map_ker_morseYComparison_negativeChange`, `morseYSliceOrientation_map_negativeChange`: it does
  not depend on the Morse charts.
* `continuousWithinAt_morseYComparison`, `continuousOn_morseYComparison`: the comparison maps vary
  continuously along the Y-slice.
* `eventually_morseYSliceOrientation_eq_iff`: the orientation is locally constant along the Y-slice.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (Y-flow lines,
  their transversality, and their orientations by the unstable orientation of the root and the
  coorientations of the leaves).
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
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {p q r : M}
  {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q} {φr : MorseChart E f₂ r}

/-! ### The comparison map on the Y-slice -/

section Comparison

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφq hφr

/-- **The comparison maps vary continuously on the Y-slice.** The comparison map at `y` is
continuous at every point of `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` within it, as a function of
`y` with values in the fixed space of linear maps from `Vp` to `Vq × Vr`. No index or
transversality condition is needed. -/
theorem continuousWithinAt_morseYComparison (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y₀ : M}
    (hy₀ : y₀ ∈ hX₀.morseYSlice hX₁ hX₂ p q r) :
    ContinuousWithinAt (hX₀.morseYComparison hX₁ hX₂ φp φq φr)
      (hX₀.morseYSlice hX₁ hX₂ p q r) y₀ := by
  obtain ⟨hp, hq, hr⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy₀
  have hsq : hX₀.morseYSlice hX₁ hX₂ p q r ⊆ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q :=
    fun y hy ↦ ⟨((hX₀.mem_morseYSlice hX₁ hX₂).1 hy).1, ((hX₀.mem_morseYSlice hX₁ hX₂).1 hy).2.1⟩
  have hsr : hX₀.morseYSlice hX₁ hX₂ p q r ⊆ hX₀.flow.unstableSet p ∩ hX₂.flow.stableSet r :=
    fun y hy ↦ ⟨((hX₀.mem_morseYSlice hX₁ hX₂).1 hy).1, ((hX₀.mem_morseYSlice hX₁ hX₂).1 hy).2.2⟩
  -- The two components are the comparison maps of the pairs `(X₀, X₁)` and `(X₀, X₂)`.
  refine continuousWithinAt_clm_apply.2 fun v ↦ ?_
  convert (continuousWithinAt_clm_apply.1
      ((continuousWithinAt_pairComparison hφp hφq hf₀ ⟨hp, hq⟩).mono hsq) v).prodMk
    (continuousWithinAt_clm_apply.1
      ((continuousWithinAt_pairComparison hφp hφr hf₀ ⟨hp, hr⟩).mono hsr) v) using 1
  funext y
  rw [morseYComparison_apply, pairComparison_apply, pairComparison_apply]

/-- **The comparison maps vary continuously on all of the Y-slice.** -/
theorem continuousOn_morseYComparison (hf₀ : IsMorse 𝓘(ℝ, E) f₀) :
    ContinuousOn (hX₀.morseYComparison hX₁ hX₂ φp φq φr) (hX₀.morseYSlice hX₁ hX₂ p q r) :=
  fun _ hy ↦ continuousWithinAt_morseYComparison hφp hφq hφr hf₀ hy

namespace IsMorseSmaleTriple

/-- **The comparison map of a Morse–Smale triple is onto.** At every point `y` of
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, the comparison map `Vp → Vq × Vr` is surjective. -/
theorem surjective_morseYComparison (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y : M} (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ p q r) :
    Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y) := by
  -- Write `U`, `S₁` and `S₂` for the tangent spaces of the three manifolds at `y`. By
  -- `U + S₁ = T_y M` a vector `a₁` of `U` has the prescribed normal coordinates `w₁` for
  -- `W^s_{X₁}(q)`; by `(U ∩ S₁) + S₂ = T_y M` a vector `c` of `U ∩ S₁` corrects `a₁` to a vector
  -- `a₁ + c` of `U` with the prescribed normal coordinates `w₂` for `W^s_{X₂}(r)`, and adding `c`
  -- does not change the normal coordinates for `W^s_{X₁}(q)`, which vanish on `S₁`.
  obtain ⟨hp, hq, hr⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy
  obtain ⟨h₁, h₂⟩ := h.span_mtangentConeAt_sup_eq_top_and_inf_sup_eq_top hy
  rintro ⟨w₁, w₂⟩
  obtain ⟨v₁, hv₁⟩ := hX₀.surjective_stableNormal_comp_unstableFrame hφp hφq hf₀ ⟨hp, hq⟩ h₁ w₁
  obtain ⟨u₂, rfl⟩ : ∃ u : E, hX₂.stableNormal φr y u = w₂ :=
    hX₂.surjective_stableNormal_of_mem hφr hr w₂
  obtain ⟨a₁, ha₁⟩ : ∃ a : E, hX₀.unstableFrame φp y v₁ = a := ⟨_, rfl⟩
  -- Split `u₂ - a₁` along `(U ∩ S₁) + S₂ = T_y M`.
  have hmem : u₂ - a₁ ∈
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) y) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet q) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet r) y) : Submodule ℝ E) := by
    rw [h₂]
    exact Submodule.mem_top
  obtain ⟨c, hc, s, hs, hcs⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨v₂, hv₂⟩ := (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hp) c).2 hc.1
  have hF : hX₀.unstableFrame φp y (v₁ + v₂) = a₁ + c := by
    rw [map_add, hv₂, ha₁]
    -- The addition of `TangentSpace 𝓘(ℝ, E) y` is by definition that of the model space `E`.
    rfl
  have hsum : a₁ + c + s = u₂ := by
    rw [add_assoc, hcs]
    abel
  refine ⟨v₁ + v₂, Prod.ext ?_ ?_⟩ <;> simp only [morseYComparison_apply, hF]
  · have hw₁ : hX₁.stableNormal φq y a₁ = w₁ := by
      rw [← ha₁]
      exact hv₁
    exact (stableNormal_add_of_mem_span hφq hq a₁ hc.2).trans hw₁
  · rw [← hsum]
    exact (stableNormal_add_of_mem_span hφr hr _ hs).symm

/-- **The kernel of the comparison map is the tangent space of the Y-slice.** For a Morse–Smale
triple, at a point `y` of `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, the unstable frame of `X₀`
carries a vector `v` to a vector tangent to the Y-slice exactly when the comparison map vanishes on
`v`. -/
theorem mem_ker_morseYComparison_iff (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y : M} (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ p q r)
    (v : {i // φp.weight i < 0} → ℝ) :
    v ∈ LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap ↔
      hX₀.unstableFrame φp y v ∈ Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX₀.morseYSlice hX₁ hX₂ p q r) y) := by
  obtain ⟨hp, hq, hr⟩ := (hX₀.mem_morseYSlice hX₁ hX₂).1 hy
  have hu : hX₀.unstableFrame φp y v ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) y) :=
    (Set.ext_iff.1 (hX₀.range_unstableFrame hφp hf₀ hp) _).1 ⟨v, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, morseYComparison_apply, Prod.mk_eq_zero,
    h.span_mtangentConeAt_morseYSlice hf₀ hy, stableNormal_eq_zero_iff hφq hq,
    stableNormal_eq_zero_iff hφr hr]
  exact ⟨fun h ↦ ⟨⟨hu, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩

end IsMorseSmaleTriple

end Comparison

/-- **Comparison maps converge when their two components do.** If the comparison maps of the pairs
`(X₀, X₁)` and `(X₀, X₂)` at points `wₙ` tend to `G₁` and `G₂`, then the comparison maps of the
triple at `wₙ` tend to the pair of `G₁` and `G₂`. -/
theorem tendsto_morseYComparison_of_tendsto_pairComparison {ι : Type*} {l : Filter ι} {w : ι → M}
    {G₁ : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ({i // φq.weight i < 0} → ℝ)}
    {G₂ : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ({i // φr.weight i < 0} → ℝ)}
    (h₁ : Tendsto (fun n ↦ hX₀.pairComparison hX₁ φp φq (w n)) l (𝓝 G₁))
    (h₂ : Tendsto (fun n ↦ hX₀.pairComparison hX₂ φp φr (w n)) l (𝓝 G₂)) :
    Tendsto (fun n ↦ hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)) l (𝓝 (G₁.prod G₂)) := by
  -- The comparison map of the triple is the pair of those of the pairs, and pairing continuous
  -- linear maps is continuous.
  have hC : (fun n ↦ hX₀.morseYComparison hX₁ hX₂ φp φq φr (w n)) =
      fun n ↦ (hX₀.pairComparison hX₁ φp φq (w n)).prod (hX₀.pairComparison hX₂ φp φr (w n)) := by
    funext n
    ext v : 1
    rw [morseYComparison_apply, ContinuousLinearMap.prod_apply, pairComparison_apply,
      pairComparison_apply]
  rw [hC]
  exact ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.tendsto _).comp (h₁.prodMk_nhds h₂)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **The dimension of the kernel of a surjection onto the leaf directions.** A surjective linear
map `G : Vp → Vq × Vr`, such as the comparison map at a point of the Y-slice or its limit near a
broken Y-flow line, has a kernel of dimension `ind p - ind q - ind r`. -/
theorem finrank_ker_add_of_surjective_prod
    {G : ({i // φp.weight i < 0} → ℝ) →L[ℝ]
      ({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ)} (hG : Surjective G) :
    Module.finrank ℝ (LinearMap.ker G.toLinearMap) +
      (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p := by
  have h := LinearMap.finrank_range_add_finrank_ker G.toLinearMap
  rw [LinearMap.range_eq_top.2 hG, finrank_top, φq.finrank_negativeWeight_fun_prod φr,
    φp.finrank_negativeWeight_fun] at h
  omega

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **The dimension of the kernel of a surjection onto the leaf directions**, when
`ind p = k + (ind q + ind r)`. -/
theorem finrank_ker_of_surjective_prod {k : ℕ}
    {G : ({i // φp.weight i < 0} → ℝ) →L[ℝ]
      ({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ)} (hG : Surjective G)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) :
    Module.finrank ℝ (LinearMap.ker G.toLinearMap) = k := by
  have := finrank_ker_add_of_surjective_prod hG
  omega

/-- **The dimension of the kernel of the comparison map.** Where the comparison map is onto, as at
every point of the Y-slice for a Morse–Smale triple
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.surjective_morseYComparison`), its kernel, the
tangent space of the Y-slice, has dimension `ind p - ind q - ind r`. -/
theorem finrank_ker_morseYComparison_add {y : M}
    (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y)) :
    Module.finrank ℝ (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap) +
      (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p :=
  finrank_ker_add_of_surjective_prod hC

/-- **The dimension of the Y-slice.** Where the comparison map is onto, its kernel has dimension
`k` when `ind p = k + (ind q + ind r)`. This is the dimension at which
`TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation` orients the kernel. -/
theorem finrank_ker_morseYComparison {y : M} {k : ℕ}
    (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) :
    Module.finrank ℝ (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap) = k :=
  finrank_ker_of_surjective_prod hC hk

/-! ### Rigid Y-slices -/

namespace IsMorseSmaleTriple

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφq hφr

/-- **The comparison map is an isomorphism on a rigid Y-slice.** For a Morse–Smale triple with
`ind p = ind q + ind r`, at every point of `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` the comparison
map `Vp → Vq × Vr` is bijective. -/
theorem bijective_morseYComparison (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) {y : M}
    (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ p q r) :
    Bijective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y) := by
  -- It is onto between spaces of the same dimension.
  have hs := h.surjective_morseYComparison hφp hφq hφr hf₀ hy
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [φp.finrank_negativeWeight_fun, φq.finrank_negativeWeight_fun_prod φr, hpqr]

/-- **The sign of a point of a rigid Y-slice is `±1`.** -/
theorem morseYSign_eq_one_or_eq_neg_one (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    {o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
    {o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
    {o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r))}
    {hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r} {y : M}
    (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ p q r) :
    hX₀.morseYSign hX₁ hX₂ φp φq φr o₀ o₁ o₂ hpqr y = 1 ∨
      hX₀.morseYSign hX₁ hX₂ φp φq φr o₀ o₁ o₂ hpqr y = -1 :=
  morseYSign_eq_one_or_eq_neg_one_of_bijective
    (h.bijective_morseYComparison hφp hφq hφr hf₀ hpqr hy)

/-- **The signed count reduces to the number of points modulo two.** For a Morse–Smale triple of
Morse–Smale pseudo-gradients adapted to Morse functions, the signed count of
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, for `ind p = ind q + ind r`, is its number of points
modulo two. -/
theorem intCast_signedMorseYCount (h : IsMorseSmaleTriple hX₀ hX₁ hX₂)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (hpqr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :
    (hX₀.signedMorseYCount hX₁ hX₂ φp φq φr o₀ o₁ o₂ hpqr : ZMod 2) =
      ((hX₀.morseYSlice hX₁ hX₂ p q r).ncard : ZMod 2) :=
  IsAdaptedPseudoGradient.intCast_signedMorseYCount
    (h.finite_morseYSlice h₀ h₁ h₂ hf₀ hf₁ hf₂ hpqr.le)
    fun _ hy ↦ h.bijective_morseYComparison hφp hφq hφr hf₀ hpqr hy

end IsMorseSmaleTriple

/-! ### The integral diagonal and cup product modulo two -/

namespace IsMorseSmaleTriple

variable {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  (h : IsMorseSmaleTriple hX₀ hX₁ hX₂) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (h₂ : hX₂.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
include h h₀ h₁ h₂ hf₀

/-- **The integral Morse diagonal of a Morse–Smale triple modulo two is the mod-two Morse
diagonal.** For a Morse–Smale triple of Morse–Smale pseudo-gradients adapted to Morse functions,
the integral Morse diagonal with coefficients in `ZMod 2` is the mod-two Morse diagonal
`TauCeti.morseDiagonalMap` of the Y-slices, whatever the orientations. -/
theorem signedMorseDiagonalMap_zmod_two :
    hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ (ZMod 2) =
      morseDiagonalMap f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂) :=
  -- The rigid Y-slices are finite and the comparison map is an isomorphism at each of their points.
  IsAdaptedPseudoGradient.signedMorseDiagonalMap_zmod_two hf₁ hf₂
    (fun _ _ _ hpqr ↦ h.finite_morseYSlice h₀ h₁ h₂ hf₀ hf₁ hf₂ hpqr.le)
    fun p q r hpqr _ hy ↦ h.bijective_morseYComparison (𝔬₀.coord_mfderiv_chart p)
      (𝔬₁.coord_mfderiv_chart q) (𝔬₂.coord_mfderiv_chart r) hf₀ hpqr hy

/-- **The integral cup product of a Morse–Smale triple modulo two is the mod-two cup product.** For
a Morse–Smale triple of Morse–Smale pseudo-gradients adapted to Morse functions, the integral cup
product with coefficients in `ZMod 2` is the mod-two cup product `TauCeti.morseCupProduct` of the
Y-slices, whatever the orientations. -/
theorem signedMorseCupProduct_zmod_two :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ (ZMod 2) =
      morseCupProduct f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂) :=
  IsAdaptedPseudoGradient.signedMorseCupProduct_zmod_two hf₁ hf₂
    (fun _ _ _ hpqr ↦ h.finite_morseYSlice h₀ h₁ h₂ hf₀ hf₁ hf₂ hpqr.le)
    fun p q r hpqr _ hy ↦ h.bijective_morseYComparison (𝔬₀.coord_mfderiv_chart p)
      (𝔬₁.coord_mfderiv_chart q) (𝔬₂.coord_mfderiv_chart r) hf₀ hpqr hy

end IsMorseSmaleTriple

/-! ### The orientation of the Y-slice -/

section Orientation

variable {y : M} {k : ℕ}

variable (hX₀ hX₁ hX₂ φp φq φr)

/-- The **orientation of the Y-slice** `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` at one of its
points `y`: the orientation of the kernel of the comparison map `C : Vp → Vq × Vr` induced, subspace
first, by the orientation `o₀` of `Vp` and the ordered product orientation `o₁ × o₂` of `Vq × Vr`.
This is the convention
`T W^u_{X₀}(p) = T (W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)) ⊕ T W^u_{X₁}(q) ⊕ T W^u_{X₂}(r)`. It
is defined when `C` is onto, which holds at every point of the Y-slice for a Morse–Smale triple
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.surjective_morseYComparison`), and `k` is the
dimension `ind p - ind q - ind r` of the Y-slice. -/
noncomputable def morseYSliceOrientation
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) (y : M)
    (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y)) :
    Orientation ℝ (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap) (Fin k) :=
  Orientation.shortExactLeft
    (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap).subtype_injective
    (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_morseYComparison hC hk)
    (φq.finrank_negativeWeight_fun_prod φr) (Orientation.reindex ℝ _ (finCongr hk) o₀)
    (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun)

/-- The defining formula of `TauCeti.IsAdaptedPseudoGradient.morseYSliceOrientation`. -/
theorem morseYSliceOrientation_def
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) (y : M)
    (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y)) :
    hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk y hC =
      Orientation.shortExactLeft
        (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_morseYComparison hC hk)
        (φq.finrank_negativeWeight_fun_prod φr) (Orientation.reindex ℝ _ (finCongr hk) o₀)
        (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun) :=
  (rfl)

variable {hX₀ hX₁ hX₂ φp φq φr}

variable
  {o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p))}
  {o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q))}
  {o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r))}
  {hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
    k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)}

/-- The orientation of the Y-slice, followed by `o₁ × o₂`, induces `o₀` on `Vp`. -/
@[simp]
theorem shortExact_morseYSliceOrientation
    (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y))
    (ha : Module.finrank ℝ
      (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap) = k)
    (hc : Module.finrank ℝ (({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ)) =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :
    Orientation.shortExact
        (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap).subtype_injective
        (LinearMap.exact_subtype_ker_map _) hC
        (hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk y hC)
        (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun) ha hc =
      Orientation.reindex ℝ _ (finCongr hk) o₀ :=
  Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- **The characterization of the orientation of the Y-slice**: it is the unique orientation of
the kernel of the comparison map which, followed by `o₁ × o₂`, induces `o₀`. -/
theorem morseYSliceOrientation_eq_iff (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y))
    (ha : Module.finrank ℝ
      (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap) = k)
    (hc : Module.finrank ℝ (({i // φq.weight i < 0} → ℝ) × ({i // φr.weight i < 0} → ℝ)) =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)
    (o : Orientation ℝ
      (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap) (Fin k)) :
    hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk y hC = o ↔
      Orientation.shortExact
        (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap).subtype_injective
          (LinearMap.exact_subtype_ker_map _) hC o
          (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun) ha hc =
        Orientation.reindex ℝ _ (finCongr hk) o₀ :=
  Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _

/-- **The positive bases of the Y-slice.** Let `b` be a basis of the kernel of the comparison map
`C`, `e₁` and `e₂` bases of `Vq` and `Vr`, and `B` a basis of `Vp` made of `b` followed by lifts
along `C` of the vectors of the ordered basis `(e₁, 0), (0, e₂)` of `Vq × Vr`. Then `b` is positive
for the orientation of the Y-slice defined by `o₀` and the orientations of `e₁` and `e₂` exactly
when `B` is positive for `o₀`. -/
theorem morseYSliceOrientation_eq_orientation_iff
    (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y))
    (b : Module.Basis (Fin k) ℝ
      (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap))
    (e₁ : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)) ℝ ({i // φq.weight i < 0} → ℝ))
    (e₂ : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) ℝ ({i // φr.weight i < 0} → ℝ))
    (B : Module.Basis (Fin (k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r))) ℝ ({i // φp.weight i < 0} → ℝ))
    (hB₁ : ∀ i, B (Fin.castAdd _ i) = b i)
    (hB₂ : ∀ j, hX₀.morseYComparison hX₁ hX₂ φp φq φr y (B (Fin.natAdd k j)) =
      (e₁.prod e₂).reindex finSumFinEquiv j) :
    hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ e₁.orientation e₂.orientation hk y hC =
        b.orientation ↔
      B.orientation = Orientation.reindex ℝ _ (finCongr hk) o₀ := by
  rw [morseYSliceOrientation_eq_iff hC (finrank_ker_morseYComparison hC hk)
      (φq.finrank_negativeWeight_fun_prod φr), Orientation.prod_basis_orientation,
    Orientation.shortExact_basis_orientation _ _ _ _ _ b _ B hB₁ hB₂]

/-- **Reversing the orientation at the root reverses the orientation of the Y-slice.** -/
@[simp]
theorem morseYSliceOrientation_neg_root
    (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y)) :
    hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr (-o₀) o₁ o₂ hk y hC =
      -hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk y hC := by
  rw [morseYSliceOrientation_def, morseYSliceOrientation_def, Orientation.reindex_neg,
    Orientation.shortExactLeft_neg_left]

/-- **Reversing the orientation at the first leaf reverses the orientation of the Y-slice.** -/
@[simp]
theorem morseYSliceOrientation_neg_firstLeaf
    (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y)) :
    hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ (-o₁) o₂ hk y hC =
      -hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk y hC := by
  rw [morseYSliceOrientation_def, morseYSliceOrientation_def, Orientation.prod_neg_left,
    Orientation.shortExactLeft_neg_right]

/-- **Reversing the orientation at the second leaf reverses the orientation of the Y-slice.** -/
@[simp]
theorem morseYSliceOrientation_neg_secondLeaf
    (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y)) :
    hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ (-o₂) hk y hC =
      -hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk y hC := by
  rw [morseYSliceOrientation_def, morseYSliceOrientation_def, Orientation.prod_neg_right,
    Orientation.shortExactLeft_neg_right]

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφq hφr

/-- **The orientation of the Y-slice is locally constant.** Let `y₀` be a point of
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` at which the comparison map is onto, `b₀` a basis of its
kernel, and `v y` families of vectors of `Vp` tending to `b₀` as `y` tends to `y₀` in the Y-slice.
Then at the points `y` of the Y-slice near `y₀`, a basis of the kernel of the comparison map at `y`
made of the vectors `v y` is positive for the orientation of the Y-slice at `y` exactly when `b₀` is
positive for the orientation at `y₀`. -/
theorem eventually_morseYSliceOrientation_eq_iff
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) {y₀ : M} (hy₀ : y₀ ∈ hX₀.morseYSlice hX₁ hX₂ p q r)
    (hC₀ : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y₀))
    (b₀ : Module.Basis (Fin k) ℝ
      (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y₀).toLinearMap))
    {v : M → Fin k → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v (𝓝[hX₀.morseYSlice hX₁ hX₂ p q r] y₀)
      (𝓝 fun i ↦ (b₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ y in 𝓝[hX₀.morseYSlice hX₁ hX₂ p q r] y₀,
      ∀ (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y))
        (b : Module.Basis (Fin k) ℝ
          (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap)),
        (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = v y i) →
        (hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk y hC = b.orientation ↔
          hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk y₀ hC₀ = b₀.orientation) := by
  -- The local constancy of the orientations of the kernels of a continuous family of surjections.
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (continuousWithinAt_morseYComparison hφp hφq hφr hf₀ hy₀) hC₀ b₀ hv
    (φq.finrank_negativeWeight_fun_prod φr) (Orientation.reindex ℝ _ (finCongr hk) o₀)
    (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun)]
    with y hy hC b hb
  rw [eq_comm,
    eq_comm (a := hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk y₀ hC₀)]
  exact hy hC (finrank_ker_morseYComparison hC hk) b hb

end Orientation

/-! ### Changing the Morse charts -/

section ChartChange

variable {φp' : MorseChart E f₀ p} {φq' : MorseChart E f₁ q} {φr' : MorseChart E f₂ r}
  {y : M} {k : ℕ}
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
include hφp hφp' hφq hφq' hφr hφr'

/-- **The kernel of the comparison map in other Morse charts.** At a point of the Y-slice, the
change of negative coordinates at `p` carries the kernel of the comparison map in the charts `φp`,
`φq`, `φr` onto the kernel of the comparison map in the charts `φp'`, `φq'`, `φr'`. -/
theorem map_ker_morseYComparison_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ p q r) :
    (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap).map
        (φp.negativeChange φp' : ({i // φp.weight i < 0} → ℝ) →ₗ[ℝ] {i // φp'.weight i < 0} → ℝ) =
      LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp' φq' φr' y).toLinearMap := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext v
  obtain ⟨w, rfl⟩ := (φp.negativeChange φp').surjective v
  simp only [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    morseYComparison_negativeChange hφp hφp' hφq hφq' hφr hφr' hf₀ hy,
    LinearEquiv.map_eq_zero_iff]

/-- **The orientation of the Y-slice does not depend on the Morse charts.** At a point of the
Y-slice, replacing the Morse charts `φp`, `φq` and `φr` by `φp'`, `φq'` and `φr'` and transporting
`o₀`, `o₁` and `o₂` along the changes of negative coordinates transports the orientation of the
Y-slice along the isomorphism of the kernels of the comparison maps induced by the change of
negative coordinates at `p`. -/
theorem morseYSliceOrientation_map_negativeChange (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hy : y ∈ hX₀.morseYSlice hX₁ hX₂ p q r)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      k + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r))
    (hC : Surjective (hX₀.morseYComparison hX₁ hX₂ φp φq φr y))
    (hC' : Surjective (hX₀.morseYComparison hX₁ hX₂ φp' φq' φr' y)) :
    hX₀.morseYSliceOrientation hX₁ hX₂ φp' φq' φr'
        (Orientation.map _ (φp.negativeChange φp') o₀)
        (Orientation.map _ (φq.negativeChange φq') o₁)
        (Orientation.map _ (φr.negativeChange φr') o₂) hk y hC' =
      Orientation.map _ ((φp.negativeChange φp').ofSubmodules _ _
          (map_ker_morseYComparison_negativeChange hφp hφp' hφq hφq' hφr hφr' hf₀ hy))
        (hX₀.morseYSliceOrientation hX₁ hX₂ φp φq φr o₀ o₁ o₂ hk y hC) := by
  have hK := map_ker_morseYComparison_negativeChange hφp hφp' hφq hφq' hφr hφr' hf₀ hy
  set eK := (φp.negativeChange φp').ofSubmodules _ _ hK
  rw [morseYSliceOrientation_eq_iff hC' (finrank_ker_morseYComparison hC' hk)
      (φq'.finrank_negativeWeight_fun_prod φr'),
    ← Orientation.map_prod o₁ o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun,
    ← Orientation.map_shortExact
      (LinearMap.ker (hX₀.morseYComparison hX₁ hX₂ φp φq φr y).toLinearMap).subtype_injective
      (LinearMap.exact_subtype_ker_map _) hC (finrank_ker_morseYComparison hC hk)
      (φq.finrank_negativeWeight_fun_prod φr) _ _ _ eK
      (φp.negativeChange φp') ((φq.negativeChange φq').prodCongr (φr.negativeChange φr'))
      (LinearMap.ext fun v ↦ (LinearEquiv.ofSubmodules_apply _ hK v).symm)
      (LinearMap.ext fun v ↦ morseYComparison_negativeChange hφp hφp' hφq hφq' hφr hφr' hf₀ hy v),
    shortExact_morseYSliceOrientation, Orientation.map_reindex]

end ChartChange

end IsAdaptedPseudoGradient

end TauCeti
