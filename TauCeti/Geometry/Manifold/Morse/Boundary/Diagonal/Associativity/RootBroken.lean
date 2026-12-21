/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Transverse
import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Geometry.Manifold.Morse.Gluing.ParametrizedPair
import TauCeti.Geometry.Manifold.Morse.Prod
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Prod
import TauCeti.Geometry.Manifold.TangentCone.Prod
import TauCeti.Topology.Instances.Real.IcoScale

/-!
# Gluing metric flow trees broken at the root

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold `M`,
with pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them, forming Morse–Smale
trees (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`), and let `X₀` be Morse–Smale. The metric
flow trees from `p` to `q`, `r` and `s` are recorded by their signed internal length `t` and their
root vertex `v`, as the points `(t, v)` of the tree slice
`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`. When `ind p = ind q + ind r + ind s` the tree
slice is one-dimensional, and some of its ends break at the root: they accumulate on a trajectory
of `X₀` from `p` to a critical point `a` with `ind p = ind a + 1`, followed by a rigid tree `x` from
`a` to `q`, `r` and `s`, as in `TauCeti.morseRootBrokenTreeSet`. This file shows that each such
configuration is an endpoint of the compactified tree slice.

Record a tree `(t, v)` from `p` by `(w, (t, v))`, where `w` is the point of the `X₀`-orbit of `v` on
the level of a point `a₁` of the trajectory from `p` to `a`, and the broken configuration by
`(a₁, x)`. Then `(a₁, x)` has a neighbourhood among these records homeomorphic to a half-open
interval `[0, δ)`, with `(a₁, x)` corresponding to `0`
(`IsMorseSmaleTree.exists_homeomorph_Ico_of_root`); in particular `x` is a limit of trees from `p`
(`IsMorseSmaleTree.mem_closure_morseTreeSlice_of_root`).

**Trees as a parametrized intersection.** For a map `G : ℝ × M → M` carrying the root vertex to the
inner vertex, here `(t, v) ↦ Φ_{Y'}^t(v)` for trees of positive length and `(t, v) ↦ Φ_Y^{-t}(v)`
for trees of negative length, the trees of lengths `t = ε s + t₀` near `x.1` are the parametrized
intersection, over `s ∈ [0, 1]`, of `W^u_{X₀}(p)` with the preimages of a product
`W^s_{Z₁}(b) × W^s_{Z₂}(c) × W^s_{Z₃}(d)` of stable manifolds of the leaf fields `Z₁`, `Z₂` and
`Z₃`, the stable manifold of their product field on `M × M × M`, under the family

`s ↦ (v ↦ (v, G (ε s + t₀, v), G (ε s + t₀, v)))`

(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`). For trees of positive length the root
vertex lies in `W^s_{X₁}(q)` and the inner vertex in `W^s_{X₂}(r) ∩ W^s_{X₃}(s)`, so the product is
`W^s_{X₁}(q) × W^s_{X₂}(r) × W^s_{X₃}(s)`; for trees of negative length the root vertex lies in
`W^s_{X₃}(s)` and the inner vertex in `W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, so the product is
`W^s_{X₃}(s) × W^s_{X₁}(q) × W^s_{X₂}(r)`. Transversality of the tree map with a moving length
(`TauCeti.IsTreeTransverseAt`) makes this family Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`): a vector of `E × E × E` is reached
by the derivative of the tree map on `ℝ × T W^u_{X₀}(p)` modulo the tangent spaces of the three
stable manifolds, since the first component of the tree map is the root vertex itself. A rigid tree
from `a` is then a rigid point of the parametrized intersection from `a`, and the half-open gluing
charts at the source of a parametrized intersection
(`IsParametrizedMorseSmalePair.exists_homeomorph_Ico_of_source`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`) give the charts at the broken tree
(`IsMorseSmale.exists_homeomorph_Ico_of_tree`). The rigid trees have nonzero length
(`IsMorseSmaleTree.fst_ne_zero_of_mem_morseTreeSlice`), so near them only one of the two shapes of
trees occurs.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.exists_homeomorph_Ico_of_tree`: half-open gluing charts at a tree broken at the
  root, for any smooth tree map transverse with a moving length near the length of the rigid tree.
* `IsMorseSmaleTree.exists_homeomorph_Ico_of_root`: the trees of the tree slice broken at the root
  are endpoints of the compactified one-dimensional tree slice.
* `IsMorseSmaleTree.mem_closure_morseTreeSlice_of_root`: a tree broken at the root is a limit of
  trees.

In the namespace `TauCeti`, for half-open charts of records of trees:

* `exists_homeomorph_Ico_of_forall_fst_mem`: charts transfer between two sets of trees agreeing
  near the length of the broken tree.
* `exists_homeomorph_Ico_of_homeomorph`: charts transfer along homeomorphisms.
* `mem_closure_of_exists_homeomorph_Ico`: the broken tree at the end of a chart is a limit of
  trees.

## References

* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (flow trees for several Morse
  functions and the boundary of their one-dimensional moduli spaces).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (compactification and gluing of the
  moduli spaces of metric trees with three leaves).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsAdaptedPseudoGradient

/-! ### Trees as a parametrized intersection -/

omit [FiniteDimensional ℝ E] in
/-- **Transversality of a tree map, with the root vertex as the source.** Let `L` send `(μ, w)` to
`(w, D (ε μ, w), D (ε μ, w))` with `ε ≠ 0`. If the image of `D` on `ℝ × E`, read through the tree
map `(τ, w) ↦ (w, w, D (τ, w), D (τ, w))`, spans `E × E × E × E` together with `A × B × C × C'`,
then the image of `ℝ × A` under `L` spans `E × E × E` together with `B × C × C'`. -/
private theorem map_prod_sup_prod_eq_top {D : ℝ × E →ₗ[ℝ] E} {L : ℝ × E →ₗ[ℝ] E × E × E}
    {ε : ℝ} (hε : ε ≠ 0) (hL : ∀ μ w, L (μ, w) = (w, D (ε * μ, w), D (ε * μ, w)))
    {A B C C' : Submodule ℝ E}
    (h : (((⊤ : Submodule ℝ ℝ).prod ⊤).map ((LinearMap.snd ℝ ℝ E).prod
        ((LinearMap.snd ℝ ℝ E).prod (D.prod D))) : Submodule ℝ (E × E × E × E)) ⊔
      A.prod (B.prod (C.prod C')) = ⊤) :
    ((⊤ : Submodule ℝ ℝ).prod A).map L ⊔ B.prod (C.prod C') = ⊤ := by
  refine eq_top_iff.2 fun e _ ↦ ?_
  -- Write `(0, e)` as the image of `(τ, w)` under the tree map plus a vector `k` of the product.
  obtain ⟨u, hu, k, hk, huk⟩ :=
    Submodule.mem_sup.1 (h.symm ▸ Submodule.mem_top : ((0 : E), e) ∈ _)
  obtain ⟨⟨τ, w⟩, -, rfl⟩ := Submodule.mem_map.1 hu
  obtain ⟨k₀, k'⟩ := k
  obtain ⟨hk₀, hk'⟩ := Submodule.mem_prod.1 hk
  simp only [LinearMap.coe_prod, Function.prod, LinearMap.snd_apply, Prod.mk_add_mk,
    Prod.mk.injEq] at huk
  -- The first component gives `w = -k₀ ∈ A`.
  have hw : w ∈ A := by
    rw [eq_neg_of_add_eq_zero_left huk.1]
    exact A.neg_mem hk₀
  refine Submodule.mem_sup.2 ⟨(w, D (τ, w), D (τ, w)),
    Submodule.mem_map.2 ⟨(τ / ε, w), Submodule.mem_prod.2 ⟨Submodule.mem_top, hw⟩, ?_⟩, k',
    hk', ?_⟩
  · rw [hL, mul_div_cancel₀ _ hε]
  · rw [← huk.2]

/-- The family of tree maps of `G` over the lengths `ε s + t₀`: at the parameter `s` it sends a
root vertex `v` to `(v, G (ε s + t₀, v), G (ε s + t₀, v))`. -/
private noncomputable def treeFamily (G : ℝ × M → M) (ε t₀ s : ℝ) (v : M) : M × M × M :=
  (v, G (ε * s + t₀, v), G (ε * s + t₀, v))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The family of tree maps of a smooth map is smooth in the parameter and the root vertex. -/
private theorem contMDiff_treeFamily {G : ℝ × M → M}
    (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G) (ε t₀ : ℝ) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E × E) ∞ (uncurry (treeFamily G ε t₀)) := by
  have hσ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞
      fun y : ℝ × M ↦ (ε * y.1 + t₀, y.2) :=
    (((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
  exact contMDiff_snd.prodMk ((hG.comp hσ).prodMk (hG.comp hσ))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **The derivative of the family of tree maps**: at `z = (s, v)` it sends `(μ, w)` to
`(w, dG (ε μ, w), dG (ε μ, w))`, with `dG` the derivative of `G` at `(ε s + t₀, v)`. -/
private theorem mfderiv_treeFamily_apply {G : ℝ × M → M}
    (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G) (ε t₀ : ℝ) (z : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) z) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E × E) (uncurry (treeFamily G ε t₀)) z v =
      (v.2, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) G (ε * z.1 + t₀, z.2) (ε * v.1, v.2),
        mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) G (ε * z.1 + t₀, z.2) (ε * v.1, v.2)) := by
  -- The lengths `y ↦ ε y.1 + t₀` and the map `σ y = (ε y.1 + t₀, y.2)` on `ℝ × M`.
  have hℓ : HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ((fun t : ℝ ↦ ε * t + t₀) ∘ Prod.fst) z
      ((ε • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ E)) :=
    (hasMFDerivAt_iff_hasFDerivAt.2 (((hasFDerivAt_id z.1).const_mul ε).add_const t₀)).comp z
      (hasMFDerivAt_fst z)
  have hsnd : HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd z
      (ContinuousLinearMap.snd ℝ ℝ E) := hasMFDerivAt_snd z
  have hGσ := (hG.mdifferentiableAt (by simp)).hasMFDerivAt.comp z (hℓ.prodMk hsnd)
  have h := (hsnd.prodMk (hGσ.prodMk hGσ)).mfderiv
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
  -- Both sides evaluate the same continuous linear maps at `v`, with `ε • v.1 = ε * v.1`.
  exact (DFunLike.congr_fun h v).trans rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The tangent space of a product `A × B × C` of sets of `M`, for the product charts of
`M × M × M`, contains the product of their tangent spaces, at a point of the product. -/
private theorem prod_prod_span_mtangentConeAt_le {A B C : Set M} {u : M × M × M}
    (hA : u.1 ∈ A) (hB : u.2.1 ∈ B) (hC : u.2.2 ∈ C) :
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A u.1)).prod
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B u.2.1)).prod
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C u.2.2))) ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E × E × E) (A ×ˢ B ×ˢ C) u) := by
  have hBC : (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B u.2.1)).prod
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C u.2.2)) ≤
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E × E) (B ×ˢ C) u.2) := by
    rw [modelWithCornersSelf_prod]
    exact prod_span_mtangentConeAt_le (subset_closure hB) (subset_closure hC)
  refine (Submodule.prod_mono le_rfl hBC).trans ?_
  conv_rhs => rw [modelWithCornersSelf_prod]
  exact prod_span_mtangentConeAt_le (subset_closure hA) (subset_closure ⟨hB, hC⟩)

variable {φ₀ φ₁ φ₂ φ₃ : M → ℝ} {Z₀ Z₁ Z₂ Z₃ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hZ₀ : IsAdaptedPseudoGradient φ₀ Z₀}

/-- The stable manifolds of the product field of `Z₁`, `Z₂` and `Z₃` on `M × M × M` are the
products of the stable manifolds. This combines `TauCeti.IsAdaptedPseudoGradient.stableSet_prod`
for the two products; `simp` does not apply that lemma here, since the product field on
`M × M × M` is a field on the product charts only up to unfolding. -/
private theorem stableSet_prod_prod (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁)
    (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂) (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃) (u : M × M × M) :
    (hZ₁.prod (hZ₂.prod hZ₃)).flow.stableSet u =
      hZ₁.flow.stableSet u.1 ×ˢ (hZ₂.flow.stableSet u.2.1 ×ˢ hZ₃.flow.stableSet u.2.2) :=
  (hZ₁.stableSet_prod (hZ₂.prod hZ₃) u).trans (congrArg _ (hZ₂.stableSet_prod hZ₃ u.2))

/-- **The parametrized intersection of the family of tree maps** from `p` to `(b, c, d)` consists
of the pairs `(s, v)` with `s ∈ [0, 1]` for which `(ε s + t₀, v)` is a tree from `p` to `b`, `c`
and `d`. -/
private theorem mem_parametrizedPairSlice_treeFamily_iff (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁)
    (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂) (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃) {G : ℝ × M → M}
    {ε t₀ s : ℝ} {p b c d v : M} :
    (s, v) ∈ hZ₀.parametrizedPairSlice (hZ₁.prod (hZ₂.prod hZ₃)) (treeFamily G ε t₀) p
        (b, c, d) ↔
      s ∈ Icc (0 : ℝ) 1 ∧ v ∈ hZ₀.flow.unstableSet p ∧ v ∈ hZ₁.flow.stableSet b ∧
        G (ε * s + t₀, v) ∈ hZ₂.flow.stableSet c ∧ G (ε * s + t₀, v) ∈ hZ₃.flow.stableSet d := by
  refine mem_parametrizedPairSlice.trans ?_
  simp only [treeFamily, stableSet_prod_prod hZ₁ hZ₂ hZ₃, mem_prod]

/-- **The family of tree maps is Morse–Smale.** If the tree map of a smooth `G` is transverse with
a moving length at every tree whose length lies in `S`, and `ε s + t₀ ∈ S` for `s ∈ [0, 1]`, then
the family `s ↦ (v ↦ (v, G (ε s + t₀, v), G (ε s + t₀, v)))` is a Morse–Smale family for `Z₀` and
the product field of `Z₁`, `Z₂` and `Z₃` on `M × M × M`. -/
private theorem isParametrizedMorseSmalePair_treeFamily (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁)
    (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂) (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃) {G : ℝ × M → M}
    (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G) {S : Set ℝ}
    (htr : ∀ ⦃a b c d : M⦄ ⦃y : ℝ × M⦄, y.1 ∈ S → y.2 ∈ hZ₀.flow.unstableSet a →
      y.2 ∈ hZ₁.flow.stableSet b → G y ∈ hZ₂.flow.stableSet c → G y ∈ hZ₃.flow.stableSet d →
      IsTreeTransverseAt E G ⊤ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
        (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) y)
    {ε t₀ : ℝ} (hε : ε ≠ 0) (hS : ∀ s ∈ Icc (0 : ℝ) 1, ε * s + t₀ ∈ S) :
    IsParametrizedMorseSmalePair hZ₀ (hZ₁.prod (hZ₂.prod hZ₃)) (treeFamily G ε t₀) := by
  refine isParametrizedMorseSmalePair_iff.2 fun a b z hz ↦ ?_
  obtain ⟨b, c, d⟩ := b
  obtain ⟨s, v⟩ := z
  obtain ⟨hs, hv, hvb, hvc, hvd⟩ := (mem_parametrizedPairSlice_treeFamily_iff hZ₁ hZ₂ hZ₃).1 hz
  -- The derivative of the family is read through the tree map of `G` at `(ε s + t₀, v)`.
  have hL (μ : ℝ) (w : E) :
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E × E) (uncurry (treeFamily G ε t₀))
          (s, v)).toLinearMap (μ, w) =
        (w, (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) G (ε * s + t₀, v)).toLinearMap (ε * μ, w),
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) G (ε * s + t₀, v)).toLinearMap (ε * μ, w)) :=
    mfderiv_treeFamily_apply hG ε t₀ (s, v) (μ, w)
  have key := map_prod_sup_prod_eq_top hε hL
    (isTreeTransverseAt_iff.1 (htr (y := (ε * s + t₀, v)) (hS s hs) hv hvb hvc hvd))
  have hle : (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ₁.flow.stableSet b) v)).prod
      ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hZ₂.flow.stableSet c)
        (G (ε * s + t₀, v)))).prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          (hZ₃.flow.stableSet d) (G (ε * s + t₀, v))))) ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E × E × E)
        ((hZ₁.prod (hZ₂.prod hZ₃)).flow.stableSet (b, c, d)) (treeFamily G ε t₀ s v)) := by
    rw [stableSet_prod_prod hZ₁ hZ₂ hZ₃]
    exact prod_prod_span_mtangentConeAt_le (u := treeFamily G ε t₀ s v) hvb hvc hvd
  exact eq_top_iff.2 (key.ge.trans (sup_le_sup_left hle _))

/-- The gluing step of `IsMorseSmale.exists_homeomorph_Ico_of_tree`, for the trees of lengths in
`[x.1 - ε / 2, x.1 + ε / 2]`: the records of these trees near the broken configuration form a
half-open arc. -/
private theorem IsMorseSmale.exists_homeomorph_Ico_of_tree_Icc
    (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁) (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂)
    (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃) (h₀ : hZ₀.IsMorseSmale) (hφ₀ : IsMorse 𝓘(ℝ, E) φ₀)
    {G : ℝ × M → M} (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G) {ε : ℝ} (hε : 0 < ε)
    {p a b c d a₁ : M} {x : ℝ × M}
    (htr : ∀ ⦃a b c d : M⦄ ⦃y : ℝ × M⦄, y.1 ∈ Icc (x.1 - ε / 2) (x.1 + ε / 2) →
      y.2 ∈ hZ₀.flow.unstableSet a → y.2 ∈ hZ₁.flow.stableSet b → G y ∈ hZ₂.flow.stableSet c →
      G y ∈ hZ₃.flow.stableSet d →
      IsTreeTransverseAt E G ⊤ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
        (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) y)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) φ₀ p = manifoldMorseIndex 𝓘(ℝ, E) φ₀ a + 1)
    (habcd : manifoldMorseIndex 𝓘(ℝ, E) φ₁ b + manifoldMorseIndex 𝓘(ℝ, E) φ₂ c +
      manifoldMorseIndex 𝓘(ℝ, E) φ₃ d = manifoldMorseIndex 𝓘(ℝ, E) φ₀ a + 1)
    (ha₁ : a₁ ∈ hZ₀.flow.unstableSet p ∩ hZ₀.flow.stableSet a)
    (hx : x.2 ∈ hZ₀.flow.unstableSet a ∧ x.2 ∈ hZ₁.flow.stableSet b ∧
      G x ∈ hZ₂.flow.stableSet c ∧ G x ∈ hZ₃.flow.stableSet d) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) ({w | (w.2.2 ∈ hZ₀.flow.unstableSet p ∧
        w.2.2 ∈ hZ₁.flow.stableSet b ∧ G w.2 ∈ hZ₂.flow.stableSet c ∧
        G w.2 ∈ hZ₃.flow.stableSet d) ∧ φ₀ w.1 = φ₀ a₁ ∧ ∃ t, hZ₀.flow t w.1 = w.2.2} ∩
          {w | w.2.1 ∈ Icc (x.1 - ε / 2) (x.1 + ε / 2)}) ∧
      N ∈ 𝓝[insert (a₁, x) ({w | (w.2.2 ∈ hZ₀.flow.unstableSet p ∧
        w.2.2 ∈ hZ₁.flow.stableSet b ∧ G w.2 ∈ hZ₂.flow.stableSet c ∧
        G w.2 ∈ hZ₃.flow.stableSet d) ∧ φ₀ w.1 = φ₀ a₁ ∧ ∃ t, hZ₀.flow t w.1 = w.2.2} ∩
          {w | w.2.1 ∈ Icc (x.1 - ε / 2) (x.1 + ε / 2)})] (a₁, x) := by
  -- The lengths `ε s + (x.1 - ε / 2)`, `s ∈ [0, 1]`, fill `[x.1 - ε / 2, x.1 + ε / 2]`.
  have hIcc (s : ℝ) : s ∈ Icc (0 : ℝ) 1 ↔
      ε * s + (x.1 - ε / 2) ∈ Icc (x.1 - ε / 2) (x.1 + ε / 2) := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
  -- The index of the product critical point `(b, c, d)` is `ind a + 1`.
  obtain ⟨φb, -⟩ := hZ₁.exists_morseChart b (hZ₁.mfderiv_eq_zero_of_mem_stableSet hx.2.1)
  obtain ⟨φc, -⟩ := hZ₂.exists_morseChart c (hZ₂.mfderiv_eq_zero_of_mem_stableSet hx.2.2.1)
  obtain ⟨φd, -⟩ := hZ₃.exists_morseChart d (hZ₃.mfderiv_eq_zero_of_mem_stableSet hx.2.2.2)
  have hind := φb.manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd (φc.prod φd)
  rw [φc.manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd φd] at hind
  have hab : manifoldMorseIndex 𝓘(ℝ, E × E × E)
      (φ₁ ∘ Prod.fst + (φ₂ ∘ Prod.fst + φ₃ ∘ Prod.snd) ∘ Prod.snd) (b, c, d) =
        manifoldMorseIndex 𝓘(ℝ, E) φ₀ a + 1 := by omega
  -- The rigid tree `x` is the point `(1 / 2, x.2)` of the parametrized intersection from `a`.
  have hx₀ : ε * (1 / 2) + (x.1 - ε / 2) = x.1 := by ring
  have hz : ((1 : ℝ) / 2, x.2) ∈ hZ₀.parametrizedPairSlice (hZ₁.prod (hZ₂.prod hZ₃))
      (treeFamily G ε (x.1 - ε / 2)) a (b, c, d) :=
    (mem_parametrizedPairSlice_treeFamily_iff hZ₁ hZ₂ hZ₃).2
      ⟨⟨by norm_num, by norm_num⟩, by rw [hx₀]; exact hx⟩
  obtain ⟨N₀, δ, hδ, e₀, he₀, hN₀, hN₀w⟩ :=
    (isParametrizedMorseSmalePair_treeFamily hZ₁ hZ₂ hZ₃ hG htr hε.ne'
      fun s hs ↦ (hIcc s).1 hs).exists_homeomorph_Ico_of_source h₀ hφ₀
      (contMDiff_treeFamily hG ε _) hpa hab ha₁ hz ⟨by norm_num, by norm_num⟩
  -- Carry the records of the family to the records of the trees by `s ↦ ε s + (x.1 - ε / 2)`.
  set κ := (Homeomorph.refl M).prodCongr
    ((affineHomeomorph ε (x.1 - ε / 2) hε.ne').prodCongr (Homeomorph.refl M))
  have hκ (u : M × (ℝ × M)) : κ u = (u.1, (ε * u.2.1 + (x.1 - ε / 2), u.2.2)) := by
    simp [κ, Prod.map, affineHomeomorph_apply]
  have hκ₀ : κ (a₁, ((1 : ℝ) / 2, x.2)) = (a₁, x) := by rw [hκ, hx₀]
  have hset : insert (a₁, ((1 : ℝ) / 2, x.2)) {w : M × (ℝ × M) |
      w.2 ∈ hZ₀.parametrizedPairSlice (hZ₁.prod (hZ₂.prod hZ₃)) (treeFamily G ε (x.1 - ε / 2))
        p (b, c, d) ∧ φ₀ w.1 = φ₀ a₁ ∧ ∃ t, hZ₀.flow t w.1 = w.2.2} =
      κ ⁻¹' insert (a₁, x) ({w | (w.2.2 ∈ hZ₀.flow.unstableSet p ∧
        w.2.2 ∈ hZ₁.flow.stableSet b ∧ G w.2 ∈ hZ₂.flow.stableSet c ∧
        G w.2 ∈ hZ₃.flow.stableSet d) ∧ φ₀ w.1 = φ₀ a₁ ∧ ∃ t, hZ₀.flow t w.1 = w.2.2} ∩
          {w | w.2.1 ∈ Icc (x.1 - ε / 2) (x.1 + ε / 2)}) := by
    ext ⟨w₁, s, v⟩
    rw [mem_preimage, mem_insert_iff, mem_insert_iff, ← hκ₀, κ.injective.eq_iff]
    refine or_congr_right ?_
    simp only [mem_ofPred_eq, mem_inter_iff, mem_parametrizedPairSlice_treeFamily_iff hZ₁ hZ₂ hZ₃,
      hκ, ← hIcc]
    tauto
  rw [hset] at hN₀ hN₀w
  have hmap := Filter.image_mem_map (m := κ) hN₀w
  rw [κ.isEmbedding.map_nhdsWithin_eq, κ.image_preimage, hκ₀] at hmap
  exact ⟨κ '' N₀, δ, hδ, e₀.trans (κ.image N₀), by simpa [he₀] using hκ₀,
    (image_mono hN₀).trans (κ.image_preimage _).subset, hmap⟩

/-- **Half-open gluing charts at a tree broken at the root.** Let `Z₀` be a Morse–Smale
pseudo-gradient adapted to a Morse function `φ₀`, `Z₁`, `Z₂` and `Z₃` pseudo-gradients adapted to
`φ₁`, `φ₂` and `φ₃`, and `G : ℝ × M → M` a smooth map whose tree map is transverse with a moving
length at every tree whose length lies in a neighbourhood `S` of `x.1`. Here a tree from `p` to
`b`, `c` and `d` is a point `(t, v)` with `v ∈ W^u_{Z₀}(p) ∩ W^s_{Z₁}(b)` and
`G (t, v) ∈ W^s_{Z₂}(c) ∩ W^s_{Z₃}(d)`. Let `a₁` be a point of a trajectory of `Z₀` from `p` to a
critical point `a` with `ind p = ind a + 1`, and `x` a tree from `a` to `b`, `c` and `d`, where
`ind b + ind c + ind d = ind a + 1`, so that `x` is rigid. Record a tree `y` from `p` by `(w, y)`,
where `w` is the point of the `Z₀`-orbit of `y.2` on the level of `a₁`, and the broken configuration
by `(a₁, x)`. Then `(a₁, x)` has a neighbourhood among these records homeomorphic to a half-open
interval `[0, δ)`, with `(a₁, x)` corresponding to `0`, and the trees of this neighbourhood have
lengths in `S`. -/
theorem IsMorseSmale.exists_homeomorph_Ico_of_tree (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁)
    (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂) (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃)
    (h₀ : hZ₀.IsMorseSmale) (hφ₀ : IsMorse 𝓘(ℝ, E) φ₀) {G : ℝ × M → M}
    (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G) {S : Set ℝ}
    (htr : ∀ ⦃a b c d : M⦄ ⦃y : ℝ × M⦄, y.1 ∈ S → y.2 ∈ hZ₀.flow.unstableSet a →
      y.2 ∈ hZ₁.flow.stableSet b → G y ∈ hZ₂.flow.stableSet c → G y ∈ hZ₃.flow.stableSet d →
      IsTreeTransverseAt E G ⊤ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
        (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) y)
    {p a b c d a₁ : M} {x : ℝ × M} (hS : S ∈ 𝓝 x.1)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) φ₀ p = manifoldMorseIndex 𝓘(ℝ, E) φ₀ a + 1)
    (habcd : manifoldMorseIndex 𝓘(ℝ, E) φ₁ b + manifoldMorseIndex 𝓘(ℝ, E) φ₂ c +
      manifoldMorseIndex 𝓘(ℝ, E) φ₃ d = manifoldMorseIndex 𝓘(ℝ, E) φ₀ a + 1)
    (ha₁ : a₁ ∈ hZ₀.flow.unstableSet p ∩ hZ₀.flow.stableSet a)
    (hx : x.2 ∈ hZ₀.flow.unstableSet a ∧ x.2 ∈ hZ₁.flow.stableSet b ∧
      G x ∈ hZ₂.flow.stableSet c ∧ G x ∈ hZ₃.flow.stableSet d) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2.1 ∈ S ∧ (w.2.2 ∈ hZ₀.flow.unstableSet p ∧
        w.2.2 ∈ hZ₁.flow.stableSet b ∧ G w.2 ∈ hZ₂.flow.stableSet c ∧
        G w.2 ∈ hZ₃.flow.stableSet d) ∧ φ₀ w.1 = φ₀ a₁ ∧ ∃ t, hZ₀.flow t w.1 = w.2.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | (w.2.2 ∈ hZ₀.flow.unstableSet p ∧
        w.2.2 ∈ hZ₁.flow.stableSet b ∧ G w.2 ∈ hZ₂.flow.stableSet c ∧
        G w.2 ∈ hZ₃.flow.stableSet d) ∧ φ₀ w.1 = φ₀ a₁ ∧ ∃ t, hZ₀.flow t w.1 = w.2.2}] (a₁, x) := by
  -- Glue the trees of lengths in an interval `[x.1 - ε / 2, x.1 + ε / 2]` inside `S`.
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
  have hmemS {t : ℝ} (ht : t ∈ Icc (x.1 - ε / 2) (x.1 + ε / 2)) : t ∈ S :=
    hεS (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  obtain ⟨N, δ, hδ, e, he, hN, hNw⟩ := h₀.exists_homeomorph_Ico_of_tree_Icc hZ₁ hZ₂ hZ₃ hφ₀ hG hε
    (fun _ _ _ _ _ hy ↦ htr (hmemS hy)) hpa habcd ha₁ hx
  refine ⟨N, δ, hδ, e, he, hN.trans fun w hw ↦ ?_, ?_⟩
  · rcases hw with rfl | ⟨hw, hwC⟩
    exacts [Or.inl rfl, Or.inr ⟨hmemS hwC, hw⟩]
  · -- Near `(a₁, x)` the lengths lie in `[x.1 - ε / 2, x.1 + ε / 2]`.
    rw [nhdsWithin_restrict' _ ((continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (show x.1 - ε / 2 < x.1 by linarith) (show x.1 < x.1 + ε / 2 by linarith)))]
    refine nhdsWithin_mono _ ?_ hNw
    rintro w ⟨rfl | hw, hwC⟩
    exacts [Or.inl rfl, Or.inr ⟨hw, hwC⟩]

end IsAdaptedPseudoGradient

/-! ### Half-open charts of records of trees -/

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Half-open charts of records transfer between two sets of trees which agree over a
neighbourhood `S` of the length of `x`: the trees `y` of `T` with `y.1 ∈ S` are those satisfying
`P`. -/
theorem exists_homeomorph_Ico_of_forall_fst_mem {S : Set ℝ} {P : ℝ × M → Prop}
    {T : Set (ℝ × M)} {Q : M × (ℝ × M) → Prop} {a₁ : M} {x : ℝ × M} (hS : S ∈ 𝓝 x.1)
    (hT : ∀ y : ℝ × M, y.1 ∈ S → (y ∈ T ↔ P y))
    (h : ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2.1 ∈ S ∧ P w.2 ∧ Q w} ∧
      N ∈ 𝓝[insert (a₁, x) {w | P w.2 ∧ Q w}] (a₁, x)) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2 ∈ T ∧ Q w} ∧
      N ∈ 𝓝[insert (a₁, x) {w | w.2 ∈ T ∧ Q w}] (a₁, x) := by
  obtain ⟨N, δ, hδ, e, he, hN, hNw⟩ := h
  refine ⟨N, δ, hδ, e, he, hN.trans (insert_subset_insert fun w hw ↦
    ⟨(hT w.2 hw.1).2 hw.2.1, hw.2.2⟩), ?_⟩
  -- Near `(a₁, x)` the lengths lie in `S`.
  rw [nhdsWithin_restrict' _
    ((continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds hS)]
  refine nhdsWithin_mono _ ?_ hNw
  rintro w ⟨rfl | ⟨hw, hw'⟩, hwS⟩
  exacts [Or.inl rfl, Or.inr ⟨(hT w.2 hwS).1 hw, hw'⟩]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- A broken configuration `(z, x)` with a neighbourhood among the records of the trees of `T`
homeomorphic to a half-open interval `[0, δ)`, with `(z, x)` corresponding to `0`, is a limit of
records of trees: `x` lies in the closure of `T`. -/
theorem mem_closure_of_exists_homeomorph_Ico {T : Set (ℝ × M)} {Q : M × (ℝ × M) → Prop} {z : M}
    {x : ℝ × M}
    (h : ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (z, x) ∧
      N ⊆ insert (z, x) {w | w.2 ∈ T ∧ Q w} ∧ N ∈ 𝓝[insert (z, x) {w | w.2 ∈ T ∧ Q w}] (z, x)) :
    x ∈ closure T := by
  obtain ⟨N, δ, hδ, e, he, hN, -⟩ := h
  -- Away from `0`, the arc records trees of `T`, and it starts at `(z, x)`.
  exact map_mem_closure continuous_snd (mem_closure_of_injective_of_mem_insert hδ
    (continuous_subtypeVal.comp e.continuous) (Subtype.val_injective.comp e.injective) he
    fun s ↦ hN (e s).property) fun _ hw ↦ hw.1

/-- **Half-open charts transfer along homeomorphisms.** If `z` has a neighbourhood in
`insert z B` contained in `insert z A` and homeomorphic to a half-open interval `[0, δ)`, with `z`
corresponding to `0`, then the same holds for `κ z`, `A'` and `B'`, for a homeomorphism `κ`
carrying `A` and `B` onto `A'` and `B'`. -/
theorem exists_homeomorph_Ico_of_homeomorph {X X' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] (κ : X ≃ₜ X') {z : X} {A B : Set X} {A' B' : Set X'}
    (hA : ∀ w, w ∈ A ↔ κ w ∈ A') (hB : ∀ w, w ∈ B ↔ κ w ∈ B')
    (h : ∃ (N : Set X) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : X) = z ∧ N ⊆ insert z A ∧ N ∈ 𝓝[insert z B] z) :
    ∃ (N : Set X') (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : X') = κ z ∧ N ⊆ insert (κ z) A' ∧
        N ∈ 𝓝[insert (κ z) B'] (κ z) := by
  obtain ⟨N, δ, hδ, e, he, hN, hNw⟩ := h
  have hset {C : Set X} {C' : Set X'} (hC : ∀ w, w ∈ C ↔ κ w ∈ C') :
      insert z C = κ ⁻¹' insert (κ z) C' := by
    ext w
    rw [mem_preimage, mem_insert_iff, mem_insert_iff, κ.injective.eq_iff, hC]
  rw [hset hA] at hN
  rw [hset hB] at hNw
  have hmap := Filter.image_mem_map (m := κ) hNw
  rw [κ.isEmbedding.map_nhdsWithin_eq, κ.image_preimage] at hmap
  exact ⟨κ '' N, δ, hδ, e.trans (κ.image N), by simp [he],
    (image_mono hN).trans (κ.image_preimage _).subset, hmap⟩

/-! ### Trees broken at the root -/

namespace IsAdaptedPseudoGradient.IsMorseSmaleTree

variable {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
  {p a q r s a₁ : M} {x : ℝ × M}

/-- **Trees broken at the root are endpoints.** For Morse–Smale trees, with `X₀` Morse–Smale and
`f₀` Morse, let `a₁` be a point of a trajectory of `X₀` from `p` to a critical point `a` with
`ind p = ind a + 1`, and `x` a tree from `a` to `q`, `r` and `s`, where
`ind a + 1 = ind q + ind r + ind s`. Record a tree `y` from `p` to `q`, `r` and `s` by `(w, y)`,
where `w` is the point of the `X₀`-orbit of its root vertex `y.2` on the level of `a₁`, and the tree
broken at the root by `(a₁, x)`. Then `(a₁, x)` has a neighbourhood among these records
homeomorphic to a half-open interval `[0, δ)`, with `(a₁, x)` corresponding to `0`: the tree
broken at the root is an endpoint of the compactified one-dimensional tree slice. -/
theorem exists_homeomorph_Ico_of_root (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (haqrs : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a q r s) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₀ w.1 = f₀ a₁ ∧ ∃ t, hX₀.flow t w.1 = w.2.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₀ w.1 = f₀ a₁ ∧ ∃ t, hX₀.flow t w.1 = w.2.2}] (a₁, x) := by
  rcases (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ haqrs.le hx).lt_or_gt with hneg | hpos
  · -- A rigid tree of negative length: the leaf to `s` starts at the root vertex, and near `x` the
    -- tree slice consists of trees of the first shape.
    exact exists_homeomorph_Ico_of_forall_fst_mem (Iio_mem_nhds hneg)
      (P := fun y ↦ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₃.flow.stableSet s ∧
        hY.flow (-y.1) y.2 ∈ hX₁.flow.stableSet q ∧ hY.flow (-y.1) y.2 ∈ hX₂.flow.stableSet r)
      (fun y hy ↦ hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (le_of_lt hy))
      (h₀.exists_homeomorph_Ico_of_tree hX₃ hX₁ hX₂ hf₀
        (hY.contMDiff_flow_uncurry.comp ((contMDiff_fst.neg).prodMk contMDiff_snd))
        (fun _ _ _ _ y hy hu hb hc hd ↦ h.isTreeTransverseAt_of_fst_neg
          ((hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (le_of_lt hy)).2
            ⟨hu, hb, hc, hd⟩) hy)
        (Iio_mem_nhds hneg) hpa (by omega) ha₁
        ((hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' hneg.le).1 hx))
  · -- A rigid tree of positive length: the leaf to `q` starts at the root vertex, and near `x` the
    -- tree slice consists of trees of the second shape.
    exact exists_homeomorph_Ico_of_forall_fst_mem (Ioi_mem_nhds hpos)
      (P := fun y ↦ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₁.flow.stableSet q ∧
        hY'.flow y.1 y.2 ∈ hX₂.flow.stableSet r ∧ hY'.flow y.1 y.2 ∈ hX₃.flow.stableSet s)
      (fun y hy ↦ hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (le_of_lt hy))
      (h₀.exists_homeomorph_Ico_of_tree hX₁ hX₂ hX₃ hf₀ hY'.contMDiff_flow_uncurry
        (fun _ _ _ _ y hy hu hb hc hd ↦ h.isTreeTransverseAt_of_fst_pos
          ((hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (le_of_lt hy)).2
            ⟨hu, hb, hc, hd⟩) hy)
        (Ioi_mem_nhds hpos) hpa (by omega) ha₁
        ((hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' hpos.le).1 hx))

/-- **Trees broken at the root are limits of trees.** Under the hypotheses of
`IsMorseSmaleTree.exists_homeomorph_Ico_of_root`, the rigid tree `x` from `a` to `q`, `r` and `s`
lies in the closure of the tree slice from `p` to `q`, `r` and `s`. -/
theorem mem_closure_morseTreeSlice_of_root (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (haqrs : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a q r s) :
    x ∈ closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :=
  mem_closure_of_exists_homeomorph_Ico (h.exists_homeomorph_Ico_of_root h₀ hf₀ hpa haqrs ha₁ hx)

end IsAdaptedPseudoGradient.IsMorseSmaleTree

end TauCeti
