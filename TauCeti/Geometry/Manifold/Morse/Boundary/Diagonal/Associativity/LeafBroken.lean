/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.RootBroken
import TauCeti.Topology.Instances.Real.IcoScale
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Boundary.LocalModels

/-!
# Gluing metric flow trees broken at a leaf

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold `M`,
with pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them, forming Morse–Smale
trees (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`). The metric flow trees from `p` to `q`,
`r` and `s` are the points `(t, v)` of the tree slice
`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`, with signed internal length `t` and root vertex
`v`. When `ind p = ind q + ind r + ind s` the tree
slice is one-dimensional, and some of its ends break at a leaf: at the first leaf they accumulate on
a rigid tree `x` from `p` to a critical point `q'` of `f₁`, `r` and `s`, with `ind q' = ind q + 1`,
followed by a trajectory of `X₁` from `q'` to `q`, as in `TauCeti.morseFirstLeafBrokenTreeSet`; and
likewise at the second and third leaves. This file shows that each such configuration is an
endpoint of the compactified tree slice. Together with the ends broken at the root
(`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.RootBroken`) and along the
internal edge (`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Gluing`), these are
the ends of the one-dimensional tree slices whose count gives the associativity of the Morse cup
product.

Rigid trees have nonzero length (`IsMorseSmaleTree.fst_ne_zero_of_mem_morseTreeSlice`). For a tree
of positive length the leaf to `q` starts at the root vertex `v`, and the leaves to `r` and `s` at
the inner vertex `Φ_{Y'}^t(v)`; for a tree of negative length the leaf to `s` starts at the root
vertex, and the leaves to `q` and `r` at the inner vertex `Φ_Y^{-t}(v)`. A broken configuration is
recorded by `(a₁, x)`, where `a₁` is a point of the broken trajectory, and a tree `y` near it by
`(w, y)`, where `w` is the point of the orbit, under the pseudo-gradient of the broken leaf, of the
vertex at which that leaf starts, on the level of `a₁`. In each case `(a₁, x)` has a neighbourhood
among these records homeomorphic to a half-open interval `[0, δ)`, with `(a₁, x)` corresponding to
`0`; in particular `x` is a limit of trees from `p` to `q`, `r` and `s`.

Both cases come from the half-open charts at the root
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_homeomorph_Ico_of_tree`), stated for a
general map `G : ℝ × M → M` carrying the root vertex of a tree to its inner vertex:

* **A leaf at the root vertex.** Reversing the fields of the root edge and of the broken leaf
  exchanges their unstable and stable manifolds, so a tree from `p` to `b`, `c` and `d`, with root
  vertex `v ∈ W^u_{Z₀}(p) ∩ W^s_{Z₁}(b)`, is a tree from `b` to `p`, `c` and `d` for the fields
  `-Z₁`, `-Z₀`, `Z₂` and `Z₃`, with the same map `G`. A configuration broken at the leaf to `b` is
  then broken at the root (`IsMorseSmale.exists_homeomorph_Ico_of_tree_of_rootLeaf`). Transversality
  passes over since the tree map `(t, v) ↦ (v, v, G (t, v), G (t, v))` is symmetric in its first two
  components (`TauCeti.IsTreeTransverseAt.swap_root`).
* **A leaf at the inner vertex.** When `G` has an inverse `G'` in the sense that
  `G' (t, G (t, v)) = v` and `G (t, G' (t, w)) = w`, as for the flows of `Y` and `Y'`, a tree
  `(t, v)` is read from its inner vertex as `(t, G (t, v))`, a tree for the map `G'` whose first
  vertex is the inner vertex. Transversality passes over by the chain rule
  (`TauCeti.IsTreeTransverseAt.of_leftInverse`), so the leaf of the inner vertex is now a leaf of
  the root vertex, and the shear `(w, (t, v')) ↦ (w, (t, G' (t, v')))` carries the charts back
  (`TauCeti.exists_homeomorph_Ico_of_shear`, in
  `IsMorseSmale.exists_homeomorph_Ico_of_tree_of_innerLeaf`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.exists_homeomorph_Ico_of_tree_of_rootLeaf`: half-open gluing charts at a tree
  broken at a leaf of the root vertex, for any smooth tree map transverse with a moving length near
  the length of the rigid tree.
* `IsMorseSmale.exists_homeomorph_Ico_of_tree_of_innerLeaf`: the same at a leaf of the inner vertex,
  for a tree map with a smooth inverse.
* `IsMorseSmaleTree.exists_homeomorph_Ico_of_firstLeaf_of_pos`,
  `IsMorseSmaleTree.exists_homeomorph_Ico_of_firstLeaf_of_neg`, and their counterparts for the
  second and third leaves: the trees broken at a leaf are endpoints of the compactified
  one-dimensional tree slice.
* `exists_homeomorph_Ico_closure_image_of_lowerLevelPoint`: the half-open charts at a configuration
  broken at a leaf transfer to records which record the leaf by the point of its orbit on a level.
* `IsMorseSmaleTree.mem_closure_morseTreeSlice_of_firstLeaf`,
  `IsMorseSmaleTree.mem_closure_morseTreeSlice_of_secondLeaf` and
  `IsMorseSmaleTree.mem_closure_morseTreeSlice_of_thirdLeaf`: a tree broken at a leaf is a limit
  of trees.

## References

* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (flow trees for several Morse
  functions and the boundary of their one-dimensional moduli spaces).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (compactification and gluing of the
  moduli spaces of metric trees with three leaves).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

namespace IsAdaptedPseudoGradient

variable {φ₀ φ₁ φ₂ φ₃ : M → ℝ} {Z₀ Z₁ Z₂ Z₃ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-! ### Leaves of the root vertex and of the inner vertex -/

/-- **Reversing the index count of a broken leaf.** Let `p` be a critical point of `φ₀` with a
point of its unstable set, and `b'` and `b` critical points of `φ₁` with points of their stable
sets, where `ind b' = ind b + 1` and `ind b' + k = ind p + 1`. Then the Morse indices for `-φ₀` and
`-φ₁` satisfy `ind b = ind b' + 1` and `ind p + k = ind b' + 1`. -/
private theorem manifoldMorseIndex_neg_of_add_eq_add_one (hZ₀ : IsAdaptedPseudoGradient φ₀ Z₀)
    (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁) (hφ₀ : IsMorse 𝓘(ℝ, E) φ₀) (hφ₁ : IsMorse 𝓘(ℝ, E) φ₁)
    {p b b' u v w : M} {k : ℕ} (hu : u ∈ hZ₀.flow.unstableSet p)
    (hv : v ∈ hZ₁.flow.stableSet b') (hw : w ∈ hZ₁.flow.stableSet b)
    (hbb' : manifoldMorseIndex 𝓘(ℝ, E) φ₁ b' = manifoldMorseIndex 𝓘(ℝ, E) φ₁ b + 1)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) φ₁ b' + k = manifoldMorseIndex 𝓘(ℝ, E) φ₀ p + 1) :
    manifoldMorseIndex 𝓘(ℝ, E) (-φ₁) b = manifoldMorseIndex 𝓘(ℝ, E) (-φ₁) b' + 1 ∧
      manifoldMorseIndex 𝓘(ℝ, E) (-φ₀) p + k = manifoldMorseIndex 𝓘(ℝ, E) (-φ₁) b' + 1 := by
  -- The Morse indices for `-φ₀` and `-φ₁` are `n - ind`, at the nondegenerate critical points.
  have hp := hφ₀.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hZ₀.mfderiv_eq_zero_of_mem_unstableSet hu)
  have hb' := hφ₁.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hZ₁.mfderiv_eq_zero_of_mem_stableSet hv)
  have hb := hφ₁.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hZ₁.mfderiv_eq_zero_of_mem_stableSet hw)
  refine ⟨hb'.manifoldMorseIndex_neg_eq_add_one_of_eq_add_one hb hbb', ?_⟩
  have := hp.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  have := hb'.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  omega

/-- A record `(w, v)` lies on the level of `a` and on an orbit of the reversed flow through `w`
exactly when it does so for the flow. -/
private theorem neg_apply_eq_and_exists_neg_flow_eq_iff (hZ : IsAdaptedPseudoGradient φ₁ Z₁)
    (hφ : IsMorse 𝓘(ℝ, E) φ₁) (a w v : M) :
    ((-φ₁) w = (-φ₁) a ∧ ∃ t, (hZ.neg hφ).flow t w = v) ↔ (φ₁ w = φ₁ a ∧ ∃ t, hZ.flow t w = v) := by
  rw [hZ.exists_neg_flow_eq_iff hφ, Pi.neg_apply, Pi.neg_apply, neg_inj]

/-- **Half-open gluing charts at a tree broken at a leaf of the root vertex.** Let `Z₁` be a
Morse–Smale pseudo-gradient adapted to a Morse function `φ₁`, `Z₀` a pseudo-gradient adapted to a
Morse function `φ₀`, `Z₂` and `Z₃` pseudo-gradients adapted to `φ₂` and `φ₃`, and `G : ℝ × M → M`
a smooth map whose tree map is transverse with a moving length at every tree whose length lies in a
neighbourhood `S` of `x.1`. Here a tree from `p` to `b`, `c` and `d` is a point `(t, v)` with
`v ∈ W^u_{Z₀}(p) ∩ W^s_{Z₁}(b)` and `G (t, v) ∈ W^s_{Z₂}(c) ∩ W^s_{Z₃}(d)`, so that the leaf to `b`
starts at the root vertex `v`. Let `x` be a tree from `p` to `b'`, `c` and `d`, where
`ind b' + ind c + ind d = ind p + 1`, so that `x` is rigid, and `a₁` a point of a trajectory of `Z₁`
from `b'` to `b` with `ind b' = ind b + 1`. Record a tree `y` from `p` to `b`, `c` and `d` by
`(w, y)`, where `w` is the point of the `Z₁`-orbit of `y.2` on the level of `a₁`, and the broken
configuration by `(a₁, x)`. Then `(a₁, x)` has a neighbourhood among these records homeomorphic to
a half-open interval `[0, δ)`, with `(a₁, x)` corresponding to `0`, and the trees of this
neighbourhood have lengths in `S`. -/
theorem IsMorseSmale.exists_homeomorph_Ico_of_tree_of_rootLeaf
    (hZ₀ : IsAdaptedPseudoGradient φ₀ Z₀) {hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁}
    (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂) (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃)
    (h₁ : hZ₁.IsMorseSmale) (hφ₀ : IsMorse 𝓘(ℝ, E) φ₀) (hφ₁ : IsMorse 𝓘(ℝ, E) φ₁) {G : ℝ × M → M}
    (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G) {S : Set ℝ}
    (htr : ∀ ⦃a b c d : M⦄ ⦃y : ℝ × M⦄, y.1 ∈ S → y.2 ∈ hZ₀.flow.unstableSet a →
      y.2 ∈ hZ₁.flow.stableSet b → G y ∈ hZ₂.flow.stableSet c → G y ∈ hZ₃.flow.stableSet d →
      IsTreeTransverseAt E G ⊤ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
        (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) y)
    {p b b' c d a₁ : M} {x : ℝ × M} (hS : S ∈ 𝓝 x.1)
    (hbb' : manifoldMorseIndex 𝓘(ℝ, E) φ₁ b' = manifoldMorseIndex 𝓘(ℝ, E) φ₁ b + 1)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) φ₁ b' + manifoldMorseIndex 𝓘(ℝ, E) φ₂ c +
      manifoldMorseIndex 𝓘(ℝ, E) φ₃ d = manifoldMorseIndex 𝓘(ℝ, E) φ₀ p + 1)
    (ha₁ : a₁ ∈ hZ₁.flow.unstableSet b' ∩ hZ₁.flow.stableSet b)
    (hx : x.2 ∈ hZ₀.flow.unstableSet p ∧ x.2 ∈ hZ₁.flow.stableSet b' ∧
      G x ∈ hZ₂.flow.stableSet c ∧ G x ∈ hZ₃.flow.stableSet d) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2.1 ∈ S ∧ (w.2.2 ∈ hZ₀.flow.unstableSet p ∧
        w.2.2 ∈ hZ₁.flow.stableSet b ∧ G w.2 ∈ hZ₂.flow.stableSet c ∧
        G w.2 ∈ hZ₃.flow.stableSet d) ∧ φ₁ w.1 = φ₁ a₁ ∧ ∃ t, hZ₁.flow t w.1 = w.2.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | (w.2.2 ∈ hZ₀.flow.unstableSet p ∧
        w.2.2 ∈ hZ₁.flow.stableSet b ∧ G w.2 ∈ hZ₂.flow.stableSet c ∧
        G w.2 ∈ hZ₃.flow.stableSet d) ∧ φ₁ w.1 = φ₁ a₁ ∧ ∃ t, hZ₁.flow t w.1 = w.2.2}] (a₁, x) := by
  -- Reversing `Z₀` and `Z₁` exchanges their unstable and stable manifolds.
  have hu₁ (a : M) : (hZ₁.neg hφ₁).flow.unstableSet a = hZ₁.flow.stableSet a :=
    (hZ₁.stableSet_eq_unstableSet_neg hφ₁ a).symm
  have hs₁ (a : M) : (hZ₁.neg hφ₁).flow.stableSet a = hZ₁.flow.unstableSet a :=
    (hZ₁.unstableSet_eq_stableSet_neg hφ₁ a).symm
  have hs₀ (a : M) : (hZ₀.neg hφ₀).flow.stableSet a = hZ₀.flow.unstableSet a :=
    (hZ₀.unstableSet_eq_stableSet_neg hφ₀ a).symm
  obtain ⟨hind, hrig'⟩ := manifoldMorseIndex_neg_of_add_eq_add_one hZ₀ hZ₁ hφ₀ hφ₁ hx.1 hx.2.1
    ha₁.2 hbb' ((add_assoc _ _ _).symm.trans hrig)
  -- For the reversed fields the configuration is broken at the root.
  obtain ⟨N, δ, hδ, e, he, hN, hNw⟩ :=
    (h₁.neg hφ₁).exists_homeomorph_Ico_of_tree (hZ₀.neg hφ₀) hZ₂ hZ₃ hφ₁.neg hG
      (p := b) (a := b') (b := p) (c := c) (d := d)
      (fun a b c d y hy hu hb hc hd ↦ by
        rw [hu₁] at hu ⊢
        rw [hs₀] at hb ⊢
        exact (htr hy hb hu hc hd).swap_root)
      hS hind ((add_assoc _ _ _).trans hrig')
      (by rw [hu₁, hs₁]; exact ⟨ha₁.2, ha₁.1⟩) (by rw [hu₁, hs₀]; exact ⟨hx.2.1, hx.1, hx.2.2⟩)
  -- The records of the reversed trees are the records of the trees.
  have hrec (w : M × (ℝ × M)) :
      ((w.2.2 ∈ (hZ₁.neg hφ₁).flow.unstableSet b ∧ w.2.2 ∈ (hZ₀.neg hφ₀).flow.stableSet p ∧
        G w.2 ∈ hZ₂.flow.stableSet c ∧ G w.2 ∈ hZ₃.flow.stableSet d) ∧
        (-φ₁) w.1 = (-φ₁) a₁ ∧ ∃ t, (hZ₁.neg hφ₁).flow t w.1 = w.2.2) ↔
      ((w.2.2 ∈ hZ₀.flow.unstableSet p ∧ w.2.2 ∈ hZ₁.flow.stableSet b ∧
        G w.2 ∈ hZ₂.flow.stableSet c ∧ G w.2 ∈ hZ₃.flow.stableSet d) ∧
        φ₁ w.1 = φ₁ a₁ ∧ ∃ t, hZ₁.flow t w.1 = w.2.2) := by
    rw [hu₁, hs₀, neg_apply_eq_and_exists_neg_flow_eq_iff hZ₁ hφ₁]
    tauto
  exact ⟨N, δ, hδ, e, he, hN.trans (insert_subset_insert fun w hw ↦ ⟨hw.1, (hrec w).1 hw.2⟩),
    nhdsWithin_mono _ (insert_subset_insert fun w hw ↦ (hrec w).2 hw) hNw⟩

/-- The gluing step of `IsMorseSmale.exists_homeomorph_Ico_of_tree_of_innerLeaf`: read from its
inner vertex, as a tree for `G'` and the fields `-Z₂`, `Z₃`, `-Z₀` and `Z₁`, the configuration is
broken at the root, so the records of the trees read from the inner vertex near it form a half-open
arc. -/
private theorem IsMorseSmale.exists_homeomorph_Ico_of_tree_of_innerLeaf_readInner
    (hZ₀ : IsAdaptedPseudoGradient φ₀ Z₀) (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁)
    {hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂} (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃)
    (h₂ : hZ₂.IsMorseSmale) (hφ₀ : IsMorse 𝓘(ℝ, E) φ₀) (hφ₂ : IsMorse 𝓘(ℝ, E) φ₂)
    {G G' : ℝ × M → M} (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G)
    (hG' : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G')
    (hG'G : ∀ y : ℝ × M, G' (y.1, G y) = y.2) (hGG' : ∀ y : ℝ × M, G (y.1, G' y) = y.2)
    {S : Set ℝ}
    (htr : ∀ ⦃a b c d : M⦄ ⦃y : ℝ × M⦄, y.1 ∈ S → y.2 ∈ hZ₀.flow.unstableSet a →
      y.2 ∈ hZ₁.flow.stableSet b → G y ∈ hZ₂.flow.stableSet c → G y ∈ hZ₃.flow.stableSet d →
      IsTreeTransverseAt E G ⊤ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
        (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) y)
    {p b c c' d a₁ : M} {x : ℝ × M} (hS : S ∈ 𝓝 x.1)
    (hcc' : manifoldMorseIndex 𝓘(ℝ, E) φ₂ c' = manifoldMorseIndex 𝓘(ℝ, E) φ₂ c + 1)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) φ₁ b + manifoldMorseIndex 𝓘(ℝ, E) φ₂ c' +
      manifoldMorseIndex 𝓘(ℝ, E) φ₃ d = manifoldMorseIndex 𝓘(ℝ, E) φ₀ p + 1)
    (ha₁ : a₁ ∈ hZ₂.flow.unstableSet c' ∩ hZ₂.flow.stableSet c)
    (hx : x.2 ∈ hZ₀.flow.unstableSet p ∧ x.2 ∈ hZ₁.flow.stableSet b ∧
      G x ∈ hZ₂.flow.stableSet c' ∧ G x ∈ hZ₃.flow.stableSet d) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, (x.1, G x)) ∧
      N ⊆ insert (a₁, (x.1, G x)) {u | u.2.1 ∈ S ∧
        (u.2.2 ∈ (hZ₂.neg hφ₂).flow.unstableSet c ∧ u.2.2 ∈ hZ₃.flow.stableSet d ∧
          G' u.2 ∈ (hZ₀.neg hφ₀).flow.stableSet p ∧ G' u.2 ∈ hZ₁.flow.stableSet b) ∧
        (-φ₂) u.1 = (-φ₂) a₁ ∧ ∃ t, (hZ₂.neg hφ₂).flow t u.1 = u.2.2} ∧
      N ∈ 𝓝[insert (a₁, (x.1, G x)) {u |
        (u.2.2 ∈ (hZ₂.neg hφ₂).flow.unstableSet c ∧ u.2.2 ∈ hZ₃.flow.stableSet d ∧
          G' u.2 ∈ (hZ₀.neg hφ₀).flow.stableSet p ∧ G' u.2 ∈ hZ₁.flow.stableSet b) ∧
        (-φ₂) u.1 = (-φ₂) a₁ ∧ ∃ t, (hZ₂.neg hφ₂).flow t u.1 = u.2.2}] (a₁, (x.1, G x)) := by
  -- Reversing `Z₀` and `Z₂` exchanges their unstable and stable manifolds.
  have hu₂ (a : M) : (hZ₂.neg hφ₂).flow.unstableSet a = hZ₂.flow.stableSet a :=
    (hZ₂.stableSet_eq_unstableSet_neg hφ₂ a).symm
  have hs₂ (a : M) : (hZ₂.neg hφ₂).flow.stableSet a = hZ₂.flow.unstableSet a :=
    (hZ₂.unstableSet_eq_stableSet_neg hφ₂ a).symm
  have hs₀ (a : M) : (hZ₀.neg hφ₀).flow.stableSet a = hZ₀.flow.unstableSet a :=
    (hZ₀.unstableSet_eq_stableSet_neg hφ₀ a).symm
  obtain ⟨hind, hrig'⟩ := manifoldMorseIndex_neg_of_add_eq_add_one hZ₀ hZ₂ hφ₀ hφ₂ hx.1 hx.2.2.1
    ha₁.2 hcc' (k := manifoldMorseIndex 𝓘(ℝ, E) φ₃ d + manifoldMorseIndex 𝓘(ℝ, E) φ₁ b)
    (by omega)
  -- Read from its inner vertex, as a tree for `G'` and the fields `-Z₂`, `Z₃`, `-Z₀` and `Z₁`,
  -- the configuration is broken at the root.
  exact (h₂.neg hφ₂).exists_homeomorph_Ico_of_tree hZ₃ (hZ₀.neg hφ₀) hZ₁ hφ₂.neg hG'
    (p := c) (a := c') (b := d) (c := p) (d := b)
    (fun a b' c'' d' y hy hu hb hc hd ↦ by
      rw [hu₂] at hu ⊢
      rw [hs₀] at hc ⊢
      -- The tree `(y.1, G' y)` read from its root vertex is transverse, and reading it back from
      -- its inner vertex gives `y`.
      have hy' : ((y.1, G' y).1, G (y.1, G' y)) = y := by rw [hGG']
      have htr' := htr (y := (y.1, G' y)) hy hc hd (by rw [hGG']; exact hu)
        (by rw [hGG']; exact hb)
      exact hy' ▸ htr'.of_leftInverse (hG.mdifferentiableAt (by simp))
        (hG'.mdifferentiableAt (by simp)) hG'G)
    (x := (x.1, G x)) hS hind (by omega)
    (by rw [hu₂, hs₂]; exact ⟨ha₁.2, ha₁.1⟩)
    (by rw [hu₂, hs₀, hG'G]; exact ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩)

/-- **Half-open gluing charts at a tree broken at a leaf of the inner vertex.** Let `Z₂` be a
Morse–Smale pseudo-gradient adapted to a Morse function `φ₂`, `Z₀` a pseudo-gradient adapted to a
Morse function `φ₀`, `Z₁` and `Z₃` pseudo-gradients adapted to `φ₁` and `φ₃`, and `G : ℝ × M → M`
a smooth map with a smooth inverse `G'`, in the sense that `G' (t, G (t, v)) = v` and
`G (t, G' (t, w)) = w`, whose tree map is transverse with a moving length at every tree whose length
lies in a neighbourhood `S` of `x.1`. Here a tree from `p` to `b`, `c` and `d` is a point `(t, v)`
with `v ∈ W^u_{Z₀}(p) ∩ W^s_{Z₁}(b)` and `G (t, v) ∈ W^s_{Z₂}(c) ∩ W^s_{Z₃}(d)`, so that the leaf to
`c` starts at the inner vertex `G (t, v)`. Let `x` be a tree from `p` to `b`, `c'` and `d`, where
`ind b + ind c' + ind d = ind p + 1`, so that `x` is rigid, and `a₁` a point of a trajectory of `Z₂`
from `c'` to `c` with `ind c' = ind c + 1`. Record a tree `y` from `p` to `b`, `c` and `d` by
`(w, y)`, where `w` is the point of the `Z₂`-orbit of the inner vertex `G y` on the level of `a₁`,
and the broken configuration by `(a₁, x)`. Then `(a₁, x)` has a neighbourhood among these records
homeomorphic to a half-open interval `[0, δ)`, with `(a₁, x)` corresponding to `0`, and the trees
of this neighbourhood have lengths in `S`. -/
theorem IsMorseSmale.exists_homeomorph_Ico_of_tree_of_innerLeaf
    (hZ₀ : IsAdaptedPseudoGradient φ₀ Z₀) (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁)
    {hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂} (hZ₃ : IsAdaptedPseudoGradient φ₃ Z₃)
    (h₂ : hZ₂.IsMorseSmale) (hφ₀ : IsMorse 𝓘(ℝ, E) φ₀) (hφ₂ : IsMorse 𝓘(ℝ, E) φ₂)
    {G G' : ℝ × M → M} (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G)
    (hG' : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G')
    (hG'G : ∀ y : ℝ × M, G' (y.1, G y) = y.2) (hGG' : ∀ y : ℝ × M, G (y.1, G' y) = y.2)
    {S : Set ℝ}
    (htr : ∀ ⦃a b c d : M⦄ ⦃y : ℝ × M⦄, y.1 ∈ S → y.2 ∈ hZ₀.flow.unstableSet a →
      y.2 ∈ hZ₁.flow.stableSet b → G y ∈ hZ₂.flow.stableSet c → G y ∈ hZ₃.flow.stableSet d →
      IsTreeTransverseAt E G ⊤ (hZ₀.flow.unstableSet a) (hZ₁.flow.stableSet b)
        (hZ₂.flow.stableSet c) (hZ₃.flow.stableSet d) y)
    {p b c c' d a₁ : M} {x : ℝ × M} (hS : S ∈ 𝓝 x.1)
    (hcc' : manifoldMorseIndex 𝓘(ℝ, E) φ₂ c' = manifoldMorseIndex 𝓘(ℝ, E) φ₂ c + 1)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) φ₁ b + manifoldMorseIndex 𝓘(ℝ, E) φ₂ c' +
      manifoldMorseIndex 𝓘(ℝ, E) φ₃ d = manifoldMorseIndex 𝓘(ℝ, E) φ₀ p + 1)
    (ha₁ : a₁ ∈ hZ₂.flow.unstableSet c' ∩ hZ₂.flow.stableSet c)
    (hx : x.2 ∈ hZ₀.flow.unstableSet p ∧ x.2 ∈ hZ₁.flow.stableSet b ∧
      G x ∈ hZ₂.flow.stableSet c' ∧ G x ∈ hZ₃.flow.stableSet d) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2.1 ∈ S ∧ (w.2.2 ∈ hZ₀.flow.unstableSet p ∧
        w.2.2 ∈ hZ₁.flow.stableSet b ∧ G w.2 ∈ hZ₂.flow.stableSet c ∧
        G w.2 ∈ hZ₃.flow.stableSet d) ∧ φ₂ w.1 = φ₂ a₁ ∧ ∃ t, hZ₂.flow t w.1 = G w.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | (w.2.2 ∈ hZ₀.flow.unstableSet p ∧
        w.2.2 ∈ hZ₁.flow.stableSet b ∧ G w.2 ∈ hZ₂.flow.stableSet c ∧
        G w.2 ∈ hZ₃.flow.stableSet d) ∧ φ₂ w.1 = φ₂ a₁ ∧ ∃ t, hZ₂.flow t w.1 = G w.2}] (a₁, x) := by
  -- Reversing `Z₀` and `Z₂` exchanges their unstable and stable manifolds.
  have hu₂ (a : M) : (hZ₂.neg hφ₂).flow.unstableSet a = hZ₂.flow.stableSet a :=
    (hZ₂.stableSet_eq_unstableSet_neg hφ₂ a).symm
  have hs₀ (a : M) : (hZ₀.neg hφ₀).flow.stableSet a = hZ₀.flow.unstableSet a :=
    (hZ₀.unstableSet_eq_stableSet_neg hφ₀ a).symm
  -- The records of the trees read from the inner vertex are carried to the records of the trees
  -- by the shear `(w, (t, v')) ↦ (w, (t, G' (t, v')))`, whose inverse is given by `G`.
  have hrec (u : M × (ℝ × M)) :
      ((u.2.2 ∈ (hZ₂.neg hφ₂).flow.unstableSet c ∧ u.2.2 ∈ hZ₃.flow.stableSet d ∧
        G' u.2 ∈ (hZ₀.neg hφ₀).flow.stableSet p ∧ G' u.2 ∈ hZ₁.flow.stableSet b) ∧
        (-φ₂) u.1 = (-φ₂) a₁ ∧ ∃ t, (hZ₂.neg hφ₂).flow t u.1 = u.2.2) ↔
      (G' u.2 ∈ hZ₀.flow.unstableSet p ∧ G' u.2 ∈ hZ₁.flow.stableSet b ∧
        G (u.2.1, G' u.2) ∈ hZ₂.flow.stableSet c ∧ G (u.2.1, G' u.2) ∈ hZ₃.flow.stableSet d) ∧
        φ₂ u.1 = φ₂ a₁ ∧ ∃ t, hZ₂.flow t u.1 = G (u.2.1, G' u.2) := by
    rw [hGG', hu₂, hs₀, neg_apply_eq_and_exists_neg_flow_eq_iff hZ₂ hφ₂]
    tauto
  refine exists_homeomorph_Ico_of_shear hG'.continuous hG.continuous hGG' hG'G (by rw [hG'G]) ?_
    ?_ (h₂.exists_homeomorph_Ico_of_tree_of_innerLeaf_readInner hZ₀ hZ₁ hZ₃ hφ₀ hφ₂ hG hG' hG'G
      hGG' htr hS hcc' hrig ha₁ hx)
  exacts [fun u hu ↦ ⟨hu.1, (hrec u).1 hu.2⟩, fun u hu ↦ (hrec u).2 hu]

/-- **Half-open charts of configurations broken at a leaf, in records.** Let `Z` be a
pseudo-gradient adapted to a Morse function `φ`, and let `ρ y = ins (Z.lowerLevelPoint c (V y)) y`
record the points `y` of a set `Q ⊆ S`, where `V y`, continuous, lies on `W^s_Z(b)` for `y ∈ S`,
with `φ b < c`, and `ins` inserts a point of `M` into a record, read back by `get` and `proj`,
continuously where the second argument lies in a set `D ⊇ S`. Let `x ∈ D` with `V x` on
`W^s_Z(b')`, `c < φ b'`, and `a₁` on the level `c`, and suppose that the configuration `(a₁, x)`
has a half-open chart among the pairs `(w, y)` with `y ∈ S`, `w` on the level of `a₁` and on the
`Z`-orbit of `V' y`, where `V' = V` near `x`. If the closure of the records adds finitely many
points and the points of `S` near `x` lie in `Q`, then `ins a₁ x` has a half-open chart in the
closure of the records. This transports the half-open gluing charts at a tree broken at a leaf to
a compactification recording the leaf by its point on the level `c`. -/
theorem exists_homeomorph_Ico_closure_image_of_lowerLevelPoint {K : Type*} [TopologicalSpace K]
    [T1Space K] {φ : M → ℝ} {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {hZ : IsAdaptedPseudoGradient φ Z} {S Q D : Set (ℝ × M)} {ρ : ℝ × M → K}
    (hfin : (closure (ρ '' Q) \ ρ '' Q).Finite) (hQS : Q ⊆ S) (hSD : S ⊆ D)
    {V V' : ℝ × M → M} (hV : Continuous V) {b b' : M} {c : ℝ} (hbc : φ b < c)
    (hcb' : c < φ b') (hVS : ∀ y ∈ S, V y ∈ hZ.flow.stableSet b) (ins : M → ℝ × M → K)
    (get : K → M) {proj : K → ℝ × M} (hget : Continuous get) (hproj : Continuous proj)
    (hgetins : ∀ m y, get (ins m y) = m) (hinsy : ∀ m y, proj (ins m y) = y)
    (hρ : ∀ y, ρ y = ins (hZ.lowerLevelPoint c (V y)) y)
    (hins : ContinuousOn (fun w : M × (ℝ × M) ↦ ins w.1 w.2) {w | w.2 ∈ D})
    {a₁ : M} {x : ℝ × M} (hxD : x ∈ D) (hVx : V x ∈ hZ.flow.stableSet b') (ha₁ : φ a₁ = c)
    (hQ : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ Q) (hV' : ∀ᶠ y in 𝓝 x, V' y = V y)
    (hchart : ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2 ∈ S ∧ φ w.1 = φ a₁ ∧ ∃ t, hZ.flow t w.1 = V' w.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | w.2 ∈ S ∧ φ w.1 = φ a₁ ∧ ∃ t, hZ.flow t w.1 = V' w.2}] (a₁, x)) :
    ∃ hb : ins a₁ x ∈ closure (ρ '' Q), ∃ N' ∈ 𝓝 (⟨ins a₁ x, hb⟩ : closure (ρ '' Q)),
      ∃ (δ' : ℝ) (hδ' : 0 < δ') (e' : Ico (0 : ℝ) δ' ≃ₜ N'),
        (e' ⟨0, left_mem_Ico.2 hδ'⟩ : closure (ρ '' Q)) = ⟨ins a₁ x, hb⟩ := by
  have hcont : Continuous φ := hZ.mdifferentiable.continuous
  have hRD : ∀ w ∈ insert (a₁, x)
      {w : M × (ℝ × M) | w.2 ∈ S ∧ φ w.1 = φ a₁ ∧ ∃ t, hZ.flow t w.1 = V' w.2}, w.2 ∈ D :=
    fun w hw ↦ hw.elim (fun h ↦ h ▸ hxD) fun h ↦ hSD h.1
  -- Near `x`, the vertices `V y` lie above the level `c`.
  have hxc : c < φ (V x) := hcb'.trans_le
    (Flow.le_of_mem_stableSet_of_antitone hVx hcont.continuousAt (hZ.antitone_flow _))
  have hev : ∀ᶠ y in 𝓝 x, c < φ (V y) :=
    ((hcont.comp hV).tendsto x).eventually (lt_mem_nhds hxc)
  obtain ⟨N, δ, hδ, e, he, hNR, hN⟩ := hchart
  refine exists_homeomorph_Ico_closure_image_of_homeomorph_Ico_prod hfin (fun w ↦ ins w.1 w.2)
    (fun u ↦ (get u, proj u)) (hget.prodMk hproj) (fun y _ ↦ by dsimp only; rw [hρ, hinsy])
    (hins.mono hRD) (fun w _ ↦ by simp only [hgetins, hinsy]) ?_ ?_ hδ e he hNR hN
  · filter_upwards [(continuous_snd.tendsto (a₁, x)).eventually (hQ.and (hev.and hV'))] with
      v ⟨hvQ, hvc, hvV⟩ hvR hva
    obtain ⟨hvS, hv₁, t, ht⟩ := hvR.resolve_left hva
    refine ⟨hvQ hvS, ?_⟩
    rw [hρ, hZ.lowerLevelPoint_eq_of_flow_eq (hVS _ hvS) hbc hvc (hv₁.trans ha₁) (ht.trans hvV)]
  · filter_upwards [hev, hV'] with y hyc hyV hyQ
    have hyS := hQS hyQ
    simp only [hρ, hgetins, hinsy]
    refine ⟨Or.inr ⟨hyS, ?_, ?_⟩, trivial⟩
    · rw [hZ.apply_lowerLevelPoint_of_mem_stableSet (hVS y hyS) hbc hyc, ha₁]
    · rw [hyV]
      exact hZ.exists_flow_lowerLevelPoint_eq c (V y)

end IsAdaptedPseudoGradient

/-! ### Trees broken at a leaf -/

namespace IsAdaptedPseudoGradient.IsMorseSmaleTree

variable {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
  {p q q' r r' s s' a₁ : M} {x : ℝ × M}

/-! #### The first leaf -/

/-- **Trees of positive length broken at the first leaf are endpoints.** For Morse–Smale trees,
with `X₁` Morse–Smale and `f₀`, `f₁` Morse, let `x` be a tree of positive length from `p` to `q'`,
`r` and `s`, where `ind p + 1 = ind q' + ind r + ind s`, and `a₁` a point of a trajectory of `X₁`
from `q'` to `q` with `ind q' = ind q + 1`. Record a tree `y` from `p` to `q`, `r` and `s` by
`(w, y)`, where `w` is the point of the `X₁`-orbit of its root vertex `y.2` on the level of `a₁`.
Then `(a₁, x)` has a neighbourhood among these records homeomorphic to a half-open interval
`[0, δ)`, with `(a₁, x)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_firstLeaf_of_pos (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q' +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q' = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (ha₁ : a₁ ∈ hX₁.flow.unstableSet q' ∩ hX₁.flow.stableSet q)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q' r s) (hpos : 0 < x.1) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₁ w.1 = f₁ a₁ ∧ ∃ t, hX₁.flow t w.1 = w.2.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₁ w.1 = f₁ a₁ ∧ ∃ t, hX₁.flow t w.1 = w.2.2}] (a₁, x) :=
  -- Near `x` the tree slice consists of trees of the second shape, whose root vertex carries the
  -- leaf to `q`.
  exists_homeomorph_Ico_of_forall_fst_mem (Ioi_mem_nhds hpos)
    (P := fun y ↦ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₁.flow.stableSet q ∧
      hY'.flow y.1 y.2 ∈ hX₂.flow.stableSet r ∧ hY'.flow y.1 y.2 ∈ hX₃.flow.stableSet s)
    (fun y hy ↦ hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (le_of_lt hy))
    (h₁.exists_homeomorph_Ico_of_tree_of_rootLeaf hX₀ hX₂ hX₃ hf₀ hf₁ hY'.contMDiff_flow_uncurry
      (fun _ _ _ _ y hy hu hb hc hd ↦ h.isTreeTransverseAt_of_fst_pos
        ((hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (le_of_lt hy)).2
          ⟨hu, hb, hc, hd⟩) hy)
      (Ioi_mem_nhds hpos) hq (by omega) ha₁
      ((hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' hpos.le).1 hx))

/-- **Trees of negative length broken at the first leaf are endpoints.** For Morse–Smale trees,
with `X₁` Morse–Smale and `f₀`, `f₁` Morse, let `x` be a tree of negative length from `p` to `q'`,
`r` and `s`, where `ind p + 1 = ind q' + ind r + ind s`, and `a₁` a point of a trajectory of `X₁`
from `q'` to `q` with `ind q' = ind q + 1`. Record a tree `y` from `p` to `q`, `r` and `s` by
`(w, y)`, where `w` is the point of the `X₁`-orbit of its inner vertex `Φ_Y^{-y.1}(y.2)` on the
level of `a₁`. Then `(a₁, x)` has a neighbourhood among these records homeomorphic to a half-open
interval `[0, δ)`, with `(a₁, x)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_firstLeaf_of_neg (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q' +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q' = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (ha₁ : a₁ ∈ hX₁.flow.unstableSet q' ∩ hX₁.flow.stableSet q)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q' r s) (hneg : x.1 < 0) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₁ w.1 = f₁ a₁ ∧ ∃ t, hX₁.flow t w.1 = hY.flow (-w.2.1) w.2.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₁ w.1 = f₁ a₁ ∧ ∃ t, hX₁.flow t w.1 = hY.flow (-w.2.1) w.2.2}] (a₁, x) :=
  -- Near `x` the tree slice consists of trees of the first shape, whose inner vertex carries the
  -- leaf to `q`.
  exists_homeomorph_Ico_of_forall_fst_mem (Iio_mem_nhds hneg)
    (P := fun y ↦ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₃.flow.stableSet s ∧
      hY.flow (-y.1) y.2 ∈ hX₁.flow.stableSet q ∧ hY.flow (-y.1) y.2 ∈ hX₂.flow.stableSet r)
    (fun y hy ↦ hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (le_of_lt hy))
    (h₁.exists_homeomorph_Ico_of_tree_of_innerLeaf hX₀ hX₃ hX₂ hf₀ hf₁
      hY.contMDiff_flow_neg_fst
      hY.contMDiff_flow_uncurry (fun y ↦ hY.flow.map_apply_map_neg y.1 y.2)
      (fun y ↦ hY.flow.map_neg_apply_map y.1 y.2)
      (fun _ _ _ _ y hy hu hb hc hd ↦ h.isTreeTransverseAt_of_fst_neg
        ((hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (le_of_lt hy)).2
          ⟨hu, hb, hc, hd⟩) hy)
      (Iio_mem_nhds hneg) hq (by omega) ha₁
      ((hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' hneg.le).1 hx))

/-- **Trees broken at the first leaf are limits of trees.** For Morse–Smale trees, with `X₁`
Morse–Smale and `f₀`, `f₁` Morse, a tree `x` from `p` to `q'`, `r` and `s` with
`ind p + 1 = ind q' + ind r + ind s`, followed by a trajectory of `X₁` from `q'` to `q` with
`ind q' = ind q + 1`, lies in the closure of the tree slice from `p` to `q`, `r` and `s`. -/
theorem mem_closure_morseTreeSlice_of_firstLeaf (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q' +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q' = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (ha₁ : a₁ ∈ hX₁.flow.unstableSet q' ∩ hX₁.flow.stableSet q)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q' r s) :
    x ∈ closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) := by
  rcases (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hrig.le hx).lt_or_gt with hneg | hpos
  · obtain ⟨N, δ, hδ, e, he, hN, -⟩ :=
      h.exists_homeomorph_Ico_of_firstLeaf_of_neg h₁ hf₀ hf₁ hrig hq ha₁ hx hneg
    exact map_mem_closure_of_homeomorph_Ico continuous_snd hδ e he hN fun _ hw ↦ hw.1
  · obtain ⟨N, δ, hδ, e, he, hN, -⟩ :=
      h.exists_homeomorph_Ico_of_firstLeaf_of_pos h₁ hf₀ hf₁ hrig hq ha₁ hx hpos
    exact map_mem_closure_of_homeomorph_Ico continuous_snd hδ e he hN fun _ hw ↦ hw.1

/-! #### The second leaf -/

/-- **Trees of positive length broken at the second leaf are endpoints.** For Morse–Smale trees,
with `X₂` Morse–Smale and `f₀`, `f₂` Morse, let `x` be a tree of positive length from `p` to `q`,
`r'` and `s`, where `ind p + 1 = ind q + ind r' + ind s`, and `a₁` a point of a trajectory of `X₂`
from `r'` to `r` with `ind r' = ind r + 1`. Record a tree `y` from `p` to `q`, `r` and `s` by
`(w, y)`, where `w` is the point of the `X₂`-orbit of its inner vertex `Φ_{Y'}^{y.1}(y.2)` on the
level of `a₁`. Then `(a₁, x)` has a neighbourhood among these records homeomorphic to a half-open
interval `[0, δ)`, with `(a₁, x)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_secondLeaf_of_pos (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₂ : hX₂.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r' + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f₂ r' = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
    (ha₁ : a₁ ∈ hX₂.flow.unstableSet r' ∩ hX₂.flow.stableSet r)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r' s) (hpos : 0 < x.1) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₂ w.1 = f₂ a₁ ∧ ∃ t, hX₂.flow t w.1 = hY'.flow w.2.1 w.2.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₂ w.1 = f₂ a₁ ∧ ∃ t, hX₂.flow t w.1 = hY'.flow w.2.1 w.2.2}] (a₁, x) :=
  -- Near `x` the tree slice consists of trees of the second shape, whose inner vertex carries the
  -- leaf to `r`.
  exists_homeomorph_Ico_of_forall_fst_mem (Ioi_mem_nhds hpos)
    (P := fun y ↦ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₁.flow.stableSet q ∧
      hY'.flow y.1 y.2 ∈ hX₂.flow.stableSet r ∧ hY'.flow y.1 y.2 ∈ hX₃.flow.stableSet s)
    (fun y hy ↦ hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (le_of_lt hy))
    (h₂.exists_homeomorph_Ico_of_tree_of_innerLeaf hX₀ hX₁ hX₃ hf₀ hf₂
      hY'.contMDiff_flow_uncurry
      hY'.contMDiff_flow_neg_fst
      (fun y ↦ hY'.flow.map_neg_apply_map y.1 y.2)
      (fun y ↦ hY'.flow.map_apply_map_neg y.1 y.2)
      (fun _ _ _ _ y hy hu hb hc hd ↦ h.isTreeTransverseAt_of_fst_pos
        ((hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (le_of_lt hy)).2
          ⟨hu, hb, hc, hd⟩) hy)
      (Ioi_mem_nhds hpos) hr (by omega) ha₁
      ((hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' hpos.le).1 hx))

/-- **Trees of negative length broken at the second leaf are endpoints.** For Morse–Smale trees,
with `X₂` Morse–Smale and `f₀`, `f₂` Morse, let `x` be a tree of negative length from `p` to `q`,
`r'` and `s`, where `ind p + 1 = ind q + ind r' + ind s`, and `a₁` a point of a trajectory of `X₂`
from `r'` to `r` with `ind r' = ind r + 1`. Record a tree `y` from `p` to `q`, `r` and `s` by
`(w, y)`, where `w` is the point of the `X₂`-orbit of its inner vertex `Φ_Y^{-y.1}(y.2)` on the
level of `a₁`. Then `(a₁, x)` has a neighbourhood among these records homeomorphic to a half-open
interval `[0, δ)`, with `(a₁, x)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_secondLeaf_of_neg (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₂ : hX₂.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r' + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f₂ r' = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
    (ha₁ : a₁ ∈ hX₂.flow.unstableSet r' ∩ hX₂.flow.stableSet r)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r' s) (hneg : x.1 < 0) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₂ w.1 = f₂ a₁ ∧ ∃ t, hX₂.flow t w.1 = hY.flow (-w.2.1) w.2.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₂ w.1 = f₂ a₁ ∧ ∃ t, hX₂.flow t w.1 = hY.flow (-w.2.1) w.2.2}] (a₁, x) :=
  -- Near `x` the tree slice consists of trees of the first shape, whose inner vertex carries the
  -- leaves to `q` and `r`; the leaf to `r` comes second there.
  exists_homeomorph_Ico_of_forall_fst_mem (Iio_mem_nhds hneg)
    (P := fun y ↦ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₃.flow.stableSet s ∧
      hY.flow (-y.1) y.2 ∈ hX₂.flow.stableSet r ∧ hY.flow (-y.1) y.2 ∈ hX₁.flow.stableSet q)
    (fun y hy ↦ (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (le_of_lt hy)).trans
      (and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_comm))
    (h₂.exists_homeomorph_Ico_of_tree_of_innerLeaf hX₀ hX₃ hX₁ hf₀ hf₂
      hY.contMDiff_flow_neg_fst
      hY.contMDiff_flow_uncurry (fun y ↦ hY.flow.map_apply_map_neg y.1 y.2)
      (fun y ↦ hY.flow.map_neg_apply_map y.1 y.2)
      (fun _ _ _ _ y hy hu hb hc hd ↦ (h.isTreeTransverseAt_of_fst_neg
        ((hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (le_of_lt hy)).2
          ⟨hu, hb, hd, hc⟩) hy).swap_inner)
      (Iio_mem_nhds hneg) hr (by omega) ha₁
      (by
        obtain ⟨h₀, h₃, h₁, h₂⟩ :=
          (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' hneg.le).1 hx
        exact ⟨h₀, h₃, h₂, h₁⟩))

/-- **Trees broken at the second leaf are limits of trees.** For Morse–Smale trees, with `X₂`
Morse–Smale and `f₀`, `f₂` Morse, a tree `x` from `p` to `q`, `r'` and `s` with
`ind p + 1 = ind q + ind r' + ind s`, followed by a trajectory of `X₂` from `r'` to `r` with
`ind r' = ind r + 1`, lies in the closure of the tree slice from `p` to `q`, `r` and `s`. -/
theorem mem_closure_morseTreeSlice_of_secondLeaf (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₂ : hX₂.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r' + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f₂ r' = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
    (ha₁ : a₁ ∈ hX₂.flow.unstableSet r' ∩ hX₂.flow.stableSet r)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r' s) :
    x ∈ closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) := by
  rcases (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hrig.le hx).lt_or_gt with hneg | hpos
  · obtain ⟨N, δ, hδ, e, he, hN, -⟩ :=
      h.exists_homeomorph_Ico_of_secondLeaf_of_neg h₂ hf₀ hf₂ hrig hr ha₁ hx hneg
    exact map_mem_closure_of_homeomorph_Ico continuous_snd hδ e he hN fun _ hw ↦ hw.1
  · obtain ⟨N, δ, hδ, e, he, hN, -⟩ :=
      h.exists_homeomorph_Ico_of_secondLeaf_of_pos h₂ hf₀ hf₂ hrig hr ha₁ hx hpos
    exact map_mem_closure_of_homeomorph_Ico continuous_snd hδ e he hN fun _ hw ↦ hw.1

/-! #### The third leaf -/

/-- **Trees of positive length broken at the third leaf are endpoints.** For Morse–Smale trees,
with `X₃` Morse–Smale and `f₀`, `f₃` Morse, let `x` be a tree of positive length from `p` to `q`,
`r` and `s'`, where `ind p + 1 = ind q + ind r + ind s'`, and `a₁` a point of a trajectory of `X₃`
from `s'` to `s` with `ind s' = ind s + 1`. Record a tree `y` from `p` to `q`, `r` and `s` by
`(w, y)`, where `w` is the point of the `X₃`-orbit of its inner vertex `Φ_{Y'}^{y.1}(y.2)` on the
level of `a₁`. Then `(a₁, x)` has a neighbourhood among these records homeomorphic to a half-open
interval `[0, δ)`, with `(a₁, x)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_thirdLeaf_of_pos (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s')
    (hs : manifoldMorseIndex 𝓘(ℝ, E) f₃ s' = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1)
    (ha₁ : a₁ ∈ hX₃.flow.unstableSet s' ∩ hX₃.flow.stableSet s)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s') (hpos : 0 < x.1) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₃ w.1 = f₃ a₁ ∧ ∃ t, hX₃.flow t w.1 = hY'.flow w.2.1 w.2.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₃ w.1 = f₃ a₁ ∧ ∃ t, hX₃.flow t w.1 = hY'.flow w.2.1 w.2.2}] (a₁, x) :=
  -- Near `x` the tree slice consists of trees of the second shape, whose inner vertex carries the
  -- leaves to `r` and `s`; the leaf to `s` comes second there.
  exists_homeomorph_Ico_of_forall_fst_mem (Ioi_mem_nhds hpos)
    (P := fun y ↦ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₁.flow.stableSet q ∧
      hY'.flow y.1 y.2 ∈ hX₃.flow.stableSet s ∧ hY'.flow y.1 y.2 ∈ hX₂.flow.stableSet r)
    (fun y hy ↦ (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (le_of_lt hy)).trans
      (and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_comm))
    (h₃.exists_homeomorph_Ico_of_tree_of_innerLeaf hX₀ hX₁ hX₂ hf₀ hf₃
      hY'.contMDiff_flow_uncurry
      hY'.contMDiff_flow_neg_fst
      (fun y ↦ hY'.flow.map_neg_apply_map y.1 y.2)
      (fun y ↦ hY'.flow.map_apply_map_neg y.1 y.2)
      (fun _ _ _ _ y hy hu hb hc hd ↦ (h.isTreeTransverseAt_of_fst_pos
        ((hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' (le_of_lt hy)).2
          ⟨hu, hb, hd, hc⟩) hy).swap_inner)
      (Ioi_mem_nhds hpos) hs (by omega) ha₁
      (by
        obtain ⟨h₀, h₁, h₂, h₃⟩ :=
          (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' hpos.le).1 hx
        exact ⟨h₀, h₁, h₃, h₂⟩))

/-- **Trees of negative length broken at the third leaf are endpoints.** For Morse–Smale trees,
with `X₃` Morse–Smale and `f₀`, `f₃` Morse, let `x` be a tree of negative length from `p` to `q`,
`r` and `s'`, where `ind p + 1 = ind q + ind r + ind s'`, and `a₁` a point of a trajectory of `X₃`
from `s'` to `s` with `ind s' = ind s + 1`. Record a tree `y` from `p` to `q`, `r` and `s` by
`(w, y)`, where `w` is the point of the `X₃`-orbit of its root vertex `y.2` on the level of `a₁`.
Then `(a₁, x)` has a neighbourhood among these records homeomorphic to a half-open interval
`[0, δ)`, with `(a₁, x)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_thirdLeaf_of_neg (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s')
    (hs : manifoldMorseIndex 𝓘(ℝ, E) f₃ s' = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1)
    (ha₁ : a₁ ∈ hX₃.flow.unstableSet s' ∩ hX₃.flow.stableSet s)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s') (hneg : x.1 < 0) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₃ w.1 = f₃ a₁ ∧ ∃ t, hX₃.flow t w.1 = w.2.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₃ w.1 = f₃ a₁ ∧ ∃ t, hX₃.flow t w.1 = w.2.2}] (a₁, x) :=
  -- Near `x` the tree slice consists of trees of the first shape, whose root vertex carries the
  -- leaf to `s`.
  exists_homeomorph_Ico_of_forall_fst_mem (Iio_mem_nhds hneg)
    (P := fun y ↦ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₃.flow.stableSet s ∧
      hY.flow (-y.1) y.2 ∈ hX₁.flow.stableSet q ∧ hY.flow (-y.1) y.2 ∈ hX₂.flow.stableSet r)
    (fun y hy ↦ hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (le_of_lt hy))
    (h₃.exists_homeomorph_Ico_of_tree_of_rootLeaf hX₀ hX₁ hX₂ hf₀ hf₃
      hY.contMDiff_flow_neg_fst
      (fun _ _ _ _ y hy hu hb hc hd ↦ h.isTreeTransverseAt_of_fst_neg
        ((hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' (le_of_lt hy)).2
          ⟨hu, hb, hc, hd⟩) hy)
      (Iio_mem_nhds hneg) hs (by omega) ha₁
      ((hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' hneg.le).1 hx))

/-- **Trees broken at the third leaf are limits of trees.** For Morse–Smale trees, with `X₃`
Morse–Smale and `f₀`, `f₃` Morse, a tree `x` from `p` to `q`, `r` and `s'` with
`ind p + 1 = ind q + ind r + ind s'`, followed by a trajectory of `X₃` from `s'` to `s` with
`ind s' = ind s + 1`, lies in the closure of the tree slice from `p` to `q`, `r` and `s`. -/
theorem mem_closure_morseTreeSlice_of_thirdLeaf (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hrig : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s')
    (hs : manifoldMorseIndex 𝓘(ℝ, E) f₃ s' = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1)
    (ha₁ : a₁ ∈ hX₃.flow.unstableSet s' ∩ hX₃.flow.stableSet s)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s') :
    x ∈ closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) := by
  rcases (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hrig.le hx).lt_or_gt with hneg | hpos
  · obtain ⟨N, δ, hδ, e, he, hN, -⟩ :=
      h.exists_homeomorph_Ico_of_thirdLeaf_of_neg h₃ hf₀ hf₃ hrig hs ha₁ hx hneg
    exact map_mem_closure_of_homeomorph_Ico continuous_snd hδ e he hN fun _ hw ↦ hw.1
  · obtain ⟨N, δ, hδ, e, he, hN, -⟩ :=
      h.exists_homeomorph_Ico_of_thirdLeaf_of_pos h₃ hf₀ hf₃ hrig hs ha₁ hx hpos
    exact map_mem_closure_of_homeomorph_Ico continuous_snd hδ e he hN fun _ hw ↦ hw.1

end IsAdaptedPseudoGradient.IsMorseSmaleTree

end TauCeti
