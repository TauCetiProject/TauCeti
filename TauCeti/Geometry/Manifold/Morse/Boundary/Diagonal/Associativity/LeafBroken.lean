/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.RootBroken

/-!
# Gluing metric flow trees broken at a leaf

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold `M`,
with pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them, forming Morse–Smale
trees (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`). The metric flow trees from `p` to `q`,
`r` and `s` are recorded by their signed internal length `t` and their root vertex `v`, as the
points `(t, v)` of the tree slice `TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`. When
`ind p = ind q + ind r + ind s` the tree slice is one-dimensional, and besides the ends broken at
the root (`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.RootBroken`) some of
its ends break at a leaf: a rigid tree `x` from `p` to `b`, `r` and `s`, where
`ind p + 1 = ind b + ind r + ind s`, followed by a trajectory of `X₁` from `b` to `q`, with
`ind b = ind q + 1`, and similarly at the second and third leaves. This file shows that each such
configuration is an endpoint of the compactified tree slice.

The leaf of `X₁` starts at the root vertex `v` for trees of positive length and at the inner vertex
`Φ_Y^{-t}(v)` for trees of negative length; the leaf of `X₃` starts at the inner vertex
`Φ_{Y'}^t(v)` for positive length and at `v` for negative length; the leaf of `X₂` always starts at
the inner vertex. Record a tree `y` from `p` to `q`, `r` and `s` by `(w, y)`, where `w` is the point
of the `Xᵢ`-orbit of the vertex at which the broken leaf starts on the level of a point `b₁` of the
trajectory from `b` to `q`, and the broken configuration by `(b₁, x)`. Then `(b₁, x)` has a
neighbourhood among these records homeomorphic to a half-open interval `[0, δ)`, with `(b₁, x)`
corresponding to `0` (`IsMorseSmaleTree.exists_homeomorph_Ico_of_firstLeaf_of_pos` and its five
companions); in particular `x` is a limit of trees from `p` to `q`, `r` and `s`
(`IsMorseSmaleTree.mem_closure_morseTreeSlice_of_firstLeaf` and its two companions).

**Reversing the leaf.** Run backwards, the leaf of `Xᵢ` becomes a root: the stable manifold
`W^s_{Xᵢ}(q)` is the unstable manifold of `q` for `-Xᵢ`, which is a Morse–Smale pseudo-gradient
adapted to `-fᵢ` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.neg`), and the trajectory from `b`
to `q` is a trajectory of `-Xᵢ` from `q` to `b`, with `ind_{-fᵢ} q = ind_{-fᵢ} b + 1`. The root
half-trajectory of `X₀` becomes a leaf, since `W^u_{X₀}(p)` is the stable manifold of `p` for
`-X₀`. Read in this way a tree broken at a leaf is a tree broken at the root, and the half-open
charts at the root (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_homeomorph_Ico_of_tree`)
apply.

* A leaf starting at the root vertex is read with the same tree map, the roles of the two sets at
  the root vertex exchanged (`TauCeti.IsTreeTransverseAt.swap_root`).
* A leaf starting at the inner vertex is read from the inner vertex: with `G` the map carrying the
  root vertex to the inner vertex and `G'` its inverse at each length, the tree `(t, v)` is the
  tree `(t, G (t, v))` of `G'`, and transversality carries over
  (`TauCeti.IsTreeTransverseAt.reverse`). The records are carried back by the homeomorphism
  `(w, (t, u)) ↦ (w, (t, G' (t, u)))`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`:

* `exists_homeomorph_Ico_of_firstLeaf_of_pos`, `exists_homeomorph_Ico_of_firstLeaf_of_neg`,
  `exists_homeomorph_Ico_of_secondLeaf_of_pos`, `exists_homeomorph_Ico_of_secondLeaf_of_neg`,
  `exists_homeomorph_Ico_of_thirdLeaf_of_pos`, `exists_homeomorph_Ico_of_thirdLeaf_of_neg`: the
  trees broken at a leaf are endpoints of the compactified one-dimensional tree slice, for rigid
  trees of positive and of negative length.
* `mem_closure_morseTreeSlice_of_firstLeaf`, `mem_closure_morseTreeSlice_of_secondLeaf`,
  `mem_closure_morseTreeSlice_of_thirdLeaf`: a tree broken at a leaf is a limit of trees.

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

namespace IsAdaptedPseudoGradient

/-! ### Reversing a leaf -/

variable {ψ φ φ₁ φ₂ : M → ℝ} {W Z Z₁ Z₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- The orbits of `-Z` are those of `Z`. -/
private theorem exists_neg_flow_eq_iff (hZ : IsAdaptedPseudoGradient φ Z) (hφ : IsMorse 𝓘(ℝ, E) φ)
    (w v : M) : (∃ t, (hZ.neg hφ).flow t w = v) ↔ ∃ t, hZ.flow t w = v := by
  rw [hZ.neg_flow hφ]
  exact ⟨fun ⟨t, h⟩ ↦ ⟨-t, h⟩, fun ⟨t, h⟩ ↦ ⟨-t, by rwa [Flow.reverse_apply, neg_neg]⟩⟩

/-- **Half-open gluing charts at a tree broken at a leaf starting at the root vertex.** Let `W` be
a pseudo-gradient adapted to a Morse function `ψ`, `Z` a Morse–Smale pseudo-gradient adapted to a
Morse function `φ`, `Z₁` and `Z₂` pseudo-gradients adapted to `φ₁` and `φ₂`, and `G : ℝ × M → M` a
smooth map whose tree map is transverse with a moving length at every tree whose length lies in a
neighbourhood `S` of `x.1`. Here a tree from `p` to `b`, `c` and `d` is a point `(t, v)` with
`v ∈ W^u_W(p) ∩ W^s_Z(b)` and `G (t, v) ∈ W^s_{Z₁}(c) ∩ W^s_{Z₂}(d)`. Let `b₁` be a point of a
trajectory of `Z` from `b` to `q` with `ind b = ind q + 1`, and `x` a tree from `p` to `b`, `c` and
`d`, where `ind p + 1 = ind b + ind c + ind d`. Then the configuration `(b₁, x)` has a neighbourhood
among the records `(w, y)` of the trees `y` from `p` to `q`, `c` and `d`, with `w` the point of the
`Z`-orbit of `y.2` on the level of `b₁`, homeomorphic to `[0, δ)`. -/
private theorem IsMorseSmale.exists_homeomorph_Ico_of_tree_rootLeaf
    (hW : IsAdaptedPseudoGradient ψ W) (hψ : IsMorse 𝓘(ℝ, E) ψ) {hZ : IsAdaptedPseudoGradient φ Z}
    (h : hZ.IsMorseSmale) (hφ : IsMorse 𝓘(ℝ, E) φ) (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁)
    (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂) {G : ℝ × M → M}
    (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G) {S : Set ℝ}
    (htr : ∀ ⦃a b c d : M⦄ ⦃y : ℝ × M⦄, y.1 ∈ S → y.2 ∈ hW.flow.unstableSet a →
      y.2 ∈ hZ.flow.stableSet b → G y ∈ hZ₁.flow.stableSet c → G y ∈ hZ₂.flow.stableSet d →
      IsTreeTransverseAt E G ⊤ (hW.flow.unstableSet a) (hZ.flow.stableSet b)
        (hZ₁.flow.stableSet c) (hZ₂.flow.stableSet d) y)
    {p q b c d b₁ : M} {x : ℝ × M} (hS : S ∈ 𝓝 x.1)
    (hbq : manifoldMorseIndex 𝓘(ℝ, E) φ b = manifoldMorseIndex 𝓘(ℝ, E) φ q + 1)
    (hpbcd : manifoldMorseIndex 𝓘(ℝ, E) ψ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) φ b +
      manifoldMorseIndex 𝓘(ℝ, E) φ₁ c + manifoldMorseIndex 𝓘(ℝ, E) φ₂ d)
    (hb₁ : b₁ ∈ hZ.flow.unstableSet b ∩ hZ.flow.stableSet q)
    (hx : x.2 ∈ hW.flow.unstableSet p ∧ x.2 ∈ hZ.flow.stableSet b ∧
      G x ∈ hZ₁.flow.stableSet c ∧ G x ∈ hZ₂.flow.stableSet d) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (b₁, x) ∧
      N ⊆ insert (b₁, x) {w | w.2.1 ∈ S ∧ (w.2.2 ∈ hZ.flow.stableSet q ∧
        w.2.2 ∈ hW.flow.unstableSet p ∧ G w.2 ∈ hZ₁.flow.stableSet c ∧
        G w.2 ∈ hZ₂.flow.stableSet d) ∧ φ w.1 = φ b₁ ∧ ∃ t, hZ.flow t w.1 = w.2.2} ∧
      N ∈ 𝓝[insert (b₁, x) {w | (w.2.2 ∈ hZ.flow.stableSet q ∧
        w.2.2 ∈ hW.flow.unstableSet p ∧ G w.2 ∈ hZ₁.flow.stableSet c ∧
        G w.2 ∈ hZ₂.flow.stableSet d) ∧ φ w.1 = φ b₁ ∧ ∃ t, hZ.flow t w.1 = w.2.2}] (b₁, x) := by
  -- The indices of the critical points `p` of `-ψ` and `q`, `b` of `-φ`.
  have hp := hψ.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hW.mfderiv_eq_zero_of_mem_unstableSet hx.1)
  replace hp := hp.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  have hq := hφ.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hZ.mfderiv_eq_zero_of_mem_stableSet hb₁.2)
  replace hq := hq.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  have hb := hφ.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hZ.mfderiv_eq_zero_of_mem_unstableSet hb₁.1)
  replace hb := hb.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  -- Read the trees with the root field `-Z` and the first leaf field `-W`.
  have hu (a : M) : (hZ.neg hφ).flow.unstableSet a = hZ.flow.stableSet a :=
    (hZ.stableSet_eq_unstableSet_neg hφ a).symm
  have hs (a : M) : (hW.neg hψ).flow.stableSet a = hW.flow.unstableSet a :=
    (hW.unstableSet_eq_stableSet_neg hψ a).symm
  obtain ⟨N, δ, hδ, e, he, hN, hNw⟩ := (h.neg hφ).exists_homeomorph_Ico_of_tree (hW.neg hψ) hZ₁ hZ₂
    hφ.neg hG (S := S) (fun a b c d y hy hua hsb hc hd ↦ by
      rw [hu] at hua ⊢
      rw [hs] at hsb ⊢
      exact (htr hy hsb hua hc hd).swap_root) hS (p := q) (a := b) (b := p) (c := c) (d := d)
    (a₁ := b₁) (x := x) (by omega) (by omega)
    (by rw [hu, ← hZ.unstableSet_eq_stableSet_neg hφ]; exact ⟨hb₁.2, hb₁.1⟩)
    (by rw [hu, hs]; exact ⟨hx.2.1, hx.1, hx.2.2⟩)
  -- Translate the records of the reversed trees back.
  have hiff (w : M × (ℝ × M)) :
      ((w.2.2 ∈ (hZ.neg hφ).flow.unstableSet q ∧ w.2.2 ∈ (hW.neg hψ).flow.stableSet p ∧
        G w.2 ∈ hZ₁.flow.stableSet c ∧ G w.2 ∈ hZ₂.flow.stableSet d) ∧
        (-φ) w.1 = (-φ) b₁ ∧ ∃ t, (hZ.neg hφ).flow t w.1 = w.2.2) ↔
      ((w.2.2 ∈ hZ.flow.stableSet q ∧ w.2.2 ∈ hW.flow.unstableSet p ∧
        G w.2 ∈ hZ₁.flow.stableSet c ∧ G w.2 ∈ hZ₂.flow.stableSet d) ∧
        φ w.1 = φ b₁ ∧ ∃ t, hZ.flow t w.1 = w.2.2) := by
    rw [hu, hs, Pi.neg_apply, Pi.neg_apply, neg_inj, exists_neg_flow_eq_iff hZ hφ]
  simp only [hiff] at hN hNw
  exact ⟨N, δ, hδ, e, he, hN, hNw⟩

/-- **Transversality of a tree read from its inner vertex.** In the setting of
`IsMorseSmale.exists_homeomorph_Ico_of_tree_innerLeaf`, the tree `(t, v)` of `G`, from `p` to `b`,
`c` and `d`, is the tree `(t, G (t, v))` of `G'` whose root field is `-Z`, with the leaf `Z₂` at
the root vertex and the leaves `-W` and `Z₁` at the inner vertex, from `c` to `d`, `p` and `b`; its
tree map is transverse with a moving length. -/
private theorem isTreeTransverseAt_of_inverse (hW : IsAdaptedPseudoGradient ψ W)
    (hψ : IsMorse 𝓘(ℝ, E) ψ) (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁)
    {hZ : IsAdaptedPseudoGradient φ Z} (hφ : IsMorse 𝓘(ℝ, E) φ)
    (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂) {G G' : ℝ × M → M}
    (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G)
    (hG' : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G')
    (hG'G : ∀ y : ℝ × M, G' (y.1, G y) = y.2) (hGG' : ∀ y : ℝ × M, G (y.1, G' y) = y.2)
    {S : Set ℝ}
    (htr : ∀ ⦃a b c d : M⦄ ⦃y : ℝ × M⦄, y.1 ∈ S → y.2 ∈ hW.flow.unstableSet a →
      y.2 ∈ hZ₁.flow.stableSet b → G y ∈ hZ.flow.stableSet c → G y ∈ hZ₂.flow.stableSet d →
      IsTreeTransverseAt E G ⊤ (hW.flow.unstableSet a) (hZ₁.flow.stableSet b)
        (hZ.flow.stableSet c) (hZ₂.flow.stableSet d) y)
    ⦃a b c d : M⦄ ⦃y : ℝ × M⦄ (hy : y.1 ∈ S) (hua : y.2 ∈ (hZ.neg hφ).flow.unstableSet a)
    (hb : y.2 ∈ hZ₂.flow.stableSet b) (hsc : G' y ∈ (hW.neg hψ).flow.stableSet c)
    (hd : G' y ∈ hZ₁.flow.stableSet d) :
    IsTreeTransverseAt E G' ⊤ ((hZ.neg hφ).flow.unstableSet a) (hZ₂.flow.stableSet b)
      ((hW.neg hψ).flow.stableSet c) (hZ₁.flow.stableSet d) y := by
  rw [← hZ.stableSet_eq_unstableSet_neg hφ] at hua ⊢
  rw [← hW.unstableSet_eq_stableSet_neg hψ] at hsc ⊢
  -- The point `(y.1, G' y)` is a tree of `G`, whose inner vertex is `y.2`.
  have hy₀ : G (y.1, G' y) = y.2 := hGG' y
  have htr₀ := (htr (y := (y.1, G' y)) hy hsc hd (hy₀ ▸ hua) (hy₀ ▸ hb)).reverse
    (hG.mdifferentiableAt (by simp)) (hG'.mdifferentiableAt (by simp)) hG'G
  rwa [hy₀] at htr₀

/-- **Half-open gluing charts at a tree broken at a leaf starting at the inner vertex.** Let `W` be
a pseudo-gradient adapted to a Morse function `ψ`, `Z` a Morse–Smale pseudo-gradient adapted to a
Morse function `φ`, `Z₁` and `Z₂` pseudo-gradients adapted to `φ₁` and `φ₂`, and `G`, `G'` smooth
maps `ℝ × M → M` inverse to each other at each length, the tree map of `G` being transverse with a
moving length at every tree whose length lies in a neighbourhood `S` of `x.1`. Here a tree from `p`
to `b`, `c` and `d` is a point `(t, v)` with `v ∈ W^u_W(p) ∩ W^s_{Z₁}(b)` and
`G (t, v) ∈ W^s_Z(c) ∩ W^s_{Z₂}(d)`. Let `c₁` be a point of a trajectory of `Z` from `c` to `r` with
`ind c = ind r + 1`, and `x` a tree from `p` to `q`, `c` and `d`, where
`ind p + 1 = ind q + ind c + ind d`. Then the configuration `(c₁, x)` has a neighbourhood among the
records `(w, y)` of the trees `y` from `p` to `q`, `r` and `d`, with `w` the point of the `Z`-orbit
of the inner vertex `G y` on the level of `c₁`, homeomorphic to `[0, δ)`. -/
private theorem IsMorseSmale.exists_homeomorph_Ico_of_tree_innerLeaf
    (hW : IsAdaptedPseudoGradient ψ W) (hψ : IsMorse 𝓘(ℝ, E) ψ)
    (hZ₁ : IsAdaptedPseudoGradient φ₁ Z₁) {hZ : IsAdaptedPseudoGradient φ Z}
    (h : hZ.IsMorseSmale) (hφ : IsMorse 𝓘(ℝ, E) φ) (hZ₂ : IsAdaptedPseudoGradient φ₂ Z₂)
    {G G' : ℝ × M → M} (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G)
    (hG' : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G')
    (hG'G : ∀ y : ℝ × M, G' (y.1, G y) = y.2) (hGG' : ∀ y : ℝ × M, G (y.1, G' y) = y.2)
    {S : Set ℝ}
    (htr : ∀ ⦃a b c d : M⦄ ⦃y : ℝ × M⦄, y.1 ∈ S → y.2 ∈ hW.flow.unstableSet a →
      y.2 ∈ hZ₁.flow.stableSet b → G y ∈ hZ.flow.stableSet c → G y ∈ hZ₂.flow.stableSet d →
      IsTreeTransverseAt E G ⊤ (hW.flow.unstableSet a) (hZ₁.flow.stableSet b)
        (hZ.flow.stableSet c) (hZ₂.flow.stableSet d) y)
    {p q r c d c₁ : M} {x : ℝ × M} (hS : S ∈ 𝓝 x.1)
    (hcr : manifoldMorseIndex 𝓘(ℝ, E) φ c = manifoldMorseIndex 𝓘(ℝ, E) φ r + 1)
    (hpqcd : manifoldMorseIndex 𝓘(ℝ, E) ψ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) φ₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) φ c + manifoldMorseIndex 𝓘(ℝ, E) φ₂ d)
    (hc₁ : c₁ ∈ hZ.flow.unstableSet c ∩ hZ.flow.stableSet r)
    (hx : x.2 ∈ hW.flow.unstableSet p ∧ x.2 ∈ hZ₁.flow.stableSet q ∧
      G x ∈ hZ.flow.stableSet c ∧ G x ∈ hZ₂.flow.stableSet d) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (c₁, x) ∧
      N ⊆ insert (c₁, x) {w | w.2.1 ∈ S ∧ (w.2.2 ∈ hW.flow.unstableSet p ∧
        w.2.2 ∈ hZ₁.flow.stableSet q ∧ G w.2 ∈ hZ.flow.stableSet r ∧
        G w.2 ∈ hZ₂.flow.stableSet d) ∧ φ w.1 = φ c₁ ∧ ∃ t, hZ.flow t w.1 = G w.2} ∧
      N ∈ 𝓝[insert (c₁, x) {w | (w.2.2 ∈ hW.flow.unstableSet p ∧
        w.2.2 ∈ hZ₁.flow.stableSet q ∧ G w.2 ∈ hZ.flow.stableSet r ∧
        G w.2 ∈ hZ₂.flow.stableSet d) ∧ φ w.1 = φ c₁ ∧ ∃ t, hZ.flow t w.1 = G w.2}] (c₁, x) := by
  -- The indices of the critical points `p` of `-ψ` and `r`, `c` of `-φ`.
  have hp := hψ.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hW.mfderiv_eq_zero_of_mem_unstableSet hx.1)
  replace hp := hp.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  have hr := hφ.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hZ.mfderiv_eq_zero_of_mem_stableSet hc₁.2)
  replace hr := hr.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  have hc := hφ.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hZ.mfderiv_eq_zero_of_mem_unstableSet hc₁.1)
  replace hc := hc.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  have hu (a : M) : (hZ.neg hφ).flow.unstableSet a = hZ.flow.stableSet a :=
    (hZ.stableSet_eq_unstableSet_neg hφ a).symm
  have hs (a : M) : (hW.neg hψ).flow.stableSet a = hW.flow.unstableSet a :=
    (hW.unstableSet_eq_stableSet_neg hψ a).symm
  -- Read the trees from the inner vertex, with the root field `-Z`, the leaf `Z₂` at the root
  -- vertex and the leaves `-W` and `Z₁` at the inner vertex.
  have htr' := isTreeTransverseAt_of_inverse hW hψ hZ₁ hφ hZ₂ hG hG' hG'G hGG' htr
  have hglue := (h.neg hφ).exists_homeomorph_Ico_of_tree hZ₂ (hW.neg hψ) hZ₁ hφ.neg hG' htr'
    (x := (x.1, G x)) hS (p := r) (a := c) (b := d) (c := p) (d := q) (a₁ := c₁) (by omega)
    (by omega) (by rw [hu, ← hZ.unstableSet_eq_stableSet_neg hφ]; exact ⟨hc₁.2, hc₁.1⟩)
    (by rw [hu, hs, hG'G x]; exact ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩)
  -- Carry the records of the trees read from the inner vertex back by `(t, u) ↦ (t, G' (t, u))`.
  let κ₀ : ℝ × M ≃ₜ ℝ × M :=
    { toFun := fun y ↦ (y.1, G' y)
      invFun := fun y ↦ (y.1, G y)
      left_inv := fun y ↦ Prod.ext rfl (hGG' y)
      right_inv := fun y ↦ Prod.ext rfl (hG'G y)
      continuous_toFun := continuous_fst.prodMk hG'.continuous
      continuous_invFun := continuous_fst.prodMk hG.continuous }
  let κ := (Homeomorph.refl M).prodCongr κ₀
  have hκ (w : M × (ℝ × M)) : κ w = (w.1, (w.2.1, G' w.2)) := rfl
  have hiff (w : M × (ℝ × M)) :
      ((w.2.2 ∈ (hZ.neg hφ).flow.unstableSet r ∧ w.2.2 ∈ hZ₂.flow.stableSet d ∧
        G' w.2 ∈ (hW.neg hψ).flow.stableSet p ∧ G' w.2 ∈ hZ₁.flow.stableSet q) ∧
        (-φ) w.1 = (-φ) c₁ ∧ ∃ t, (hZ.neg hφ).flow t w.1 = w.2.2) ↔
      ((G' w.2 ∈ hW.flow.unstableSet p ∧ G' w.2 ∈ hZ₁.flow.stableSet q ∧
        G (w.2.1, G' w.2) ∈ hZ.flow.stableSet r ∧ G (w.2.1, G' w.2) ∈ hZ₂.flow.stableSet d) ∧
        φ w.1 = φ c₁ ∧ ∃ t, hZ.flow t w.1 = G (w.2.1, G' w.2)) := by
    rw [hu, hs, Pi.neg_apply, Pi.neg_apply, neg_inj, exists_neg_flow_eq_iff hZ hφ, hGG' w.2]
    tauto
  -- The records of the trees from `p` to `q`, `r` and `d`.
  let P : M × (ℝ × M) → Prop := fun w ↦ (w.2.2 ∈ hW.flow.unstableSet p ∧
    w.2.2 ∈ hZ₁.flow.stableSet q ∧ G w.2 ∈ hZ.flow.stableSet r ∧
    G w.2 ∈ hZ₂.flow.stableSet d) ∧ φ w.1 = φ c₁ ∧ ∃ t, hZ.flow t w.1 = G w.2
  have hκ₀ : κ (c₁, (x.1, G x)) = (c₁, x) := by rw [hκ, hG'G x]
  rw [← hκ₀]
  exact exists_homeomorph_Ico_of_homeomorph κ (A' := {w | w.2.1 ∈ S ∧ P w}) (B' := {w | P w})
    (fun w ↦ and_congr_right fun _ ↦ hiff w) hiff hglue

end IsAdaptedPseudoGradient

/-! ### Trees broken at a leaf -/

namespace IsAdaptedPseudoGradient.IsMorseSmaleTree

variable {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
  {p q r s b b₁ : M} {x : ℝ × M}

/-- The flow of `Y` for the time `t` undoes its flow for the time `-t`. -/
private theorem flow_fst_flow_neg_fst (y : ℝ × M) : hY.flow y.1 (hY.flow (-y.1) y.2) = y.2 := by
  rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]

/-- The flow of `Y` for the time `-t` undoes its flow for the time `t`. -/
private theorem flow_neg_fst_flow_fst (y : ℝ × M) : hY.flow (-y.1) (hY.flow y.1 y.2) = y.2 := by
  rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

/-- The map `(t, v) ↦ Φ_Y^{-t}(v)` is smooth. -/
private theorem contMDiff_flow_neg_fst :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun y : ℝ × M ↦ hY.flow (-y.1) y.2 :=
  hY.contMDiff_flow_uncurry.comp (contMDiff_fst.neg.prodMk contMDiff_snd)

/-- **Trees broken at the first leaf, at positive length, are endpoints.** For Morse–Smale trees,
with `X₁` Morse–Smale and `f₀`, `f₁` Morse, let `b₁` be a point of a trajectory of `X₁` from a
critical point `b` to `q` with `ind b = ind q + 1`, and `x` a tree from `p` to `b`, `r` and `s` of
positive length, where `ind p + 1 = ind b + ind r + ind s`. Its leaf to `b` starts at the root
vertex `x.2`. Record a tree `y` from `p` to `q`, `r` and `s` by `(w, y)`, where `w` is the point of
the `X₁`-orbit of its root vertex `y.2` on the level of `b₁`. Then `(b₁, x)` has a neighbourhood
among these records homeomorphic to a half-open interval `[0, δ)`, with `(b₁, x)` corresponding to
`0`. -/
theorem exists_homeomorph_Ico_of_firstLeaf_of_pos (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hbq : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hb₁ : b₁ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s) (hpos : 0 < x.1) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (b₁, x) ∧
      N ⊆ insert (b₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₁ w.1 = f₁ b₁ ∧ ∃ t, hX₁.flow t w.1 = w.2.2} ∧
      N ∈ 𝓝[insert (b₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₁ w.1 = f₁ b₁ ∧ ∃ t, hX₁.flow t w.1 = w.2.2}] (b₁, x) := by
  have hmem {a b c d : M} {y : ℝ × M} (hy : 0 ≤ y.1) := hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁
    hX₂ hX₃ hY hY' (p := a) (q := b) (r := c) (s := d) (v := y.2) hy
  -- The leaf to `b` starts at the root vertex: reverse it with the same tree map.
  exact exists_homeomorph_Ico_of_forall_fst_mem (Ioi_mem_nhds hpos)
    (P := fun y ↦ y.2 ∈ hX₁.flow.stableSet q ∧ y.2 ∈ hX₀.flow.unstableSet p ∧
      hY'.flow y.1 y.2 ∈ hX₂.flow.stableSet r ∧ hY'.flow y.1 y.2 ∈ hX₃.flow.stableSet s)
    (fun _ hy ↦ (hmem (le_of_lt hy)).trans and_left_comm)
    (h₁.exists_homeomorph_Ico_of_tree_rootLeaf hX₀ hf₀ hf₁ hX₂ hX₃ hY'.contMDiff_flow_uncurry
      (fun _ _ _ _ _ hy hu hb hc hd ↦
        h.isTreeTransverseAt_of_fst_pos ((hmem (le_of_lt hy)).2 ⟨hu, hb, hc, hd⟩) hy)
      (Ioi_mem_nhds hpos) hbq hp hb₁ ((hmem hpos.le).1 hx))

/-- **Trees broken at the first leaf, at negative length, are endpoints.** For Morse–Smale trees,
with `X₁` Morse–Smale and `f₀`, `f₁` Morse, let `b₁` be a point of a trajectory of `X₁` from a
critical point `b` to `q` with `ind b = ind q + 1`, and `x` a tree from `p` to `b`, `r` and `s` of
negative length, where `ind p + 1 = ind b + ind r + ind s`. Its leaf to `b` starts at the inner
vertex `Φ_Y^{-x.1}(x.2)`. Record a tree `y` from `p` to `q`, `r` and `s` by `(w, y)`, where `w` is
the point of the `X₁`-orbit of its inner vertex `Φ_Y^{-y.1}(y.2)` on the level of `b₁`. Then
`(b₁, x)` has a neighbourhood among these records homeomorphic to a half-open interval `[0, δ)`,
with `(b₁, x)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_firstLeaf_of_neg (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hbq : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hb₁ : b₁ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s) (hneg : x.1 < 0) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (b₁, x) ∧
      N ⊆ insert (b₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₁ w.1 = f₁ b₁ ∧ ∃ t, hX₁.flow t w.1 = hY.flow (-w.2.1) w.2.2} ∧
      N ∈ 𝓝[insert (b₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₁ w.1 = f₁ b₁ ∧ ∃ t, hX₁.flow t w.1 = hY.flow (-w.2.1) w.2.2}] (b₁, x) := by
  have hmem {a b c d : M} {y : ℝ × M} (hy : y.1 ≤ 0) := hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁
    hX₂ hX₃ hY hY' (p := a) (q := b) (r := c) (s := d) (v := y.2) hy
  -- The leaf to `b` starts at the inner vertex: read the trees from it, with `(t, u) ↦ Φ_Y^t(u)`.
  exact exists_homeomorph_Ico_of_forall_fst_mem (Iio_mem_nhds hneg)
    (P := fun y ↦ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₃.flow.stableSet s ∧
      hY.flow (-y.1) y.2 ∈ hX₁.flow.stableSet q ∧ hY.flow (-y.1) y.2 ∈ hX₂.flow.stableSet r)
    (fun _ hy ↦ hmem (le_of_lt hy))
    (h₁.exists_homeomorph_Ico_of_tree_innerLeaf hX₀ hf₀ hX₃ hf₁ hX₂ contMDiff_flow_neg_fst
      hY.contMDiff_flow_uncurry flow_fst_flow_neg_fst flow_neg_fst_flow_fst
      (fun _ _ _ _ _ hy hu hb hc hd ↦
        h.isTreeTransverseAt_of_fst_neg ((hmem (le_of_lt hy)).2 ⟨hu, hb, hc, hd⟩) hy)
      (Iio_mem_nhds hneg) hbq (by omega) hb₁ ((hmem hneg.le).1 hx))

/-- **Trees broken at the second leaf, at positive length, are endpoints.** For Morse–Smale
trees, with `X₂` Morse–Smale and `f₀`, `f₂` Morse, let `b₁` be a point of a trajectory of `X₂`
from a critical point `b` to `r` with `ind b = ind r + 1`, and `x` a tree from `p` to `q`, `b` and
`s` of positive length, where `ind p + 1 = ind q + ind b + ind s`. Its leaf to `b` starts at the
inner vertex `Φ_{Y'}^{x.1}(x.2)`. Record a tree `y` from `p` to `q`, `r` and `s` by `(w, y)`,
where `w` is the point of the `X₂`-orbit of its inner vertex `Φ_{Y'}^{y.1}(y.2)` on the level of
`b₁`. Then `(b₁, x)` has a neighbourhood among these records homeomorphic to a half-open interval
`[0, δ)`, with `(b₁, x)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_secondLeaf_of_pos (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₂ : hX₂.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₂ b = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ b + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hb₁ : b₁ ∈ hX₂.flow.unstableSet b ∩ hX₂.flow.stableSet r)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q b s) (hpos : 0 < x.1) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (b₁, x) ∧
      N ⊆ insert (b₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₂ w.1 = f₂ b₁ ∧ ∃ t, hX₂.flow t w.1 = hY'.flow w.2.1 w.2.2} ∧
      N ∈ 𝓝[insert (b₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₂ w.1 = f₂ b₁ ∧ ∃ t, hX₂.flow t w.1 = hY'.flow w.2.1 w.2.2}] (b₁, x) := by
  have hmem {a b c d : M} {y : ℝ × M} (hy : 0 ≤ y.1) := hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁
    hX₂ hX₃ hY hY' (p := a) (q := b) (r := c) (s := d) (v := y.2) hy
  -- The leaf to `b` starts at the inner vertex: read the trees from it, with
  -- `(t, u) ↦ Φ_{Y'}^{-t}(u)`.
  exact exists_homeomorph_Ico_of_forall_fst_mem (Ioi_mem_nhds hpos)
    (P := fun y ↦ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₁.flow.stableSet q ∧
      hY'.flow y.1 y.2 ∈ hX₂.flow.stableSet r ∧ hY'.flow y.1 y.2 ∈ hX₃.flow.stableSet s)
    (fun _ hy ↦ hmem (le_of_lt hy))
    (h₂.exists_homeomorph_Ico_of_tree_innerLeaf hX₀ hf₀ hX₁ hf₂ hX₃ hY'.contMDiff_flow_uncurry
      contMDiff_flow_neg_fst flow_neg_fst_flow_fst flow_fst_flow_neg_fst
      (fun _ _ _ _ _ hy hu hb hc hd ↦
        h.isTreeTransverseAt_of_fst_pos ((hmem (le_of_lt hy)).2 ⟨hu, hb, hc, hd⟩) hy)
      (Ioi_mem_nhds hpos) hbr hp hb₁ ((hmem hpos.le).1 hx))

/-- **Trees broken at the second leaf, at negative length, are endpoints.** For Morse–Smale
trees, with `X₂` Morse–Smale and `f₀`, `f₂` Morse, let `b₁` be a point of a trajectory of `X₂`
from a critical point `b` to `r` with `ind b = ind r + 1`, and `x` a tree from `p` to `q`, `b` and
`s` of negative length, where `ind p + 1 = ind q + ind b + ind s`. Its leaf to `b` starts at the
inner vertex `Φ_Y^{-x.1}(x.2)`. Record a tree `y` from `p` to `q`, `r` and `s` by `(w, y)`, where
`w` is the point of the `X₂`-orbit of its inner vertex `Φ_Y^{-y.1}(y.2)` on the level of `b₁`.
Then `(b₁, x)` has a neighbourhood among these records homeomorphic to a half-open interval
`[0, δ)`, with `(b₁, x)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_secondLeaf_of_neg (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₂ : hX₂.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₂ b = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ b + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hb₁ : b₁ ∈ hX₂.flow.unstableSet b ∩ hX₂.flow.stableSet r)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q b s) (hneg : x.1 < 0) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (b₁, x) ∧
      N ⊆ insert (b₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₂ w.1 = f₂ b₁ ∧ ∃ t, hX₂.flow t w.1 = hY.flow (-w.2.1) w.2.2} ∧
      N ∈ 𝓝[insert (b₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₂ w.1 = f₂ b₁ ∧ ∃ t, hX₂.flow t w.1 = hY.flow (-w.2.1) w.2.2}] (b₁, x) := by
  have hmem {a b c d : M} {y : ℝ × M} (hy : y.1 ≤ 0) := hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁
    hX₂ hX₃ hY hY' (p := a) (q := b) (r := c) (s := d) (v := y.2) hy
  have hx' := (hmem hneg.le).1 hx
  -- The leaf to `b` starts at the inner vertex: read the trees from it, with `(t, u) ↦ Φ_Y^t(u)`,
  -- after exchanging the two leaves at the inner vertex.
  exact exists_homeomorph_Ico_of_forall_fst_mem (Iio_mem_nhds hneg)
    (P := fun y ↦ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₃.flow.stableSet s ∧
      hY.flow (-y.1) y.2 ∈ hX₂.flow.stableSet r ∧ hY.flow (-y.1) y.2 ∈ hX₁.flow.stableSet q)
    (fun _ hy ↦ (hmem (le_of_lt hy)).trans
      (and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_comm))
    (h₂.exists_homeomorph_Ico_of_tree_innerLeaf hX₀ hf₀ hX₃ hf₂ hX₁ contMDiff_flow_neg_fst
      hY.contMDiff_flow_uncurry flow_fst_flow_neg_fst flow_neg_fst_flow_fst
      (fun _ _ _ _ _ hy hu hb hc hd ↦
        (h.isTreeTransverseAt_of_fst_neg ((hmem (le_of_lt hy)).2 ⟨hu, hb, hd, hc⟩) hy).swap_inner)
      (Iio_mem_nhds hneg) hbr (by omega) hb₁ ⟨hx'.1, hx'.2.1, hx'.2.2.2, hx'.2.2.1⟩)

/-- **Trees broken at the third leaf, at positive length, are endpoints.** For Morse–Smale trees,
with `X₃` Morse–Smale and `f₀`, `f₃` Morse, let `b₁` be a point of a trajectory of `X₃` from a
critical point `b` to `s` with `ind b = ind s + 1`, and `x` a tree from `p` to `q`, `r` and `b` of
positive length, where `ind p + 1 = ind q + ind r + ind b`. Its leaf to `b` starts at the inner
vertex `Φ_{Y'}^{x.1}(x.2)`. Record a tree `y` from `p` to `q`, `r` and `s` by `(w, y)`, where `w`
is the point of the `X₃`-orbit of its inner vertex `Φ_{Y'}^{y.1}(y.2)` on the level of `b₁`. Then
`(b₁, x)` has a neighbourhood among these records homeomorphic to a half-open interval `[0, δ)`,
with `(b₁, x)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_thirdLeaf_of_pos (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hbs : manifoldMorseIndex 𝓘(ℝ, E) f₃ b = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1)
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ b)
    (hb₁ : b₁ ∈ hX₃.flow.unstableSet b ∩ hX₃.flow.stableSet s)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r b) (hpos : 0 < x.1) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (b₁, x) ∧
      N ⊆ insert (b₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₃ w.1 = f₃ b₁ ∧ ∃ t, hX₃.flow t w.1 = hY'.flow w.2.1 w.2.2} ∧
      N ∈ 𝓝[insert (b₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₃ w.1 = f₃ b₁ ∧ ∃ t, hX₃.flow t w.1 = hY'.flow w.2.1 w.2.2}] (b₁, x) := by
  have hmem {a b c d : M} {y : ℝ × M} (hy : 0 ≤ y.1) := hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁
    hX₂ hX₃ hY hY' (p := a) (q := b) (r := c) (s := d) (v := y.2) hy
  have hx' := (hmem hpos.le).1 hx
  -- The leaf to `b` starts at the inner vertex: read the trees from it, with
  -- `(t, u) ↦ Φ_{Y'}^{-t}(u)`, after exchanging the two leaves at the inner vertex.
  exact exists_homeomorph_Ico_of_forall_fst_mem (Ioi_mem_nhds hpos)
    (P := fun y ↦ y.2 ∈ hX₀.flow.unstableSet p ∧ y.2 ∈ hX₁.flow.stableSet q ∧
      hY'.flow y.1 y.2 ∈ hX₃.flow.stableSet s ∧ hY'.flow y.1 y.2 ∈ hX₂.flow.stableSet r)
    (fun _ hy ↦ (hmem (le_of_lt hy)).trans
      (and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_comm))
    (h₃.exists_homeomorph_Ico_of_tree_innerLeaf hX₀ hf₀ hX₁ hf₃ hX₂ hY'.contMDiff_flow_uncurry
      contMDiff_flow_neg_fst flow_neg_fst_flow_fst flow_fst_flow_neg_fst
      (fun _ _ _ _ _ hy hu hb hc hd ↦
        (h.isTreeTransverseAt_of_fst_pos ((hmem (le_of_lt hy)).2 ⟨hu, hb, hd, hc⟩) hy).swap_inner)
      (Ioi_mem_nhds hpos) hbs (by omega) hb₁ ⟨hx'.1, hx'.2.1, hx'.2.2.2, hx'.2.2.1⟩)

/-- **Trees broken at the third leaf, at negative length, are endpoints.** For Morse–Smale trees,
with `X₃` Morse–Smale and `f₀`, `f₃` Morse, let `b₁` be a point of a trajectory of `X₃` from a
critical point `b` to `s` with `ind b = ind s + 1`, and `x` a tree from `p` to `q`, `r` and `b` of
negative length, where `ind p + 1 = ind q + ind r + ind b`. Its leaf to `b` starts at the root
vertex `x.2`. Record a tree `y` from `p` to `q`, `r` and `s` by `(w, y)`, where `w` is the point of
the `X₃`-orbit of its root vertex `y.2` on the level of `b₁`. Then `(b₁, x)` has a neighbourhood
among these records homeomorphic to a half-open interval `[0, δ)`, with `(b₁, x)` corresponding to
`0`. -/
theorem exists_homeomorph_Ico_of_thirdLeaf_of_neg (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hbs : manifoldMorseIndex 𝓘(ℝ, E) f₃ b = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1)
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ b)
    (hb₁ : b₁ ∈ hX₃.flow.unstableSet b ∩ hX₃.flow.stableSet s)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r b) (hneg : x.1 < 0) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (b₁, x) ∧
      N ⊆ insert (b₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₃ w.1 = f₃ b₁ ∧ ∃ t, hX₃.flow t w.1 = w.2.2} ∧
      N ∈ 𝓝[insert (b₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧
        f₃ w.1 = f₃ b₁ ∧ ∃ t, hX₃.flow t w.1 = w.2.2}] (b₁, x) := by
  have hmem {a b c d : M} {y : ℝ × M} (hy : y.1 ≤ 0) := hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁
    hX₂ hX₃ hY hY' (p := a) (q := b) (r := c) (s := d) (v := y.2) hy
  -- The leaf to `b` starts at the root vertex: reverse it with the same tree map.
  exact exists_homeomorph_Ico_of_forall_fst_mem (Iio_mem_nhds hneg)
    (P := fun y ↦ y.2 ∈ hX₃.flow.stableSet s ∧ y.2 ∈ hX₀.flow.unstableSet p ∧
      hY.flow (-y.1) y.2 ∈ hX₁.flow.stableSet q ∧ hY.flow (-y.1) y.2 ∈ hX₂.flow.stableSet r)
    (fun _ hy ↦ (hmem (le_of_lt hy)).trans and_left_comm)
    (h₃.exists_homeomorph_Ico_of_tree_rootLeaf hX₀ hf₀ hf₃ hX₁ hX₂ contMDiff_flow_neg_fst
      (fun _ _ _ _ _ hy hu hb hc hd ↦
        h.isTreeTransverseAt_of_fst_neg ((hmem (le_of_lt hy)).2 ⟨hu, hb, hc, hd⟩) hy)
      (Iio_mem_nhds hneg) hbs (by omega) hb₁ ((hmem hneg.le).1 hx))

/-- **Trees broken at the first leaf are limits of trees.** Under the hypotheses of
`IsMorseSmaleTree.exists_homeomorph_Ico_of_firstLeaf_of_pos`, without a sign condition on the
length, the rigid tree `x` from `p` to `b`, `r` and `s` lies in the closure of the tree slice from
`p` to `q`, `r` and `s`. -/
theorem mem_closure_morseTreeSlice_of_firstLeaf (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hbq : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hb₁ : b₁ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s) :
    x ∈ closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) := by
  rcases (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hp.le hx).lt_or_gt with hneg | hpos
  exacts [mem_closure_of_exists_homeomorph_Ico
      (h.exists_homeomorph_Ico_of_firstLeaf_of_neg h₁ hf₀ hf₁ hbq hp hb₁ hx hneg),
    mem_closure_of_exists_homeomorph_Ico
      (h.exists_homeomorph_Ico_of_firstLeaf_of_pos h₁ hf₀ hf₁ hbq hp hb₁ hx hpos)]

/-- **Trees broken at the second leaf are limits of trees.** Under the hypotheses of
`IsMorseSmaleTree.exists_homeomorph_Ico_of_secondLeaf_of_pos`, without a sign condition on the
length, the rigid tree `x` from `p` to `q`, `b` and `s` lies in the closure of the tree slice from
`p` to `q`, `r` and `s`. -/
theorem mem_closure_morseTreeSlice_of_secondLeaf (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₂ : hX₂.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₂ b = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1)
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ b + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hb₁ : b₁ ∈ hX₂.flow.unstableSet b ∩ hX₂.flow.stableSet r)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q b s) :
    x ∈ closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) := by
  rcases (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hp.le hx).lt_or_gt with hneg | hpos
  exacts [mem_closure_of_exists_homeomorph_Ico
      (h.exists_homeomorph_Ico_of_secondLeaf_of_neg h₂ hf₀ hf₂ hbr hp hb₁ hx hneg),
    mem_closure_of_exists_homeomorph_Ico
      (h.exists_homeomorph_Ico_of_secondLeaf_of_pos h₂ hf₀ hf₂ hbr hp hb₁ hx hpos)]

/-- **Trees broken at the third leaf are limits of trees.** Under the hypotheses of
`IsMorseSmaleTree.exists_homeomorph_Ico_of_thirdLeaf_of_pos`, without a sign condition on the
length, the rigid tree `x` from `p` to `q`, `r` and `b` lies in the closure of the tree slice from
`p` to `q`, `r` and `s`. -/
theorem mem_closure_morseTreeSlice_of_thirdLeaf (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hbs : manifoldMorseIndex 𝓘(ℝ, E) f₃ b = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1)
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ b)
    (hb₁ : b₁ ∈ hX₃.flow.unstableSet b ∩ hX₃.flow.stableSet s)
    (hx : x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r b) :
    x ∈ closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) := by
  rcases (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hp.le hx).lt_or_gt with hneg | hpos
  exacts [mem_closure_of_exists_homeomorph_Ico
      (h.exists_homeomorph_Ico_of_thirdLeaf_of_neg h₃ hf₀ hf₃ hbs hp hb₁ hx hneg),
    mem_closure_of_exists_homeomorph_Ico
      (h.exists_homeomorph_Ico_of_thirdLeaf_of_pos h₃ hf₀ hf₃ hbs hp hb₁ hx hpos)]

end IsAdaptedPseudoGradient.IsMorseSmaleTree

end TauCeti
