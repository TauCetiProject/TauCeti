/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.LongEdge
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.ChainMap
import TauCeti.Geometry.Manifold.Morse.Gluing.FixedTime
import TauCeti.Data.Set.Card
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Gluing metric flow trees along a long internal edge

Let `f₀`, `f₁`, `f₂`, `f₃` and `g` be Morse functions on a compact boundaryless manifold `M`, with
Morse–Smale pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃` and `Z` adapted to them, and let the triples
`(X₀; X₁, Z)` and `(Z; X₂, X₃)` be Morse–Smale. A metric flow tree from a critical point `p` of
`f₀` to critical points `q`, `r` and `s` of `f₁`, `f₂` and `f₃` whose internal edge is a trajectory
of `Z` of length `T` is recorded by its root vertex

`u ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with `Φ_Z^T(u) ∈ W^s_{X₂}(r) ∩ W^s_{X₃}(s)`.

When `ind p = ind q + ind r + ind s` these trees form a one-dimensional family, and as `T → ∞` they
break along the internal edge into pairs of rigid Y-flow lines meeting at a critical point `e` of
`g`: a point `v` of the Y-slice of `(X₀; X₁, Z)` from `p` to `q` and `e` and a point `w` of the
Y-slice of `(Z; X₂, X₃)` from `e` to `r` and `s`, with `ind p = ind q + ind e` and
`ind e = ind r + ind s`
(`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.LongEdge`). This file proves the
converse, the gluing half of the argument.

* **Local gluing.** Each such broken tree `(e, v, w)` is glued by exactly one tree of each large
  length near it: there is a neighbourhood `U` of `(v, w)` in `M × M` such that, for every smaller
  neighbourhood, for all large `T` exactly one root vertex `u` of a tree of length `T` has
  `(u, Φ_Z^T(u))` in it
  (`IsMorseSmaleTriple.eventually_existsUnique_flow_mem_of_mem_morseYSlice`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`, like the declarations named below). This is the gluing in a
  fixed time at the critical point `e`
  (`TauCeti.IsAdaptedPseudoGradient.eventually_existsUnique_flow_mem_of_isSliceChart`), applied to
  `W^u_{X₀}(p) ∩ W^s_{X₁}(q)`, which near `v` has dimension `ind e` and is transverse to
  `W^s_Z(e)`, and to `W^s_{X₂}(r) ∩ W^s_{X₃}(s)`, which near `w` has codimension `ind e` and is
  transverse to `W^u_Z(e)`. Both come from the Morse–Smale conditions of the two triples
  (`IsMorseSmaleTriple.exists_isSliceChart_unstableSet_inter_stableSet` and
  `IsMorseSmaleTriple.exists_isSliceChart_stableSet_inter_stableSet`).
* **Counting.** By the compactness of trees with long internal edges
  (`IsMorseSmaleTriple.exists_mem_morseYSlice_of_tendsto_flow_of_le`), for all large `T` every tree
  of length `T` is near one of the broken trees
  (`IsMorseSmaleTriple.eventually_forall_exists_mem_morseRightBrokenTreeSet`). Separating the
  finitely many broken trees by disjoint neighbourhoods, each tree of a large length lies near
  exactly one of them and is then the one glued at it. So for all large `T` the trees of length
  `T` are as many as the trees broken along the internal edge, counted by
  `TauCeti.morseRightBrokenTreeSet`
  (`IsMorseSmaleTriple.eventually_encard_setOf_flow_mem_eq_encard_morseRightBrokenTreeSet`).

For the tree slice `TauCeti.IsAdaptedPseudoGradient.morseTreeSlice` of the associativity homotopy
this says that the trees of a large signed length `T` are as many as the trees broken along the
internal edge of the second shape
(`eventually_encard_setOf_mk_mem_morseTreeSlice_eq_encard_morseRightBrokenTreeSet`), and those of a
very negative signed length as many as the trees broken along the internal edge of the first shape
(`eventually_encard_setOf_mk_mem_morseTreeSlice_eq_encard_morseLeftBrokenTreeSet`). The numbers of
these broken trees are the coefficients of `a ∪ (b ∪ c)` and of `(a ∪ b) ∪ c` respectively. This is
the gluing half of the identification of the ends at infinite length of the one-dimensional tree
slice with the broken trees. The parity count of all the ends of the tree slice, which also involves
the trees broken at the root and at the leaves, is not treated here.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleTriple.eventually_existsUnique_flow_mem_of_mem_morseYSlice`: a tree broken along
  its internal edge is glued by exactly one tree of each large length near it.
* `IsMorseSmaleTriple.eventually_forall_exists_mem_morseRightBrokenTreeSet`: every tree of a large
  length is near a broken tree.
* `IsMorseSmaleTriple.eventually_encard_setOf_flow_mem_eq_encard_morseRightBrokenTreeSet`: for
  large lengths, the trees of a given length are as many as the broken trees.
* `eventually_encard_setOf_mk_mem_morseTreeSlice_eq_encard_morseRightBrokenTreeSet` and
  `eventually_encard_setOf_mk_mem_morseTreeSlice_eq_encard_morseLeftBrokenTreeSet`: the same for
  the two ends of the tree slice.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§4–5 (compactness and gluing of the moduli spaces of metric trees with three
  leaves, whose ends at infinite internal length are the broken binary products).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories, using a pseudo-gradient that is linear near the
  critical points).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g : M → ℝ} {X₀ X₁ X₂ X₃ Z : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hZ : IsAdaptedPseudoGradient g Z}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmaleTriple

/-- **Gluing a tree broken along its internal edge.** Let `(X₀; X₁, Z)` and `(Z; X₂, X₃)` be
Morse–Smale triples of pseudo-gradients adapted to `f₀`, `f₁`, `f₂`, `f₃` and `g`, with `f₀` and
`g` Morse. Let `v` lie on the Y-slice of `(X₀; X₁, Z)` from `p` to `q` and `e`, and `w` on the
Y-slice of `(Z; X₂, X₃)` from `e` to `r` and `s`, where `ind p = ind q + ind e` and
`ind e = ind r + ind s`. Then there is a neighbourhood `U` of `(v, w)` such that for every
neighbourhood `V` of `(v, w)` and all large `T`, exactly one point `u` of
`W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with `Φ_Z^T(u) ∈ W^s_{X₂}(r) ∩ W^s_{X₃}(s)` has
`(u, Φ_Z^T(u)) ∈ U ∩ V`: the broken tree is glued by exactly one tree of each large length. -/
theorem eventually_existsUnique_flow_mem_of_mem_morseYSlice (hA : IsMorseSmaleTriple hX₀ hX₁ hZ)
    (hB : IsMorseSmaleTriple hZ hX₂ hX₃) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg : IsMorse 𝓘(ℝ, E) g)
    {p q r s e v w : M}
    (hpe : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g e)
    (her : manifoldMorseIndex 𝓘(ℝ, E) g e =
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hv : v ∈ hX₀.morseYSlice hX₁ hZ p q e) (hw : w ∈ hZ.morseYSlice hX₂ hX₃ e r s) :
    ∃ U ∈ 𝓝 (v, w), ∀ V ∈ 𝓝 (v, w), ∀ᶠ T in atTop, ∃! u,
      (u ∈ hX₀.flow.unstableSet p ∧ u ∈ hX₁.flow.stableSet q ∧
        hZ.flow T u ∈ hX₂.flow.stableSet r ∧ hZ.flow T u ∈ hX₃.flow.stableSet s) ∧
      (u, hZ.flow T u) ∈ U ∩ V := by
  obtain ⟨hvp, hvq, hve⟩ := (hX₀.mem_morseYSlice hX₁ hZ).1 hv
  obtain ⟨hwe, hwr, hws⟩ := (hZ.mem_morseYSlice hX₂ hX₃).1 hw
  -- Near `v`, `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` has dimension `ind e` and is transverse to `W^s_Z(e)`;
  -- near `w`, `W^s_{X₂}(r) ∩ W^s_{X₃}(s)` has codimension `ind e` and is transverse to `W^u_Z(e)`.
  obtain ⟨LA, φA, hvφA, hφA, hSA, hLA, htrA⟩ :=
    hA.swap.exists_isSliceChart_unstableSet_inter_stableSet hf₀
      (by rwa [morseYSlice_comm] : v ∈ hX₀.morseYSlice hZ hX₁ p e q) (by omega)
  obtain ⟨LB, φB, hwφB, hφB, hSB, hLB, htrB⟩ :=
    hB.exists_isSliceChart_stableSet_inter_stableSet hw her
  obtain ⟨Na, hNa, Nb, hNb, huniq⟩ := hZ.eventually_eq_of_flow_mem_of_isSliceChart hg hve hwe hφA
    hSA hvφA ⟨hvp, hvq⟩ htrA hφB hSB hwφB ⟨hwr, hws⟩ htrB hLA.le hLB.le
  obtain ⟨c, hcv, hcw, hc⟩ := hZ.exists_tendsto_eventually_flow_mem_of_isSliceChart hg hve hwe hφA
    hSA hvφA ⟨hvp, hvq⟩ htrA hφB hSB hwφB ⟨hwr, hws⟩ htrB
  refine ⟨Na ×ˢ Nb, prod_mem_nhds hNa hNb, fun V hV ↦ ?_⟩
  have hcV : ∀ᶠ T in atTop, (c T, hZ.flow T (c T)) ∈ Na ×ˢ Nb ∩ V :=
    (hcv.prodMk_nhds hcw).eventually (inter_mem (prod_mem_nhds hNa hNb) hV)
  filter_upwards [huniq, hc, hcV] with T hT hcT hcVT
  refine ⟨c T, ⟨⟨hcT.1.1, hcT.1.2, hcT.2.1, hcT.2.2⟩, hcVT⟩, fun u ⟨hu, huU⟩ ↦ ?_⟩
  exact hT u ⟨⟨hu.1, hu.2.1⟩, huU.1.1⟩ (c T) ⟨hcT.1, hcVT.1.1⟩ ⟨⟨hu.2.2.1, hu.2.2.2⟩, huU.1.2⟩
    ⟨hcT.2, hcVT.1.2⟩

/-- **Trees of a large length lie near broken trees.** Let `X₀`, `X₁`, `X₂`, `X₃` and `Z` be
Morse–Smale pseudo-gradients adapted to Morse functions `f₀`, `f₁`, `f₂`, `f₃` and `g`, with
Morse–Smale triples `(X₀; X₁, Z)` and `(Z; X₂, X₃)`, and `ind p ≤ ind q + ind r + ind s`. Given a
neighbourhood `W b` of the pair of vertices of each tree `b` broken along its internal edge, for
all large `T` every point `u ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with
`Φ_Z^T(u) ∈ W^s_{X₂}(r) ∩ W^s_{X₃}(s)` has `(u, Φ_Z^T(u)) ∈ W b` for some broken tree `b`. -/
theorem eventually_forall_exists_mem_morseRightBrokenTreeSet (hA : IsMorseSmaleTriple hX₀ hX₁ hZ)
    (hB : IsMorseSmaleTriple hZ hX₂ hX₃) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hZs : hZ.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    {W : criticalPoints 𝓘(ℝ, E) g × M × M → Set (M × M)}
    (hW : ∀ b ∈ morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hX₁ hZ)
      (hZ.morseYSlice hX₂ hX₃) p q r s, W b ∈ 𝓝 b.2) :
    ∀ᶠ T in atTop, ∀ u, (u ∈ hX₀.flow.unstableSet p ∧ u ∈ hX₁.flow.stableSet q ∧
      hZ.flow T u ∈ hX₂.flow.stableSet r ∧ hZ.flow T u ∈ hX₃.flow.stableSet s) →
      ∃ b ∈ morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hX₁ hZ)
        (hZ.morseYSlice hX₂ hX₃) p q r s, (u, hZ.flow T u) ∈ W b := by
  by_contra hne
  -- Otherwise there are trees of lengths `t n ≥ n` far from every broken tree.
  have hfreq := frequently_atTop.1 (not_eventually.1 hne)
  choose t htn hT using fun n : ℕ ↦ hfreq n
  simp only [not_forall, exists_prop] at hT
  choose u hu hnot using hT
  -- Their vertices converge along a subsequence, and the limit is a broken tree.
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  obtain ⟨⟨v, w⟩, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n ↦ (u n, hZ.flow (t n) (u n))) fun _ ↦ mem_univ _
  have ht : Tendsto (t ∘ φ) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.cast_le.2 (hφ.id_le n)).trans (htn (φ n)))
      tendsto_natCast_atTop_atTop
  obtain ⟨e, he, hpe, her, hv, hw⟩ := hA.exists_mem_morseYSlice_of_tendsto_flow_of_le hB h₀ h₁ h₂
    h₃ hZs hf₀ hf₁ hf₂ hf₃ hg hind (fun n ↦ hu (φ n)) ht hlim.fst_nhds hlim.snd_nhds
  have hb : (⟨e, he⟩, v, w) ∈ morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hX₁ hZ)
      (hZ.morseYSlice hX₂ hX₃) p q r s := mem_morseRightBrokenTreeSet.2 ⟨hpe, her, hv, hw⟩
  obtain ⟨n, hn⟩ := (hlim.eventually (hW _ hb)).exists
  exact hnot (φ n) ⟨_, hb, hn⟩

/-- **Counting trees of a large length by the broken trees.** Let `X₀`, `X₁`, `X₂`, `X₃` and `Z` be
Morse–Smale pseudo-gradients adapted to Morse functions `f₀`, `f₁`, `f₂`, `f₃` and `g`, with
Morse–Smale triples `(X₀; X₁, Z)` and `(Z; X₂, X₃)`, and `ind p = ind q + ind r + ind s`. Then for
all large `T`, the points `u ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with
`Φ_Z^T(u) ∈ W^s_{X₂}(r) ∩ W^s_{X₃}(s)` are as many as the trees broken along their internal edge:
the triples `(e, v, w)` of a critical point `e` of `g` with `ind p = ind q + ind e` and
`ind e = ind r + ind s`, a point `v` of the Y-slice of `(X₀; X₁, Z)` from `p` to `q` and `e` and a
point `w` of the Y-slice of `(Z; X₂, X₃)` from `e` to `r` and `s`. -/
theorem eventually_encard_setOf_flow_mem_eq_encard_morseRightBrokenTreeSet
    (hA : IsMorseSmaleTriple hX₀ hX₁ hZ) (hB : IsMorseSmaleTriple hZ hX₂ hX₃)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hZs : hZ.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hg : IsMorse 𝓘(ℝ, E) g) {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
    {r : criticalPoints 𝓘(ℝ, E) f₂} {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    ∀ᶠ T in atTop, {u | u ∈ hX₀.flow.unstableSet p ∧ u ∈ hX₁.flow.stableSet q ∧
        hZ.flow T u ∈ hX₂.flow.stableSet r ∧ hZ.flow T u ∈ hX₃.flow.stableSet s}.encard =
      (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hX₁ hZ)
        (hZ.morseYSlice hX₂ hX₃) p q r s).encard := by
  set R := morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hX₁ hZ)
    (hZ.morseYSlice hX₂ hX₃) p q r s
  have hR : R.Finite := finite_morseRightBrokenTreeSet hg p q r s
    (fun e he ↦ hA.finite_morseYSlice h₀ h₁ hZs hf₀ hf₁ hg he.le)
    (fun e he ↦ hB.finite_morseYSlice hZs h₂ h₃ hg hf₂ hf₃ he.le)
  -- A broken tree is determined by its two vertices, since the root vertex flows into `e`.
  have hinj : InjOn (fun b : criticalPoints 𝓘(ℝ, E) g × M × M ↦ b.2) R := by
    intro b hb b' hb' hbb'
    have he := ((hX₀.mem_morseYSlice hX₁ hZ).1 (mem_morseRightBrokenTreeSet.1 hb).2.2.1).2.2
    have he' := ((hX₀.mem_morseYSlice hX₁ hZ).1 (mem_morseRightBrokenTreeSet.1 hb').2.2.1).2.2
    rw [show b.2.1 = b'.2.1 from congrArg Prod.fst hbb'] at he
    exact Prod.ext (Subtype.ext (tendsto_nhds_unique (Flow.mem_stableSet.1 he)
      (Flow.mem_stableSet.1 he'))) hbb'
  -- Separate the vertex pairs of the broken trees by pairwise disjoint open sets, and glue at each
  -- broken tree inside its separating set.
  obtain ⟨O, hO, hOdisj⟩ := (hR.image fun b ↦ b.2).t2_separation
  have hOR : R.PairwiseDisjoint (fun b ↦ O b.2) := fun b hb b' hb' hne ↦
    hOdisj (mem_image_of_mem _ hb) (mem_image_of_mem _ hb') (hinj.ne hb hb' hne)
  choose! U hU hUV using fun b (hb : b ∈ R) ↦
    hA.eventually_existsUnique_flow_mem_of_mem_morseYSlice hB hf₀ hg
      (mem_morseRightBrokenTreeSet.1 hb).1 (mem_morseRightBrokenTreeSet.1 hb).2.1
      (mem_morseRightBrokenTreeSet.1 hb).2.2.1 (mem_morseRightBrokenTreeSet.1 hb).2.2.2
  have hOn (b : criticalPoints 𝓘(ℝ, E) g × M × M) : O b.2 ∈ 𝓝 b.2 :=
    (hO b.2).2.mem_nhds (hO b.2).1
  filter_upwards [hR.eventually_all.2 fun b hb ↦ hUV b hb (O b.2) (hOn b),
    hA.eventually_forall_exists_mem_morseRightBrokenTreeSet hB h₀ h₁ h₂ h₃ hZs hf₀ hf₁ hf₂ hf₃ hg
      hind.le fun b hb ↦ inter_mem (hU b hb) (hOn b)] with T hT hcover
  -- Each tree of length `T` is the one glued at exactly one broken tree.
  have key := Set.encard_inter_preimage_singleton_eq_of_cover (f := fun _ : M ↦ ()) (y := ())
    (s := {u | u ∈ hX₀.flow.unstableSet p ∧ u ∈ hX₁.flow.stableSet q ∧
      hZ.flow T u ∈ hX₂.flow.stableSet r ∧ hZ.flow T u ∈ hX₃.flow.stableSet s})
    (U := fun b ↦ {u | (u ∈ hX₀.flow.unstableSet p ∧ u ∈ hX₁.flow.stableSet q ∧
      hZ.flow T u ∈ hX₂.flow.stableSet r ∧ hZ.flow T u ∈ hX₃.flow.stableSet s) ∧
      (u, hZ.flow T u) ∈ U b ∩ O b.2})
    (fun _ _ _ hu ↦ hu.1) (fun b hb _ hu _ hu' _ ↦ (hT b hb).unique hu hu')
    (fun b hb b' hb' hne ↦ Set.disjoint_left.2 fun _ hu hu' ↦
      Set.disjoint_left.1 (hOR hb hb' hne) hu.2.2 hu'.2.2)
    (fun b hb ↦ let ⟨u, hu, _⟩ := hT b hb; ⟨u, hu, rfl⟩)
    fun u hu _ ↦ let ⟨b, hb, hbu⟩ := hcover u hu; ⟨b, hb, hu, hbu⟩
  rwa [preimage_const_of_mem (mem_singleton _), inter_univ] at key
end IsMorseSmaleTriple

/-! ### The ends of tree slices at infinite length -/

variable {g' : M → ℝ} {Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-- **The trees of a large signed length.** Let `X₀`, `X₁`, `X₂`, `X₃` and `Y'` be Morse–Smale
pseudo-gradients adapted to Morse functions, with Morse–Smale triples `(X₀; X₁, Y')` and
`(Y'; X₂, X₃)`, and `ind p = ind q + ind r + ind s`. Then for all large `T`, the trees of the tree
slice from `p` to `q`, `r` and `s` of signed length `T` are as many as the trees broken along the
internal edge of the second shape, `TauCeti.morseRightBrokenTreeSet` for the Y-slices of
`(X₀; X₁, Y')` and `(Y'; X₂, X₃)`. -/
theorem eventually_encard_setOf_mk_mem_morseTreeSlice_eq_encard_morseRightBrokenTreeSet
    (hYᵣ : IsMorseSmaleTriple hX₀ hX₁ hY') (hYᵣ' : IsMorseSmaleTriple hY' hX₂ hX₃)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hY's : hY'.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hg' : IsMorse 𝓘(ℝ, E) g') {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
    {r : criticalPoints 𝓘(ℝ, E) f₂} {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    ∀ᶠ T in atTop, {v | (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.encard =
      (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' (hX₀.morseYSlice hX₁ hY')
        (hY'.morseYSlice hX₂ hX₃) p q r s).encard := by
  filter_upwards [hYᵣ.eventually_encard_setOf_flow_mem_eq_encard_morseRightBrokenTreeSet hYᵣ' h₀
    h₁ h₂ h₃ hY's hf₀ hf₁ hf₂ hf₃ hg' hind, eventually_ge_atTop 0] with T hT hT₀
  rw [← hT]
  congr 1
  ext v
  exact hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' hT₀

/-- **The trees of a very negative signed length.** Let `X₀`, `X₁`, `X₂`, `X₃` and `Y` be
Morse–Smale pseudo-gradients adapted to Morse functions, with Morse–Smale triples `(X₀; Y, X₃)` and
`(Y; X₁, X₂)`, and `ind p = ind q + ind r + ind s`. Then for all sufficiently negative `t`, the
trees of the tree slice from `p` to `q`, `r` and `s` of signed length `t` are as many as the trees
broken along the internal edge of the first shape, `TauCeti.morseLeftBrokenTreeSet` for the
Y-slices of `(X₀; Y, X₃)` and `(Y; X₁, X₂)`. -/
theorem eventually_encard_setOf_mk_mem_morseTreeSlice_eq_encard_morseLeftBrokenTreeSet
    (hYₗ : IsMorseSmaleTriple hX₀ hY hX₃) (hYₗ' : IsMorseSmaleTriple hY hX₁ hX₂)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hg : IsMorse 𝓘(ℝ, E) g) {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
    {r : criticalPoints 𝓘(ℝ, E) f₂} {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    ∀ᶠ t in atBot, {v | (t, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.encard =
      (morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hY hX₃)
        (hY.morseYSlice hX₁ hX₂) p q r s).encard := by
  -- The first shape is a tree with root leaf `X₃` and internal edge `Y` of length `-t`.
  have h := hYₗ.swap.eventually_encard_setOf_flow_mem_eq_encard_morseRightBrokenTreeSet
    (p := p) (q := s) (r := q) (s := r) hYₗ' h₀ h₃ h₁ h₂ hYs hf₀ hf₃ hf₁ hf₂ hg (by omega)
  have hset : morseRightBrokenTreeSet f₀ f₃ f₁ f₂ g (hX₀.morseYSlice hX₃ hY)
      (hY.morseYSlice hX₁ hX₂) p s q r = morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g
        (hX₀.morseYSlice hY hX₃) (hY.morseYSlice hX₁ hX₂) p q r s := by
    ext x
    rw [mem_morseRightBrokenTreeSet, mem_morseLeftBrokenTreeSet, hX₀.morseYSlice_comm hY hX₃]
    exact and_congr (by omega) Iff.rfl
  filter_upwards [tendsto_neg_atBot_atTop.eventually h, eventually_le_atBot 0] with t ht ht₀
  rw [← hset, ← ht]
  congr 1
  ext v
  exact hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' ht₀

end IsAdaptedPseudoGradient

end TauCeti
