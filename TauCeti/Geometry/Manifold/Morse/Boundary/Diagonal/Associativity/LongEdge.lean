/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Transverse
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Transverse
public import TauCeti.Geometry.Manifold.Morse.Stable.LongNeck
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Metric flow trees with long internal edges

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold `M`,
with Morse–Smale pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them. The
associativity homotopy of the Morse cup product counts the metric flow trees from a critical point
`p` of `f₀` to critical points `q`, `r` and `s` of `f₁`, `f₂` and `f₃`, recorded by their signed
internal length `t` and their root vertex `v`: the points of the tree slice
`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`. Limits of trees of bounded length break at the
root and at the leaves (`TauCeti.IsAdaptedPseudoGradient.exists_mem_morseTreeSlice_of_mem_closure`).
This file treats the trees whose internal edge becomes long, which break along that edge.

**Long internal edges.** Consider points `vₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` whose images
`wₙ = Φ_Z^{tₙ}(vₙ)` under the flow of a pseudo-gradient `Z` adapted to `g` lie in
`W^s_{X₂}(r) ∩ W^s_{X₃}(s)`, with `tₙ → +∞`, `vₙ → v` and `wₙ → w`. These are trees of the second
shape for `Z = Y'`, and, exchanging the roles of the leaves, of the first shape for `Z = Y`. Then
`v` lies on a Y-slice `W^u_{X₀}(a) ∩ W^s_{X₁}(b) ∩ W^s_Z(e)` and `w` on a Y-slice
`W^u_Z(e') ∩ W^s_{X₂}(c) ∩ W^s_{X₃}(d)`, where the root has broken downwards, the leaves upwards,
and `ind e' ≤ ind e`, since the long segments of `Z`-trajectories from `vₙ` to `wₙ` break along a
chain of trajectories of `Z` from `e` to `e'`
(`TauCeti.IsAdaptedPseudoGradient.exists_mem_morseYSlice_of_tendsto_flow`). When the triples
`(X₀; X₁, Z)` and `(Z; X₂, X₃)` are Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`), each Y-slice bounds the indices of its
leaves by that of its root, and the indices add up to

`ind q + ind r + ind s ≤ ind b + ind c + ind d ≤ ind b + ind e' ≤ ind b + ind e ≤ ind a ≤ ind p`

(`IsMorseSmaleTriple.manifoldMorseIndex_add_add_le_of_tendsto_flow`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`, like the declarations named below). So:

* **Bounded length.** When `ind p < ind q + ind r + ind s`, the lengths of these trees are bounded
  (`IsMorseSmaleTriple.exists_forall_le_of_manifoldMorseIndex_lt`), and so are the signed lengths
  of the trees of a tree slice (`exists_forall_mem_morseTreeSlice_abs_fst_le`).
* **Finite rigid counts.** Hence for data that are Morse–Smale for trees
  (`IsMorseSmaleTree`), with the triples `(X₀; Y, X₃)`, `(Y; X₁, X₂)`, `(X₀; X₁, Y')` and
  `(Y'; X₂, X₃)` of both bracketings Morse–Smale, every rigid tree slice, with
  `ind p + 1 = ind q + ind r + ind s`, is finite (`IsMorseSmaleTree.finite_morseTreeSlice`):
  its trees have bounded length, and those of bounded length are finitely many
  (`IsMorseSmaleTree.finite_morseTreeSlice_inter_of_isCompact`). This is the finiteness hypothesis
  of the signed counts in `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Sign`.
* **Ends at infinite length.** When `ind p = ind q + ind r + ind s`, every inequality in the chain
  is an equality, so nothing breaks at the root or at the leaves and `e = e'`
  (`IsMorseSmaleTriple.exists_mem_morseYSlice_of_tendsto_flow_of_le`). The limit is then a pair of
  rigid Y-flow lines meeting at `e`: as the signed length tends to `+∞`, a tree broken along the
  internal edge of the second shape (`exists_mem_morseRightBrokenTreeSet_of_tendsto_atTop`), and as
  it tends to `-∞`, one broken along the internal edge of the first shape
  (`exists_mem_morseLeftBrokenTreeSet_of_tendsto_atBot`). These are the two broken binary products
  counted by `TauCeti.morseRightBrokenTreeSet` and `TauCeti.morseLeftBrokenTreeSet`.

The converse, the gluing half of the argument, is in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Gluing`: near each broken tree
there is exactly one tree of each large length, so the trees of a large length are as many as the
broken trees.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_mem_morseYSlice_of_tendsto_flow`: limits of trees with long internal edges lie on two
  Y-slices joined along the internal edge.
* `IsMorseSmaleTriple.manifoldMorseIndex_add_add_le_of_tendsto_flow`: the index count for such
  limits.
* `IsMorseSmaleTriple.exists_forall_le_of_manifoldMorseIndex_lt`,
  `exists_forall_mem_morseTreeSlice_abs_fst_le`: bounded internal lengths.
* `IsMorseSmaleTree.finite_morseTreeSlice`: rigid tree slices are finite.
* `IsMorseSmaleTriple.exists_mem_morseYSlice_of_tendsto_flow_of_le`,
  `exists_mem_morseRightBrokenTreeSet_of_tendsto_atTop`,
  `exists_mem_morseLeftBrokenTreeSet_of_tendsto_atBot`: the ends at infinite length of the
  one-dimensional tree slices are trees broken along their internal edge.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§4–5 (compactness of the moduli spaces of metric trees with three leaves, whose
  ends at infinite internal length are the broken binary products).
* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (flow trees for several Morse
  functions).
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
  {hZ : IsAdaptedPseudoGradient g Z} {p q r s v w : M} {t : ℕ → ℝ} {u : ℕ → M}

namespace IsAdaptedPseudoGradient

/-! ### Limits of trees with long internal edges -/

/-- **Trees with long internal edges break along it.** Let `X₀`, `X₁`, `X₂`, `X₃` and `Z` be
Morse–Smale pseudo-gradients adapted to Morse functions `f₀`, `f₁`, `f₂`, `f₃` and `g`. Let
`u n ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` converge to `v`, with `Φ_Z^{t n}(u n) ∈ W^s_{X₂}(r) ∩ W^s_{X₃}(s)`
converging to `w`, for lengths `t n → +∞`. Then `v` lies on the Y-slice of `(X₀; X₁, Z)` from `a`
to `b` and `e`, and `w` on the Y-slice of `(Z; X₂, X₃)` from `e'` to `c` and `d`, where `a = p` or
`ind a < ind p`, `b = q` or `ind q < ind b`, `c = r` or `ind r < ind c`, `d = s` or
`ind s < ind d`, and `ind e' ≤ ind e`. -/
theorem exists_mem_morseYSlice_of_tendsto_flow (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hZs : hZ.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g)
    (hu : ∀ n, u n ∈ hX₀.flow.unstableSet p ∧ u n ∈ hX₁.flow.stableSet q ∧
      hZ.flow (t n) (u n) ∈ hX₂.flow.stableSet r ∧ hZ.flow (t n) (u n) ∈ hX₃.flow.stableSet s)
    (ht : Tendsto t atTop atTop) (hv : Tendsto u atTop (𝓝 v))
    (hw : Tendsto (fun n ↦ hZ.flow (t n) (u n)) atTop (𝓝 w)) :
    ∃ a b c d e e', v ∈ hX₀.morseYSlice hX₁ hZ a b e ∧ w ∈ hZ.morseYSlice hX₂ hX₃ e' c d ∧
      (a = p ∨ manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₀ p) ∧
      (b = q ∨ manifoldMorseIndex 𝓘(ℝ, E) f₁ q < manifoldMorseIndex 𝓘(ℝ, E) f₁ b) ∧
      (c = r ∨ manifoldMorseIndex 𝓘(ℝ, E) f₂ r < manifoldMorseIndex 𝓘(ℝ, E) f₂ c) ∧
      (d = s ∨ manifoldMorseIndex 𝓘(ℝ, E) f₃ s < manifoldMorseIndex 𝓘(ℝ, E) f₃ d) ∧
      manifoldMorseIndex 𝓘(ℝ, E) g e' ≤ manifoldMorseIndex 𝓘(ℝ, E) g e := by
  -- Each vertex of the limit lies on the unstable or stable manifold of the critical point its
  -- orbit converges to; the internal edge breaks along a chain of trajectories of `Z`.
  obtain ⟨a, -, hva⟩ := hX₀.exists_tendsto_atBot v
  obtain ⟨b, -, hvb⟩ := hX₁.exists_tendsto_atTop v
  obtain ⟨e, -, hve⟩ := hZ.exists_tendsto_atTop v
  obtain ⟨e', -, hwe⟩ := hZ.exists_tendsto_atBot w
  obtain ⟨c, -, hwc⟩ := hX₂.exists_tendsto_atTop w
  obtain ⟨d, -, hwd⟩ := hX₃.exists_tendsto_atTop w
  have hva : v ∈ hX₀.flow.unstableSet a := Flow.mem_unstableSet.2 hva
  have hvb : v ∈ hX₁.flow.stableSet b := Flow.mem_stableSet.2 hvb
  have hve : v ∈ hZ.flow.stableSet e := Flow.mem_stableSet.2 hve
  have hwe : w ∈ hZ.flow.unstableSet e' := Flow.mem_unstableSet.2 hwe
  have hwc : w ∈ hX₂.flow.stableSet c := Flow.mem_stableSet.2 hwc
  have hwd : w ∈ hX₃.flow.stableSet d := Flow.mem_stableSet.2 hwd
  refine ⟨a, b, c, d, e, e', (hX₀.mem_morseYSlice hX₁ hZ).2 ⟨hva, hvb, hve⟩,
    (hZ.mem_morseYSlice hX₂ hX₃).2 ⟨hwe, hwc, hwd⟩, or_iff_not_imp_left.2 fun hap ↦ ?_,
    or_iff_not_imp_left.2 fun hbq ↦ ?_, or_iff_not_imp_left.2 fun hcr ↦ ?_,
    or_iff_not_imp_left.2 fun hds ↦ ?_,
    hZs.manifoldMorseIndex_le_of_tendsto_flow hg hve hwe hv ht hw⟩
  · exact h₀.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf₀ hap
      ⟨v, mem_closure_of_tendsto hv (.of_forall fun n ↦ (hu n).1), hva⟩
  · exact h₁.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf₁ hbq
      ⟨v, mem_closure_of_tendsto hv (.of_forall fun n ↦ (hu n).2.1), hvb⟩
  · exact h₂.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf₂ hcr
      ⟨w, mem_closure_of_tendsto hw (.of_forall fun n ↦ (hu n).2.2.1), hwc⟩
  · exact h₃.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf₃ hds
      ⟨w, mem_closure_of_tendsto hw (.of_forall fun n ↦ (hu n).2.2.2), hwd⟩

namespace IsMorseSmaleTriple

/-- **The index count along long internal edges.** Let `(X₀; X₁, Z)` and `(Z; X₂, X₃)` be
Morse–Smale triples of Morse–Smale pseudo-gradients adapted to Morse functions. If
`u n ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` converge, with `Φ_Z^{t n}(u n) ∈ W^s_{X₂}(r) ∩ W^s_{X₃}(s)`
converging too, for lengths `t n → +∞`, then `ind q + ind r + ind s ≤ ind p`. -/
theorem manifoldMorseIndex_add_add_le_of_tendsto_flow (hA : IsMorseSmaleTriple hX₀ hX₁ hZ)
    (hB : IsMorseSmaleTriple hZ hX₂ hX₃) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hZs : hZ.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g)
    (hu : ∀ n, u n ∈ hX₀.flow.unstableSet p ∧ u n ∈ hX₁.flow.stableSet q ∧
      hZ.flow (t n) (u n) ∈ hX₂.flow.stableSet r ∧ hZ.flow (t n) (u n) ∈ hX₃.flow.stableSet s)
    (ht : Tendsto t atTop atTop) (hv : Tendsto u atTop (𝓝 v))
    (hw : Tendsto (fun n ↦ hZ.flow (t n) (u n)) atTop (𝓝 w)) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r +
      manifoldMorseIndex 𝓘(ℝ, E) f₃ s ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ p := by
  obtain ⟨a, b, c, d, e, e', hv', hw', hap, hbq, hcr, hds, hee⟩ :=
    exists_mem_morseYSlice_of_tendsto_flow h₀ h₁ h₂ h₃ hZs hf₀ hf₁ hf₂ hf₃ hg hu ht hv hw
  have hle₀ := hA.manifoldMorseIndex_add_le hf₀ ⟨v, hv'⟩
  have hle₁ := hB.manifoldMorseIndex_add_le hg ⟨w, hw'⟩
  rcases hap with rfl | hap <;> rcases hbq with rfl | hbq <;> rcases hcr with rfl | hcr <;>
    rcases hds with rfl | hds <;> omega

/-- **The limits at infinite length of one-dimensional families are broken along the internal
edge.** Let `(X₀; X₁, Z)` and `(Z; X₂, X₃)` be Morse–Smale triples of Morse–Smale pseudo-gradients
adapted to Morse functions, and `ind p ≤ ind q + ind r + ind s`. If
`u n ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` converge to `v`, with
`Φ_Z^{t n}(u n) ∈ W^s_{X₂}(r) ∩ W^s_{X₃}(s)` converging to `w`, for lengths `t n → +∞`, then for a
critical point `e` of `g` with `ind p = ind q + ind e` and `ind e = ind r + ind s`, the point `v`
lies on the Y-slice of `(X₀; X₁, Z)` from `p` to `q` and `e`, and `w` on the Y-slice of
`(Z; X₂, X₃)` from `e` to `r` and `s`. -/
theorem exists_mem_morseYSlice_of_tendsto_flow_of_le (hA : IsMorseSmaleTriple hX₀ hX₁ hZ)
    (hB : IsMorseSmaleTriple hZ hX₂ hX₃) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hZs : hZ.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hu : ∀ n, u n ∈ hX₀.flow.unstableSet p ∧ u n ∈ hX₁.flow.stableSet q ∧
      hZ.flow (t n) (u n) ∈ hX₂.flow.stableSet r ∧ hZ.flow (t n) (u n) ∈ hX₃.flow.stableSet s)
    (ht : Tendsto t atTop atTop) (hv : Tendsto u atTop (𝓝 v))
    (hw : Tendsto (fun n ↦ hZ.flow (t n) (u n)) atTop (𝓝 w)) :
    ∃ e ∈ criticalPoints 𝓘(ℝ, E) g,
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
          manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g e ∧
        manifoldMorseIndex 𝓘(ℝ, E) g e =
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
        v ∈ hX₀.morseYSlice hX₁ hZ p q e ∧ w ∈ hZ.morseYSlice hX₂ hX₃ e r s := by
  obtain ⟨a, b, c, d, e, e', hv', hw', hap, hbq, hcr, hds, hee⟩ :=
    exists_mem_morseYSlice_of_tendsto_flow h₀ h₁ h₂ h₃ hZs hf₀ hf₁ hf₂ hf₃ hg hu ht hv hw
  have hle₀ := hA.manifoldMorseIndex_add_le hf₀ ⟨v, hv'⟩
  have hle₁ := hB.manifoldMorseIndex_add_le hg ⟨w, hw'⟩
  -- Every inequality of the index count is an equality: nothing breaks at the root or the leaves,
  -- and the internal edge breaks at a single critical point.
  obtain rfl : a = p := hap.resolve_right fun hlt ↦ by
    rcases hbq with rfl | hbq <;> rcases hcr with rfl | hcr <;> rcases hds with rfl | hds <;> omega
  obtain rfl : b = q := hbq.resolve_right fun hlt ↦ by
    rcases hcr with rfl | hcr <;> rcases hds with rfl | hds <;> omega
  obtain rfl : c = r := hcr.resolve_right fun hlt ↦ by rcases hds with rfl | hds <;> omega
  obtain rfl : d = s := hds.resolve_right fun hlt ↦ by omega
  have hve : v ∈ hZ.flow.stableSet e := ((hX₀.mem_morseYSlice hX₁ hZ).1 hv').2.2
  have hwe : w ∈ hZ.flow.unstableSet e' := ((hZ.mem_morseYSlice hX₂ hX₃).1 hw').1
  obtain rfl : e = e' := hZs.eq_of_tendsto_flow_of_manifoldMorseIndex_le hg hve hwe hv ht hw
    (by omega)
  exact ⟨e, mem_criticalPoints_iff_mfderiv_eq_zero.2 (hZ.mfderiv_eq_zero_of_mem_stableSet hve),
    by omega, by omega, hv', hw'⟩

/-- **Bounded internal lengths.** Let `(X₀; X₁, Z)` and `(Z; X₂, X₃)` be Morse–Smale triples of
Morse–Smale pseudo-gradients adapted to Morse functions, and `ind p < ind q + ind r + ind s`. Then
the lengths `t` of the trees with root vertex `v ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(q)` and inner vertex
`Φ_Z^t(v) ∈ W^s_{X₂}(r) ∩ W^s_{X₃}(s)` are bounded above. -/
theorem exists_forall_le_of_manifoldMorseIndex_lt (hA : IsMorseSmaleTriple hX₀ hX₁ hZ)
    (hB : IsMorseSmaleTriple hZ hX₂ hX₃) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hZs : hZ.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p < manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    ∃ C, ∀ (t : ℝ) (v : M), v ∈ hX₀.flow.unstableSet p → v ∈ hX₁.flow.stableSet q →
      hZ.flow t v ∈ hX₂.flow.stableSet r → hZ.flow t v ∈ hX₃.flow.stableSet s → t ≤ C := by
  by_contra! hC
  -- Trees of lengths `t n > n` have root and inner vertices converging along a subsequence, which
  -- the index count excludes.
  choose t u hu hq hr hs htn using fun n : ℕ ↦ hC n
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  obtain ⟨⟨v, w⟩, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n ↦ (u n, hZ.flow (t n) (u n))) fun _ ↦ mem_univ _
  have ht : Tendsto (t ∘ φ) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.cast_le.2 (hφ.id_le n)).trans (htn (φ n)).le)
      tendsto_natCast_atTop_atTop
  exact (hA.manifoldMorseIndex_add_add_le_of_tendsto_flow hB h₀ h₁ h₂ h₃ hZs hf₀ hf₁ hf₂ hf₃ hg
    (fun n ↦ ⟨hu (φ n), hq (φ n), hr (φ n), hs (φ n)⟩) ht hlim.fst_nhds hlim.snd_nhds).not_gt hind

end IsMorseSmaleTriple

/-! ### Tree slices -/

variable {g' : M → ℝ} {Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-- **The internal lengths of a tree slice are bounded.** Let `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'`
be Morse–Smale pseudo-gradients adapted to Morse functions, with Morse–Smale triples `(X₀; Y, X₃)`,
`(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)`, those of the two bracketings of the cup product.
If `ind p < ind q + ind r + ind s`, the signed lengths of the trees from `p` to `q`, `r` and `s` are
bounded. -/
theorem exists_forall_mem_morseTreeSlice_abs_fst_le (hYₗ : IsMorseSmaleTriple hX₀ hY hX₃)
    (hYₗ' : IsMorseSmaleTriple hY hX₁ hX₂) (hYᵣ : IsMorseSmaleTriple hX₀ hX₁ hY')
    (hYᵣ' : IsMorseSmaleTriple hY' hX₂ hX₃) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale)
    (hY's : hY'.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g)
    (hg' : IsMorse 𝓘(ℝ, E) g')
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p < manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    ∃ C, ∀ x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s, |x.1| ≤ C := by
  -- The first shape is a tree with root leaf `X₃` and internal edge `Y`, the second one with root
  -- leaf `X₁` and internal edge `Y'`.
  obtain ⟨C, hC⟩ := hYₗ.swap.exists_forall_le_of_manifoldMorseIndex_lt (p := p) (q := s) (r := q)
    (s := r) hYₗ' h₀ h₃ h₁ h₂ hYs hf₀ hf₃ hf₁ hf₂ hg (by omega)
  obtain ⟨C', hC'⟩ := hYᵣ.exists_forall_le_of_manifoldMorseIndex_lt hYᵣ' h₀ h₁ h₂ h₃ hY's hf₀
    hf₁ hf₂ hf₃ hg' hind
  refine ⟨max C C', fun x hx ↦ ?_⟩
  rcases (hX₀.mem_morseTreeSlice hX₁ hX₂ hX₃ hY hY').1 hx with
    ⟨ht, hp, hs, hq, hr⟩ | ⟨ht, hp, hq, hr, hs⟩
  · rw [abs_of_nonpos ht]
    exact (hC _ _ hp hs hq hr).trans (le_max_left _ _)
  · rw [abs_of_nonneg ht]
    exact (hC' _ _ hp hq hr hs).trans (le_max_right _ _)

/-- **The internal lengths of trees are uniformly bounded.** Under the hypotheses of
`exists_forall_mem_morseTreeSlice_abs_fst_le`, for all large `T` the trees from any critical point
`a` of `f₀` to any critical points `b`, `c` and `d` of `f₁`, `f₂` and `f₃` with
`ind a < ind b + ind c + ind d` have signed lengths in `(-T, T)`. -/
theorem eventually_forall_mem_morseTreeSlice_abs_fst_lt (hYₗ : IsMorseSmaleTriple hX₀ hY hX₃)
    (hYₗ' : IsMorseSmaleTriple hY hX₁ hX₂) (hYᵣ : IsMorseSmaleTriple hX₀ hX₁ hY')
    (hYᵣ' : IsMorseSmaleTriple hY' hX₂ hX₃) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale)
    (hY's : hY'.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g)
    (hg' : IsMorse 𝓘(ℝ, E) g') :
    ∀ᶠ T in atTop, ∀ (a : criticalPoints 𝓘(ℝ, E) f₀) (b : criticalPoints 𝓘(ℝ, E) f₁)
      (c : criticalPoints 𝓘(ℝ, E) f₂) (d : criticalPoints 𝓘(ℝ, E) f₃),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d →
      ∀ x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d, |x.1| < T := by
  have := hf₀.finite_criticalPoints.to_subtype
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  have := hf₃.finite_criticalPoints.to_subtype
  -- There are finitely many tree slices, each with bounded lengths.
  refine eventually_all.2 fun a ↦ eventually_all.2 fun b ↦ eventually_all.2 fun c ↦
    eventually_all.2 fun d ↦ ?_
  by_cases habcd : manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
    manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d
  · obtain ⟨C, hC⟩ := exists_forall_mem_morseTreeSlice_abs_fst_le hYₗ hYₗ' hYᵣ hYᵣ' h₀ h₁ h₂ h₃ hYs
      hY's hf₀ hf₁ hf₂ hf₃ hg hg' habcd
    filter_upwards [eventually_gt_atTop C] with T hT _ x hx using (hC x hx).trans_lt hT
  · exact .of_forall fun _ h' ↦ absurd h' habcd

/-- **Rigid tree slices are finite.** Let the data be Morse–Smale for trees, with Morse–Smale
pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to Morse functions and Morse–Smale
triples `(X₀; Y, X₃)`, `(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)`. If
`ind p + 1 ≤ ind q + ind r + ind s`, the tree slice from `p` to `q`, `r` and `s` is finite: there
are no rigid trees of unbounded length, and finitely many of bounded length. -/
theorem IsMorseSmaleTree.finite_morseTreeSlice (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hYₗ : IsMorseSmaleTriple hX₀ hY hX₃) (hYₗ' : IsMorseSmaleTriple hY hX₁ hX₂)
    (hYᵣ : IsMorseSmaleTriple hX₀ hX₁ hY') (hYᵣ' : IsMorseSmaleTriple hY' hX₂ hX₃)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale) (hY's : hY'.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s).Finite := by
  obtain ⟨C, hC⟩ := exists_forall_mem_morseTreeSlice_abs_fst_le hYₗ hYₗ' hYᵣ hYᵣ' h₀ h₁ h₂ h₃ hYs
    hY's hf₀ hf₁ hf₂ hf₃ hg hg' hind
  refine (h.finite_morseTreeSlice_inter_of_isCompact h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind
    ((isCompact_Icc (a := -C) (b := C)).prod (isCompact_univ (X := M)))).subset
    fun x hx ↦ ⟨hx, abs_le.1 (hC x hx), mem_univ _⟩

/-- **The ends of one-dimensional tree slices at length `+∞`.** Let `X₀`, `X₁`, `X₂`, `X₃` and `Y'`
be Morse–Smale pseudo-gradients adapted to Morse functions, with Morse–Smale triples `(X₀; X₁, Y')`
and `(Y'; X₂, X₃)`, and `ind p = ind q + ind r + ind s`. If trees `x n` from `p` to `q`, `r` and
`s` have signed lengths tending to `+∞`, root vertices converging to `v` and inner vertices
`Φ_{Y'}^{(x n).1}((x n).2)` converging to `w`, then `(e, v, w)` is a tree broken along the internal
edge of the second shape, for a critical point `e` of `g'`: a point of
`TauCeti.morseRightBrokenTreeSet` for the Y-slices of `(X₀; X₁, Y')` and `(Y'; X₂, X₃)`. -/
theorem exists_mem_morseRightBrokenTreeSet_of_tendsto_atTop (hYᵣ : IsMorseSmaleTriple hX₀ hX₁ hY')
    (hYᵣ' : IsMorseSmaleTriple hY' hX₂ hX₃) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hY's : hY'.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg' : IsMorse 𝓘(ℝ, E) g') {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) {x : ℕ → ℝ × M}
    (hx : ∀ n, x n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (ht : Tendsto (fun n ↦ (x n).1) atTop atTop) (hv : Tendsto (fun n ↦ (x n).2) atTop (𝓝 v))
    (hw : Tendsto (fun n ↦ hY'.flow (x n).1 (x n).2) atTop (𝓝 w)) :
    ∃ e, (e, v, w) ∈ morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' (hX₀.morseYSlice hX₁ hY')
      (hY'.morseYSlice hX₂ hX₃) p q r s := by
  -- Discard the trees of nonpositive length, which are finitely many in the sequence; the others
  -- are trees of the second shape.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_gt_atTop 0)
  have hu (n : ℕ) := (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY'
    (hN (n + N) (Nat.le_add_left N n)).le).1 (hx (n + N))
  obtain ⟨e, he, hpe, her, hv', hw'⟩ :=
    hYᵣ.exists_mem_morseYSlice_of_tendsto_flow_of_le hYᵣ' h₀ h₁ h₂ h₃ hY's hf₀ hf₁ hf₂ hf₃ hg'
      hind.le hu (ht.comp (tendsto_add_atTop_nat N)) (hv.comp (tendsto_add_atTop_nat N))
      (hw.comp (tendsto_add_atTop_nat N))
  exact ⟨⟨e, he⟩, mem_morseRightBrokenTreeSet.2 ⟨hpe, her, hv', hw'⟩⟩

/-- **The ends of one-dimensional tree slices at length `-∞`.** Let `X₀`, `X₁`, `X₂`, `X₃` and `Y`
be Morse–Smale pseudo-gradients adapted to Morse functions, with Morse–Smale triples `(X₀; Y, X₃)`
and `(Y; X₁, X₂)`, and `ind p = ind q + ind r + ind s`. If trees `x n` from `p` to `q`, `r` and `s`
have signed lengths tending to `-∞`, root vertices converging to `v` and inner vertices
`Φ_Y^{-(x n).1}((x n).2)` converging to `w`, then `(e, v, w)` is a tree broken along the internal
edge of the first shape, for a critical point `e` of `g`: a point of
`TauCeti.morseLeftBrokenTreeSet` for the Y-slices of `(X₀; Y, X₃)` and `(Y; X₁, X₂)`. -/
theorem exists_mem_morseLeftBrokenTreeSet_of_tendsto_atBot (hYₗ : IsMorseSmaleTriple hX₀ hY hX₃)
    (hYₗ' : IsMorseSmaleTriple hY hX₁ hX₂) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) {x : ℕ → ℝ × M}
    (hx : ∀ n, x n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (ht : Tendsto (fun n ↦ (x n).1) atTop atBot) (hv : Tendsto (fun n ↦ (x n).2) atTop (𝓝 v))
    (hw : Tendsto (fun n ↦ hY.flow (-(x n).1) (x n).2) atTop (𝓝 w)) :
    ∃ e, (e, v, w) ∈ morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hY hX₃)
      (hY.morseYSlice hX₁ hX₂) p q r s := by
  -- Discard the trees of nonnegative length, which are finitely many in the sequence; the others
  -- are trees of the first shape, with root leaf `X₃` and internal edge `Y` of length `-(x n).1`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_lt_atBot 0)
  have hu (n : ℕ) := (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY'
    (hN (n + N) (Nat.le_add_left N n)).le).1 (hx (n + N))
  obtain ⟨e, he, hpe, hes, hv', hw'⟩ :=
    hYₗ.swap.exists_mem_morseYSlice_of_tendsto_flow_of_le hYₗ' h₀ h₃ h₁ h₂ hYs hf₀ hf₃ hf₁ hf₂ hg
      (by omega) hu
      (tendsto_neg_atBot_atTop.comp (ht.comp (tendsto_add_atTop_nat N)))
      (hv.comp (tendsto_add_atTop_nat N)) (hw.comp (tendsto_add_atTop_nat N))
  exact ⟨⟨e, he⟩, mem_morseLeftBrokenTreeSet.2
    ⟨by dsimp only; omega, hes, by rwa [hX₀.morseYSlice_comm hX₃ hY], hw'⟩⟩

end IsAdaptedPseudoGradient

end TauCeti
