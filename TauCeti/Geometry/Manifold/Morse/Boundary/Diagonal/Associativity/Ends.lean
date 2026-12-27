/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.EndpointCoordinate
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Cohomology
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Gluing
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Records
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.LeafBroken
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Manifold
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.RootBroken
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.ZeroLength
import TauCeti.Geometry.Manifold.Morse.Stable.Breaking
import TauCeti.Geometry.Manifold.Boundary.LocalModels
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Dynamics.Flow.Lyapunov
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Broken metric flow trees come in pairs

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold `M`,
with Morse–Smale pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them, Morse–Smale
for trees (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`), with the triples `(X₀; Y, X₃)`,
`(Y; X₁, X₂)`, `(X₀; X₁, Y')` and `(Y'; X₂, X₃)` Morse–Smale. For critical points with
`ind p = ind q + ind r + ind s`, the metric flow trees from `p` to `q`, `r` and `s`, the points of
the tree slice `TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`, form a one-dimensional space. This
file shows that its ends, the trees broken along the internal edge of either shape, at the root and
at each leaf, are evenly many in total
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree.even_ncard_ends_morseTreeSlice`). This is exactly
the associativity homotopy formula of the mod-two Morse cup product
(`IsMorseSmaleTree.morseCupProduct_morseCupProduct_add_eq`), so the mod-two Morse cup product is
associative on cohomology
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct_assoc`).

The ends at infinite length are counted at a large finite length instead. For a large `T` the
trees of lengths `T` and `-T` are as many as the trees broken along the internal edges
(`eventually_encard_setOf_mk_mem_morseTreeSlice_eq_encard_morseRightBrokenTreeSet` and its left
counterpart), and they are endpoints of the tree slice truncated at lengths in `[-T, T]`
(`eventually_exists_homeomorph_Ico_of_mk_mem_morseTreeSlice` and its negative counterpart). As for
the Y-slices in `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.ChainMap`, the truncated tree
slice is compactified by recording each tree `x` by the point of the `X₀`-orbit of its root vertex
on the level `max (f₀ x.2) c₀`, the tree `x` itself, and the points of the orbits of the vertices
at which its three leaves start, under `X₁`, `X₂` and `X₃`, on the levels `min (fᵢ v) cᵢ`,
for levels `c₀` just below `f₀ p` and `cᵢ` just above the leaves (`treeRecord`, in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Records`). The limits of these
records are records of trees or of trees broken once, at the root or at a leaf, where the half-open
gluing charts of `RootBroken` and `LeafBroken` transfer to the records. Away from the ends the tree
slice is a one-dimensional manifold at nonzero lengths
(`IsMorseSmaleTree.exists_morseTreeSlice_fst_ne_zero_isManifold`) and an arc at length zero
(`IsMorseSmaleTree.exists_morseTreeSlice_inter_eq_image_of_fst_eq_zero`). So the closure of the
records is a compact space locally modelled on the half-line, whose endpoints are the records of
the broken trees and of the trees of lengths `±T`, and these are evenly many
(`TauCeti.even_ncard_of_forall_exists_homeomorph_Ico`).

The records of trees, their closure and its endpoints are also used in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.SignedEnds`, where the endpoints
are counted with signs: there the points of the closure which are records of trees form an open set
(`IsMorseSmaleTree.isOpen_setOf_mem_morseTreeSlice`) surrounding every point
(`IsMorseSmaleTree.eventually_mem_morseTreeSlice`), and the ends are finitely many
(`IsMorseSmaleTree.finite_endTreeRecords`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `truncTreeRecords`, `brokenTreeRecords`, `endTreeRecords`: the sets of the records of the trees of
  lengths in `[-T, T]` (`mem_truncTreeRecords_iff`), of the broken trees
  (`mem_brokenTreeRecords_iff`), and of the ends of the truncated tree slice
  (`mem_endTreeRecords_iff`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `tendsto_treeRecord`: along trees whose records tend to a point, the components of the records
  tend to those of the point.
* `IsMorseSmaleTree.closure_truncTreeRecords_subset`: the limits of records of trees of bounded
  length are records of trees or of broken trees.
* `IsMorseSmaleTree.eventually_endTreeRecords_subset_closure_and_hasHalfOpenCharts` and
  `IsMorseSmaleTree.exists_nhds_homeomorph_of_notMem_endTreeRecords`: the closure of the records is
  locally modelled on the half-line, with the ends as endpoints.
* `IsMorseSmaleTree.exists_finsum_mem_endTreeRecords_eq`: a sum over the ends splits by their kind.
* `IsMorseSmaleTree.even_ncard_ends_morseTreeSlice`: the broken trees are evenly many.
* `IsMorseSmaleTree.morseCupProduct_morseCupProduct_add_eq`: the associativity homotopy formula of
  the mod-two Morse cup product.
* `IsMorseSmaleTriple.morseCohomologyCupProduct_assoc`: the mod-two Morse cup product is
  associative on cohomology.

## References

* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (the associativity of the Morse cup
  product by counting flow trees with three leaves).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (the compactified moduli spaces of
  metric trees with three leaves and the associativity homotopy).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### Records of trees -/

section Records

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
  (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y') (c₀ c₁ c₂ c₃ : ℝ)

/-- The trees broken at the root, recorded by a point on the level `c₀` of the trajectory of `X₀`
from `p` to `a` and the rigid tree from `a`. -/
private def rootPairs (p q r s : M) : Set (M × (ℝ × M)) :=
  {w | ∃ a, manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
    w.1 ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a ∧ f₀ w.1 = c₀ ∧
    w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a q r s}

/-- The trees broken at the first leaf, recorded by the rigid tree to `b` and a point on the level
`c₁` of the trajectory of `X₁` from `b` to `q`. -/
private def firstLeafPairs (p q r s : M) : Set ((ℝ × M) × M) :=
  {w | ∃ b, manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1 ∧
    w.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s ∧
    w.2 ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q ∧ f₁ w.2 = c₁}

/-- The trees broken at the second leaf, recorded by the rigid tree to `c` and a point on the level
`c₂` of the trajectory of `X₂` from `c` to `r`. -/
private def secondLeafPairs (p q r s : M) : Set ((ℝ × M) × M) :=
  {w | ∃ c, manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₂ c = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1 ∧
    w.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q c s ∧
    w.2 ∈ hX₂.flow.unstableSet c ∩ hX₂.flow.stableSet r ∧ f₂ w.2 = c₂}

/-- The trees broken at the third leaf, recorded by the rigid tree to `d` and a point on the level
`c₃` of the trajectory of `X₃` from `d` to `s`. -/
private def thirdLeafPairs (p q r s : M) : Set ((ℝ × M) × M) :=
  {w | ∃ d, manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ d ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₃ d = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1 ∧
    w.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r d ∧
    w.2 ∈ hX₃.flow.unstableSet d ∩ hX₃.flow.stableSet s ∧ f₃ w.2 = c₃}

/-- The records of the trees broken at the root or at a leaf. -/
noncomputable def brokenTreeRecords (p q r s : M) : Set (M × (ℝ × M) × M × M × M) :=
  rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ '' rootPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₀ p q r s ∪
    firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ ''
      firstLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₁ p q r s ∪
    secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃ ''
      secondLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₂ p q r s ∪
    thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂ '' thirdLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₃ p q r s

/-- The records of the trees from `p` to `q`, `r` and `s` of lengths in `[-T, T]`. -/
noncomputable def truncTreeRecords (p q r s : M) (T : ℝ) : Set (M × (ℝ × M) × M × M × M) :=
  treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ ''
    (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {x | |x.1| ≤ T})

/-- The records of the ends of the tree slice from `p` to `q`, `r` and `s` truncated at lengths
`±T`: the records of the trees broken at the root or at a leaf, and those of the trees of length
`T` or `-T`. -/
noncomputable def endTreeRecords (p q r s : M) (T : ℝ) : Set (M × (ℝ × M) × M × M × M) :=
  brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s ∪
    (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ ''
        (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y | y.1 = T}) ∪
      treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ ''
        (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y | y.1 = -T}))

/-- **The records of broken trees.** A record of a broken tree is the record of a rigid tree and a
point, on the level `c₀` or `cᵢ`, of a trajectory between critical points of consecutive indices: a
trajectory of `X₀` from `p` to the root of the tree, or a trajectory of `Xᵢ` from the end of its
`i`-th leaf to `q`, `r` or `s`. -/
theorem mem_brokenTreeRecords_iff {p q r s : M} {u : M × (ℝ × M) × M × M × M} :
    u ∈ brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s ↔
      (∃ a y x, manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
        y ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a ∧ f₀ y = c₀ ∧
        x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a q r s ∧
        rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ (y, x) = u) ∨
      (∃ b x y, manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1 ∧
        x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s ∧
        y ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q ∧ f₁ y = c₁ ∧
        firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ (x, y) = u) ∨
      (∃ c x y, manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₂ c = manifoldMorseIndex 𝓘(ℝ, E) f₂ r + 1 ∧
        x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q c s ∧
        y ∈ hX₂.flow.unstableSet c ∩ hX₂.flow.stableSet r ∧ f₂ y = c₂ ∧
        secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃ (x, y) = u) ∨
      ∃ d x y, manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ d ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₃ d = manifoldMorseIndex 𝓘(ℝ, E) f₃ s + 1 ∧
        x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r d ∧
        y ∈ hX₃.flow.unstableSet d ∩ hX₃.flow.stableSet s ∧ f₃ y = c₃ ∧
        thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂ (x, y) = u := by
  constructor
  · rintro (((⟨⟨y, x⟩, ⟨a, h⟩, hu⟩ | ⟨⟨x, y⟩, ⟨b, h⟩, hu⟩) | ⟨⟨x, y⟩, ⟨b, h⟩, hu⟩) |
      ⟨⟨x, y⟩, ⟨b, h⟩, hu⟩) <;> grind
  · rintro (⟨a, y, x, h⟩ | ⟨b, x, y, h⟩ | ⟨b, x, y, h⟩ | ⟨b, x, y, h⟩)
    · exact .inl (.inl (.inl ⟨(y, x), ⟨a, by tauto⟩, by tauto⟩))
    · exact .inl (.inl (.inr ⟨(x, y), ⟨b, by tauto⟩, by tauto⟩))
    · exact .inl (.inr ⟨(x, y), ⟨b, by tauto⟩, by tauto⟩)
    · exact .inr ⟨(x, y), ⟨b, by tauto⟩, by tauto⟩

variable {hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃}

/-- The records of the truncated tree slice are those of the trees of lengths in `[-T, T]`. -/
theorem mem_truncTreeRecords_iff {p q r s : M} {T : ℝ} {u : M × (ℝ × M) × M × M × M} :
    u ∈ truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T ↔
      ∃ x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s,
        |x.1| ≤ T ∧ treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ x = u := by
  simp only [truncTreeRecords, mem_image, mem_inter_iff, mem_ofPred_eq, and_assoc]

/-- The records of the ends are those of broken trees and those of the trees of length `±T`. -/
theorem mem_endTreeRecords_iff {p q r s : M} {T : ℝ} {u : M × (ℝ × M) × M × M × M} :
    u ∈ endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T ↔
      u ∈ brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s ∨
        ∃ x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s,
          (x.1 = T ∨ x.1 = -T) ∧ treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ x = u := by
  simp only [endTreeRecords, mem_union, mem_image, mem_inter_iff, mem_ofPred_eq]
  grind

/-- The tree of a record of a tree of the truncated slice lies on the slice. -/
theorem snd_fst_mem_morseTreeSlice_of_mem_truncTreeRecords {p q r s : M} {T : ℝ}
    {u : M × (ℝ × M) × M × M × M}
    (hu : u ∈ truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) :
    u.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s := by
  obtain ⟨y, hy, -, rfl⟩ := mem_truncTreeRecords_iff.1 hu
  rwa [treeRecord_apply]

/-- **The components of the records of trees converge.** If a component `π` of the records is
continuous at `u`, and `ρ` reads it off from the trees, then `ρ` tends to `π u` along the trees
whose records tend to `u`. -/
theorem tendsto_treeRecord {p q r s : M} {T : ℝ} {N : Type*} [TopologicalSpace N]
    {u : M × (ℝ × M) × M × M × M} {π : M × (ℝ × M) × M × M × M → N} (hπ : ContinuousAt π u)
    {ρ : ℝ × M → N} (hρ : ∀ x, π (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ x) = ρ x) :
    Tendsto (fun v : M × (ℝ × M) × M × M × M ↦ ρ v.2.1)
      (𝓝[truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T] u) (𝓝 (π u)) := by
  refine hπ.continuousWithinAt.tendsto.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ ?_)
  obtain ⟨y, -, -, rfl⟩ := mem_truncTreeRecords_iff.1 hv
  rw [hρ, treeRecord_apply]

end Records

/-! ### The compactified truncated tree slice -/

namespace IsMorseSmaleTree

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}
  {p q r s : M} {c₀ c₁ c₂ c₃ T : ℝ}

/-- The closure of the records of the trees of lengths in `[-T, T]` is compact, as the lengths of
its points lie in `[-T, T]` too. -/
instance compactSpace_closure_truncTreeRecords :
    CompactSpace (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)) := by
  have hK : IsCompact (univ ×ˢ ((Icc (-T) T ×ˢ univ) ×ˢ univ) :
      Set (M × (ℝ × M) × M × M × M)) :=
    isCompact_univ.prod ((isCompact_Icc.prod isCompact_univ).prod isCompact_univ)
  refine isCompact_iff_compactSpace.1
    (hK.of_isClosed_subset isClosed_closure (closure_minimal (fun u hu ↦ ?_) hK.isClosed))
  obtain ⟨y, -, hyT, rfl⟩ := mem_truncTreeRecords_iff.1 hu
  rw [treeRecord_apply]
  exact ⟨mem_univ _, ⟨abs_le.1 hyT, mem_univ _⟩, mem_univ _⟩

/-- **The limits of records of trees of bounded length.** For `ind p = ind q + ind r + ind s`, the
limits of records of trees of lengths in `[-T, T]` are records of such trees or of trees broken at
the root or at a leaf. -/
theorem closure_truncTreeRecords_subset (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hc₀ : c₀ < f₀ p) (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
    (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
    (hc₂ : f₂ r < c₂) (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x)
    (hc₃ : f₃ s < c₃) (hgap₃ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c₃ < f₃ x) :
    closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ⊆
      truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T ∪
        brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  intro u hu
  obtain ⟨v, hvP, hvu⟩ := mem_closure_iff_seq_limit.1 hu
  choose x hxS hxT hxv using fun n ↦ mem_truncTreeRecords_iff.1 (hvP n)
  obtain rfl : (fun n ↦ treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ (x n)) = v := funext hxv
  simp only [treeRecord_apply] at hvu
  set y := u.2.1
  have hx : Tendsto x atTop (𝓝 y) := ((continuous_fst.comp continuous_snd).tendsto u).comp hvu
  have hx' n := mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' (hxS n)
  have hyT : |y.1| ≤ T := (isClosed_le (continuous_abs.comp continuous_fst)
    continuous_const).mem_of_tendsto hx (.of_forall hxT)
  have hyS : y ∈ closure (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :=
    mem_closure_of_tendsto hx (.of_forall hxS)
  have hq₀ : Tendsto (fun n ↦ (x n).2) atTop (𝓝 y.2) := (continuous_snd.tendsto y).comp hx
  have h₀u : Tendsto (fun n ↦ hX₀.upperLevelPoint c₀ (x n).2) atTop (𝓝 u.1) :=
    (continuous_fst.tendsto u).comp hvu
  have h₁u : Tendsto (fun n ↦ hX₁.lowerLevelPoint c₁ (morseTreeFirstLeafStart hY (x n))) atTop
      (𝓝 u.2.2.1) :=
    (((continuous_fst.comp continuous_snd).comp continuous_snd).tendsto u).comp hvu
  have h₂u : Tendsto (fun n ↦ hX₂.lowerLevelPoint c₂ (morseTreeSecondLeafStart hY hY' (x n))) atTop
      (𝓝 u.2.2.2.1) :=
    ((((continuous_fst.comp continuous_snd).comp continuous_snd).comp continuous_snd).tendsto
      u).comp hvu
  have h₃u : Tendsto (fun n ↦ hX₃.lowerLevelPoint c₃ (morseTreeThirdLeafStart hY' (x n))) atTop
      (𝓝 u.2.2.2.2) :=
    ((((continuous_snd.comp continuous_snd).comp continuous_snd).comp continuous_snd).tendsto
      u).comp hvu
  -- Where the limit lies on the unstable or stable manifolds, its records are the limits.
  have hq₁ := ((continuous_morseTreeFirstLeafStart hY).tendsto y).comp hx
  have hq₂ := ((continuous_morseTreeSecondLeafStart hY hY').tendsto y).comp hx
  have hq₃ := ((continuous_morseTreeThirdLeafStart hY').tendsto y).comp hx
  have hup := hX₀.upperLevelPoint_eq_of_tendsto hc₀ (.of_forall fun n ↦ (hx' n).1) hq₀ h₀u
  have hlow₁ := hX₁.lowerLevelPoint_eq_of_tendsto hf₁ hc₁ (.of_forall fun n ↦ (hx' n).2.1) hq₁ h₁u
  have hlow₂ := hX₂.lowerLevelPoint_eq_of_tendsto hf₂ hc₂ (.of_forall fun n ↦ (hx' n).2.2.1) hq₂ h₂u
  have hlow₃ := hX₃.lowerLevelPoint_eq_of_tendsto hf₃ hc₃ (.of_forall fun n ↦ (hx' n).2.2.2) hq₃ h₃u
  rcases h.closure_morseTreeSlice_subset h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hyS with
    ((((hy | hy) | hy) | hy) | hy)
  · obtain ⟨hyp, hyq, hyr, hys⟩ := mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy
    refine Or.inl (mem_truncTreeRecords_iff.2 ⟨y, hy, hyT, ?_⟩)
    rw [treeRecord_apply, hup hyp, hlow₁ hyq, hlow₂ hyr, hlow₃ hys]
  · -- Breaking at the root, at a critical point `a` below the level `c₀`.
    obtain ⟨a, ⟨hpa, z, hz⟩, hya⟩ := mem_iUnion₂.1 hy
    obtain ⟨hya', hyq, hyr, hys⟩ :=
      mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hya
    obtain ⟨-, hac⟩ := hX₀.ne_and_apply_lt_of_manifoldMorseIndex_eq_add_one hgap₀ hpa.symm hz
    obtain ⟨hw, hwc⟩ := h₀.mem_of_tendsto_upperLevelPoint_of_mem_unstableSet hf₀ hpa.symm hya'
      hac hc₀ (fun n ↦ (hx' n).1) hq₀ h₀u
    refine Or.inr (Or.inl (Or.inl (Or.inl ⟨(u.1, y), ⟨a, hpa.symm, by omega, hw, hwc, hya⟩, ?_⟩)))
    rw [rootRecord_apply, hlow₁ hyq, hlow₂ hyr, hlow₃ hys]
  · -- Breaking at the first leaf, at a critical point `b` above the level `c₁`.
    obtain ⟨b, ⟨hbq, z, hz⟩, hyb⟩ := mem_iUnion₂.1 hy
    obtain ⟨hyp, hyb', hyr, hys⟩ :=
      mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hyb
    obtain ⟨hw, hwc⟩ := h₁.mem_of_tendsto_lowerLevelPoint_of_mem_stableSet hf₁ hbq hyb' hc₁
      (hX₁.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap₁ hbq hz).2 (fun n ↦ (hx' n).2.1)
      hq₁ h₁u
    refine Or.inr (Or.inl (Or.inl (Or.inr ⟨(y, u.2.2.1), ⟨b, by omega, hbq, hyb, hw, hwc⟩, ?_⟩)))
    rw [firstLeafRecord_apply, hup hyp, hlow₂ hyr, hlow₃ hys]
  · -- Breaking at the second leaf, at a critical point `c` above the level `c₂`.
    obtain ⟨c, ⟨hcr, z, hz⟩, hyc⟩ := mem_iUnion₂.1 hy
    obtain ⟨hyp, hyq, hyc', hys⟩ :=
      mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hyc
    obtain ⟨hw, hwc⟩ := h₂.mem_of_tendsto_lowerLevelPoint_of_mem_stableSet hf₂ hcr hyc' hc₂
      (hX₂.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap₂ hcr hz).2
      (fun n ↦ (hx' n).2.2.1) hq₂ h₂u
    refine Or.inr (Or.inl (Or.inr ⟨(y, u.2.2.2.1), ⟨c, by omega, hcr, hyc, hw, hwc⟩, ?_⟩))
    rw [secondLeafRecord_apply, hup hyp, hlow₁ hyq, hlow₃ hys]
  · -- Breaking at the third leaf, at a critical point `d` above the level `c₃`.
    obtain ⟨d, ⟨hds, z, hz⟩, hyd⟩ := mem_iUnion₂.1 hy
    obtain ⟨hyp, hyq, hyr, hyd'⟩ :=
      mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hyd
    obtain ⟨hw, hwc⟩ := h₃.mem_of_tendsto_lowerLevelPoint_of_mem_stableSet hf₃ hds hyd' hc₃
      (hX₃.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap₃ hds hz).2
      (fun n ↦ (hx' n).2.2.2) hq₃ h₃u
    refine Or.inr (Or.inr ⟨(y, u.2.2.2.2), ⟨d, by omega, hds, hyd, hw, hwc⟩, ?_⟩)
    rw [thirdLeafRecord_apply, hup hyp, hlow₁ hyq, hlow₂ hyr]

section BrokenCount

variable (hX₀ hX₁ hX₂ hX₃ hY hY') (p : criticalPoints 𝓘(ℝ, E) f₀)
  (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
  (s : criticalPoints 𝓘(ℝ, E) f₃)

/-- Moving the point of the broken trajectory of a tree broken at the root to the level `c₀`. -/
private theorem bijOn_rootPairs (hc₀ : c₀ < f₀ p)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀) :
    BijOn (fun x : criticalPoints 𝓘(ℝ, E) f₀ × M × (ℝ × M) ↦ (hX₀.levelPoint c₀ x.2.1, x.2.2))
      (morseRootBrokenTreeSet f₁ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₀ p q r s)
      (rootPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₀ p q r s) := by
  rw [rootPairs]
  convert hX₀.bijOn_levelPoint_morseTrajectorySlice_source
    (fun a ↦ manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (fun a y ↦ y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a q r s) hc₀ hgap₀ using 1
  ext; rw [mem_morseRootBrokenTreeSet]; rfl

/-- Moving the point of the broken trajectory of a tree broken at the first leaf to the level
`c₁`. -/
private theorem bijOn_firstLeafPairs (hc₁ : f₁ q < c₁)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x) :
    BijOn (fun x : criticalPoints 𝓘(ℝ, E) f₁ × (ℝ × M) × M ↦ (x.2.1, hX₁.levelPoint c₁ x.2.2))
      (morseFirstLeafBrokenTreeSet f₀ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₁ p q r s)
      (firstLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₁ p q r s) := by
  rw [firstLeafPairs]
  convert hX₁.bijOn_levelPoint_morseTrajectorySlice_target
    (fun b ↦ manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (fun b y ↦ y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s) hc₁ hgap₁ using 1
  ext; rw [mem_morseFirstLeafBrokenTreeSet]; rfl

/-- Moving the point of the broken trajectory of a tree broken at the second leaf to the level
`c₂`. -/
private theorem bijOn_secondLeafPairs (hc₂ : f₂ r < c₂)
    (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x) :
    BijOn (fun x : criticalPoints 𝓘(ℝ, E) f₂ × (ℝ × M) × M ↦ (x.2.1, hX₂.levelPoint c₂ x.2.2))
      (morseSecondLeafBrokenTreeSet f₀ f₁ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₂ p q r s)
      (secondLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₂ p q r s) := by
  rw [secondLeafPairs]
  convert hX₂.bijOn_levelPoint_morseTrajectorySlice_target
    (fun c ↦ manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (fun c y ↦ y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q c s) hc₂ hgap₂ using 1
  ext; rw [mem_morseSecondLeafBrokenTreeSet]; rfl

/-- Moving the point of the broken trajectory of a tree broken at the third leaf to the level
`c₃`. -/
private theorem bijOn_thirdLeafPairs (hc₃ : f₃ s < c₃)
    (hgap₃ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c₃ < f₃ x) :
    BijOn (fun x : criticalPoints 𝓘(ℝ, E) f₃ × (ℝ × M) × M ↦ (x.2.1, hX₃.levelPoint c₃ x.2.2))
      (morseThirdLeafBrokenTreeSet f₀ f₁ f₂ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₃ p q r s)
      (thirdLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₃ p q r s) := by
  rw [thirdLeafPairs]
  convert hX₃.bijOn_levelPoint_morseTrajectorySlice_target
    (fun d ↦ manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ d)
    (fun d y ↦ y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r d) hc₃ hgap₃ using 1
  ext; rw [mem_morseThirdLeafBrokenTreeSet]; rfl

end BrokenCount

section Endpoints

/-- **Trees broken at the root are endpoints of the compactified truncated tree slice.** -/
private theorem exists_homeomorph_Ico_of_mem_rootPairs (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hc₀ : c₀ < f₀ p) (hc₁ : f₁ q < c₁)
    (hc₂ : f₂ r < c₂) (hc₃ : f₃ s < c₃)
    (hfin : (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) \
      truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T).Finite)
    {w : M × (ℝ × M)}
    (hw : w ∈ rootPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₀ p q r s) (hT : |w.2.1| < T) :
    ∃ hb : rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ w ∈
        closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      ∃ N ∈ 𝓝 (⟨_, hb⟩ : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)),
        ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ :
            closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)) = ⟨_, hb⟩ := by
  have hcont₀ : Continuous f₀ := hX₀.mdifferentiable.continuous
  obtain ⟨a₁, x⟩ := w
  obtain ⟨a, hpa, haqrs, ha₁, ha₁c, hx⟩ := hw
  dsimp only at ha₁ ha₁c hx hT
  obtain ⟨hxa, hxq, hxr, hxs⟩ := mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx
  obtain ⟨-, hL₁, hL₂, hL₃⟩ := continuousOn_treeRecord_components hX₀ hX₁ hX₂ hX₃ hY hY' hf₁ hf₂ hf₃
    hc₀ hc₁ hc₂ hc₃
  -- Near `x`, the root vertices lie below the level `c₀`, and the lengths in `(-T, T)`.
  have hxc : f₀ x.2 < c₀ := (Flow.le_of_mem_unstableSet_of_antitone hxa hcont₀.continuousAt
    (hX₀.antitone_flow x.2)).trans_lt (ha₁c ▸ (hX₀.mem_Ioo_of_mem_unstableSet_inter_stableSet
      (by rintro rfl; omega) ha₁).1)
  have hev : ∀ᶠ y in 𝓝 x, f₀ y.2 < c₀ ∧ |y.1| < T :=
    ((hcont₀.comp continuous_snd).tendsto x |>.eventually (gt_mem_nhds hxc)).and
      ((continuous_abs.comp continuous_fst).tendsto x |>.eventually (gt_mem_nhds hT))
  -- The pairs of the chart, which all carry leaves to `q`, `r` and `s`.
  have hR : ∀ v ∈ insert (a₁, x) {v : M × (ℝ × M) |
      v.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧ f₀ v.1 = f₀ a₁ ∧
        ∃ t, hX₀.flow t v.1 = v.2.2},
      morseTreeFirstLeafStart hY v.2 ∈ hX₁.flow.stableSet q ∧
        morseTreeSecondLeafStart hY hY' v.2 ∈ hX₂.flow.stableSet r ∧
        morseTreeThirdLeafStart hY' v.2 ∈ hX₃.flow.stableSet s := fun v hv ↦ hv.elim
    (fun hv ↦ hv ▸ ⟨hxq, hxr, hxs⟩) fun hv ↦
      (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hv.1).2
  obtain ⟨N, δ, hδ, e, he, hNR, hN⟩ := h.exists_homeomorph_Ico_of_root h₀ hf₀ hpa haqrs ha₁ hx
  refine exists_homeomorph_Ico_closure_image_of_homeomorph_Ico_prod hfin
    (rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃) (fun u ↦ (u.1, u.2.1))
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    (fun _ _ ↦ by simp only [treeRecord_apply])
    ((continuousOn_fst.prodMk (continuousOn_snd.prodMk
      ((hL₁.comp continuousOn_snd fun v hv ↦ (hR v hv).1).prodMk
        ((hL₂.comp continuousOn_snd fun v hv ↦ (hR v hv).2.1).prodMk
          (hL₃.comp continuousOn_snd fun v hv ↦ (hR v hv).2.2))))).congr
            fun _ _ ↦ rootRecord_apply ..)
    (fun _ _ ↦ by simp only [rootRecord_apply]) ?_ ?_ hδ e he hNR hN
  · filter_upwards [(continuous_snd.tendsto (a₁, x)).eventually hev] with v ⟨hvc, hvT⟩ hvR hva
    obtain ⟨hvS, hv₁, t, ht⟩ := hvR.resolve_left hva
    refine ⟨⟨hvS, hvT.le⟩, ?_⟩
    rw [rootRecord_apply, treeRecord_apply, hX₀.upperLevelPoint_eq_of_flow_eq
      (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hvS).1 hc₀ hvc
      (hv₁.trans ha₁c) ht]
  · filter_upwards [hev] with y hy hyQ
    obtain ⟨hyc, -⟩ := hy
    obtain ⟨hyS, -⟩ := hyQ
    have hyp := (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hyS).1
    rw [treeRecord_apply]
    refine ⟨Or.inr ⟨hyS, ?_, hX₀.exists_flow_upperLevelPoint_eq c₀ y.2⟩, rootRecord_apply ..⟩
    exact (hX₀.apply_upperLevelPoint_of_mem_unstableSet hyp hc₀ hyc).trans ha₁c.symm

/-- **Trees broken at a leaf are endpoints** of the compactified truncated tree slice: the argument
common to the three leaves. The leaf is given by its pseudo-gradient `Z`, the vertex `V` at which it
starts, equal to `Vn` at lengths `≤ 0` and to `Vp` at lengths `≥ 0`, and the insertion `ins` of a
point of `M` into a record as the component `get` of the leaf, continuous where the other vertices
lie in `D`; the charts are the half-open gluing charts at the broken tree `(a₁, x)` for either sign
of its length. -/
private theorem exists_homeomorph_Ico_of_leaf
    (hfin : (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) \
      truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T).Finite)
    {φ : M → ℝ} {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hZ : IsAdaptedPseudoGradient φ Z}
    {V Vn Vp : ℝ × M → M} (hV : Continuous V) (hVn : ∀ {y : ℝ × M}, y.1 ≤ 0 → V y = Vn y)
    (hVp : ∀ {y : ℝ × M}, 0 ≤ y.1 → V y = Vp y) {b b' : M} {c : ℝ} (hbc : φ b < c) (hcb' : c < φ b')
    (hVS : ∀ y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s, V y ∈ hZ.flow.stableSet b)
    {D : Set (ℝ × M)} (hSD : hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ⊆ D)
    (ins : M → ℝ × M → M × (ℝ × M) × M × M × M) {get : M × (ℝ × M) × M × M × M → M}
    (hget : Continuous get) (hgetins : ∀ m y, get (ins m y) = m) (hinsy : ∀ m y, (ins m y).2.1 = y)
    (hρ : ∀ y, treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ y = ins (hZ.lowerLevelPoint c (V y)) y)
    (hins : ContinuousOn (fun w : M × (ℝ × M) ↦ ins w.1 w.2) {w | w.2 ∈ D}) {a₁ : M}
    {x : ℝ × M} (hxD : x ∈ D) (hVx : V x ∈ hZ.flow.stableSet b') (ha₁ : φ a₁ = c)
    (hT : |x.1| < T) (hx₀ : x.1 ≠ 0)
    (hn : x.1 < 0 → ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧ φ w.1 = φ a₁ ∧
        ∃ t, hZ.flow t w.1 = Vn w.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧ φ w.1 = φ a₁ ∧
        ∃ t, hZ.flow t w.1 = Vn w.2}] (a₁, x))
    (hp : 0 < x.1 → ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, x) ∧
      N ⊆ insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧ φ w.1 = φ a₁ ∧
        ∃ t, hZ.flow t w.1 = Vp w.2} ∧
      N ∈ 𝓝[insert (a₁, x) {w | w.2 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∧ φ w.1 = φ a₁ ∧
        ∃ t, hZ.flow t w.1 = Vp w.2}] (a₁, x)) :
    ∃ hb : ins a₁ x ∈ closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      ∃ N ∈ 𝓝 (⟨_, hb⟩ : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)),
        ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ :
            closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)) = ⟨_, hb⟩ := by
  set S := hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s
  have hQ : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ S ∩ {x | |x.1| ≤ T} :=
    ((continuous_abs.comp continuous_fst).tendsto x |>.eventually (gt_mem_nhds hT)).mono
      fun y hy hyS ↦ ⟨hyS, hy.le⟩
  have key := fun V' : ℝ × M → M ↦ exists_homeomorph_Ico_closure_image_of_lowerLevelPoint
    (hZ := hZ) (S := S) hfin inter_subset_left hSD hV hbc hcb' hVS ins get hget
    (proj := fun u ↦ u.2.1) (by fun_prop) hgetins hinsy hρ hins hxD hVx ha₁ hQ (V' := V')
  rcases hx₀.lt_or_gt with hneg | hpos
  · exact key Vn (((continuous_fst.tendsto x).eventually (eventually_lt_nhds hneg)).mono
      fun _ hy ↦ (hVn hy.le).symm) (hn hneg)
  · exact key Vp (((continuous_fst.tendsto x).eventually (eventually_gt_nhds hpos)).mono
      fun _ hy ↦ (hVp hy.le).symm) (hp hpos)

/-- **Trees broken at the first leaf are endpoints** of the compactified truncated tree slice. -/
private theorem exists_homeomorph_Ico_of_mem_firstLeafPairs
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hc₀ : c₀ < f₀ p) (hc₁ : f₁ q < c₁) (hc₂ : f₂ r < c₂)
    (hc₃ : f₃ s < c₃) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
    (hfin : (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) \
      truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T).Finite)
    {w : (ℝ × M) × M} (hw : w ∈ firstLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₁ p q r s)
    (hT : |w.1.1| < T) :
    ∃ hb : firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ w ∈
        closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      ∃ N ∈ 𝓝 (⟨_, hb⟩ : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)),
        ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ :
            closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)) = ⟨_, hb⟩ := by
  obtain ⟨x, a₁⟩ := w
  obtain ⟨b, hrig, hb, hx, ha₁, ha₁c⟩ := hw
  obtain ⟨hU, -, hL₂, hL₃⟩ := continuousOn_treeRecord_components hX₀ hX₁ hX₂ hX₃ hY hY' hf₁ hf₂ hf₃
    hc₀ hc₁ hc₂ hc₃
  -- The other vertices lie on `W^u(p)` and on the stable manifolds of the other leaves.
  set D : Set (ℝ × M) := {y | y.2 ∈ hX₀.flow.unstableSet p ∧
    morseTreeSecondLeafStart hY hY' y ∈ hX₂.flow.stableSet r ∧
      morseTreeThirdLeafStart hY' y ∈ hX₃.flow.stableSet s}
  have hSD {b : M} (y : ℝ × M) (hy : y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p b r s) : y ∈ D :=
    have hy := mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy
    ⟨hy.1, hy.2.2.1, hy.2.2.2⟩
  have hs : ContinuousOn (Prod.snd : M × (ℝ × M) → ℝ × M) {w | w.2 ∈ D} := continuousOn_snd
  exact exists_homeomorph_Ico_of_leaf hfin (continuous_morseTreeFirstLeafStart hY)
    (morseTreeFirstLeafStart_of_nonpos hY) (morseTreeFirstLeafStart_of_nonneg hY) hc₁
    (hX₁.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap₁ hb ha₁).2
    (fun y hy ↦ (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy).2.1)
    (fun y ↦ hSD y)
    (fun m y ↦ firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ (y, m)) (get := fun u ↦ u.2.2.1)
    (by fun_prop) (fun _ _ ↦ by simp only [firstLeafRecord_apply])
    (fun _ _ ↦ by simp only [firstLeafRecord_apply])
    (fun _ ↦ by simp only [treeRecord_apply, firstLeafRecord_apply])
    (((hU.comp hs fun _ hw ↦ hw.1).prodMk (hs.prodMk (continuousOn_fst.prodMk
      ((hL₂.comp hs fun _ hw ↦ hw.2.1).prodMk (hL₃.comp hs fun _ hw ↦ hw.2.2))))).congr
        fun _ _ ↦ firstLeafRecord_apply ..)
    (hSD x hx) (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx).2.1 ha₁c hT
    (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hrig.le hx)
    (h.exists_homeomorph_Ico_of_firstLeaf_of_neg h₁ hf₀ hf₁ hrig hb ha₁ hx)
    (h.exists_homeomorph_Ico_of_firstLeaf_of_pos h₁ hf₀ hf₁ hrig hb ha₁ hx)

/-- **Trees broken at the second leaf are endpoints** of the compactified truncated tree slice. -/
private theorem exists_homeomorph_Ico_of_mem_secondLeafPairs
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (h₂ : hX₂.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hc₀ : c₀ < f₀ p) (hc₁ : f₁ q < c₁) (hc₂ : f₂ r < c₂)
    (hc₃ : f₃ s < c₃) (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x)
    (hfin : (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) \
      truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T).Finite)
    {w : (ℝ × M) × M} (hw : w ∈ secondLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₂ p q r s)
    (hT : |w.1.1| < T) :
    ∃ hb : secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃ w ∈
        closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      ∃ N ∈ 𝓝 (⟨_, hb⟩ : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)),
        ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ :
            closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)) = ⟨_, hb⟩ := by
  obtain ⟨x, a₁⟩ := w
  obtain ⟨b, hrig, hb, hx, ha₁, ha₁c⟩ := hw
  obtain ⟨hU, hL₁, -, hL₃⟩ := continuousOn_treeRecord_components hX₀ hX₁ hX₂ hX₃ hY hY' hf₁ hf₂ hf₃
    hc₀ hc₁ hc₂ hc₃
  -- The other vertices lie on `W^u(p)` and on the stable manifolds of the other leaves.
  set D : Set (ℝ × M) := {y | y.2 ∈ hX₀.flow.unstableSet p ∧
    morseTreeFirstLeafStart hY y ∈ hX₁.flow.stableSet q ∧
      morseTreeThirdLeafStart hY' y ∈ hX₃.flow.stableSet s}
  have hSD {b : M} (y : ℝ × M) (hy : y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q b s) : y ∈ D :=
    have hy := mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy
    ⟨hy.1, hy.2.1, hy.2.2.2⟩
  have hs : ContinuousOn (Prod.snd : M × (ℝ × M) → ℝ × M) {w | w.2 ∈ D} := continuousOn_snd
  exact exists_homeomorph_Ico_of_leaf hfin (continuous_morseTreeSecondLeafStart hY hY')
    (morseTreeSecondLeafStart_of_nonpos hY hY') (morseTreeSecondLeafStart_of_nonneg hY hY') hc₂
    (hX₂.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap₂ hb ha₁).2
    (fun y hy ↦ (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy).2.2.1)
    (fun y ↦ hSD y)
    (fun m y ↦ secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃ (y, m)) (get := fun u ↦ u.2.2.2.1)
    (by fun_prop) (fun _ _ ↦ by simp only [secondLeafRecord_apply])
    (fun _ _ ↦ by simp only [secondLeafRecord_apply])
    (fun _ ↦ by simp only [treeRecord_apply, secondLeafRecord_apply])
    (((hU.comp hs fun _ hw ↦ hw.1).prodMk (hs.prodMk ((hL₁.comp hs fun _ hw ↦ hw.2.1).prodMk
      (continuousOn_fst.prodMk (hL₃.comp hs fun _ hw ↦ hw.2.2))))).congr
        fun _ _ ↦ secondLeafRecord_apply ..)
    (hSD x hx) (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx).2.2.1 ha₁c hT
    (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hrig.le hx)
    (h.exists_homeomorph_Ico_of_secondLeaf_of_neg h₂ hf₀ hf₂ hrig hb ha₁ hx)
    (h.exists_homeomorph_Ico_of_secondLeaf_of_pos h₂ hf₀ hf₂ hrig hb ha₁ hx)

/-- **Trees broken at the third leaf are endpoints** of the compactified truncated tree slice. -/
private theorem exists_homeomorph_Ico_of_mem_thirdLeafPairs
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (h₃ : hX₃.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hc₀ : c₀ < f₀ p) (hc₁ : f₁ q < c₁) (hc₂ : f₂ r < c₂)
    (hc₃ : f₃ s < c₃) (hgap₃ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c₃ < f₃ x)
    (hfin : (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) \
      truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T).Finite)
    {w : (ℝ × M) × M} (hw : w ∈ thirdLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₃ p q r s)
    (hT : |w.1.1| < T) :
    ∃ hb : thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂ w ∈
        closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      ∃ N ∈ 𝓝 (⟨_, hb⟩ : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)),
        ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ :
            closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)) = ⟨_, hb⟩ := by
  obtain ⟨x, a₁⟩ := w
  obtain ⟨b, hrig, hb, hx, ha₁, ha₁c⟩ := hw
  obtain ⟨hU, hL₁, hL₂, -⟩ := continuousOn_treeRecord_components hX₀ hX₁ hX₂ hX₃ hY hY' hf₁ hf₂ hf₃
    hc₀ hc₁ hc₂ hc₃
  -- The other vertices lie on `W^u(p)` and on the stable manifolds of the other leaves.
  set D : Set (ℝ × M) := {y | y.2 ∈ hX₀.flow.unstableSet p ∧
    morseTreeFirstLeafStart hY y ∈ hX₁.flow.stableSet q ∧
      morseTreeSecondLeafStart hY hY' y ∈ hX₂.flow.stableSet r}
  have hSD {b : M} (y : ℝ × M) (hy : y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r b) : y ∈ D :=
    have hy := mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy
    ⟨hy.1, hy.2.1, hy.2.2.1⟩
  have hs : ContinuousOn (Prod.snd : M × (ℝ × M) → ℝ × M) {w | w.2 ∈ D} := continuousOn_snd
  exact exists_homeomorph_Ico_of_leaf hfin (continuous_morseTreeThirdLeafStart hY')
    (morseTreeThirdLeafStart_of_nonpos hY') (morseTreeThirdLeafStart_of_nonneg hY') hc₃
    (hX₃.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap₃ hb ha₁).2
    (fun y hy ↦ (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy).2.2.2)
    (fun y ↦ hSD y)
    (fun m y ↦ thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂ (y, m)) (get := fun u ↦ u.2.2.2.2)
    (by fun_prop) (fun _ _ ↦ by simp only [thirdLeafRecord_apply])
    (fun _ _ ↦ by simp only [thirdLeafRecord_apply])
    (fun _ ↦ by simp only [treeRecord_apply, thirdLeafRecord_apply])
    (((hU.comp hs fun _ hw ↦ hw.1).prodMk (hs.prodMk ((hL₁.comp hs fun _ hw ↦ hw.2.1).prodMk
      ((hL₂.comp hs fun _ hw ↦ hw.2.2).prodMk continuousOn_fst)))).congr
        fun _ _ ↦ thirdLeafRecord_apply ..)
    (hSD x hx) (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hx).2.2.2 ha₁c hT
    (h.fst_ne_zero_of_mem_morseTreeSlice hf₀ hrig.le hx)
    (h.exists_homeomorph_Ico_of_thirdLeaf_of_neg h₃ hf₀ hf₃ hrig hb ha₁ hx)
    (h.exists_homeomorph_Ico_of_thirdLeaf_of_pos h₃ hf₀ hf₃ hrig hb ha₁ hx)

variable (hX₀ hX₁ hX₂ hX₃ hY hY' p q r s c₀ c₁ c₂ c₃) in
/-- The record of a tree has its four vertices on the unstable and stable manifolds of `p`, `q`,
`r` and `s`, while each kind of broken tree misses exactly one of them, in order. -/
private theorem mem_of_mem_brokenTreeRecords (u : M × (ℝ × M) × M × M × M) :
    (u ∈ rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ '' rootPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₀ p q r s →
      u.2.1.2 ∉ hX₀.flow.unstableSet p) ∧
    (u ∈ firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ ''
        firstLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₁ p q r s →
      u.2.1.2 ∈ hX₀.flow.unstableSet p ∧ morseTreeFirstLeafStart hY u.2.1 ∉ hX₁.flow.stableSet q) ∧
    (u ∈ secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃ ''
        secondLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₂ p q r s →
      u.2.1.2 ∈ hX₀.flow.unstableSet p ∧ morseTreeFirstLeafStart hY u.2.1 ∈ hX₁.flow.stableSet q ∧
        morseTreeSecondLeafStart hY hY' u.2.1 ∉ hX₂.flow.stableSet r) ∧
    (u ∈ thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂ ''
        thirdLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₃ p q r s →
      u.2.1.2 ∈ hX₀.flow.unstableSet p ∧ morseTreeFirstLeafStart hY u.2.1 ∈ hX₁.flow.stableSet q ∧
        morseTreeSecondLeafStart hY hY' u.2.1 ∈ hX₂.flow.stableSet r ∧
        morseTreeThirdLeafStart hY' u.2.1 ∉ hX₃.flow.stableSet s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨w, ⟨a, hpa, -, -, -, hw⟩, rfl⟩ hp
    rw [rootRecord_apply] at hp
    exact (Flow.disjoint_unstableSet (by rintro rfl; omega)).notMem_of_mem_left hp
      (mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hw).1
  · rintro ⟨w, ⟨b, -, hbq, hw, -⟩, rfl⟩
    obtain ⟨hp, hb, -⟩ := mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hw
    rw [firstLeafRecord_apply]
    exact ⟨hp, (Flow.disjoint_stableSet (by rintro rfl; omega)).notMem_of_mem_left hb⟩
  · rintro ⟨w, ⟨c, -, hcr, hw, -⟩, rfl⟩
    obtain ⟨hp, hq, hc, -⟩ := mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hw
    rw [secondLeafRecord_apply]
    exact ⟨hp, hq, (Flow.disjoint_stableSet (by rintro rfl; omega)).notMem_of_mem_left hc⟩
  · rintro ⟨w, ⟨d, -, hds, hw, -⟩, rfl⟩
    obtain ⟨hp, hq, hr, hd⟩ := mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hw
    rw [thirdLeafRecord_apply]
    exact ⟨hp, hq, hr, (Flow.disjoint_stableSet (by rintro rfl; omega)).notMem_of_mem_left hd⟩

/-- **The truncated tree slice is one-dimensional at the trees of length in `(-T, T)`.** For
`ind p = ind q + ind r + ind s`, the record of a tree of length in `(-T, T)` has a neighbourhood in
the closure of the records homeomorphic to an open subset of `ℝ`, when these records are open in
it. -/
private theorem exists_nhds_homeomorph_of_abs_lt (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hc₀ : c₀ < f₀ p) (hc₁ : f₁ q < c₁) (hc₂ : f₂ r < c₂)
    (hc₃ : f₃ s < c₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hP : IsOpen ((↑) ⁻¹' (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ ''
        (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y | |y.1| < T})) :
      Set (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))))
    {y : ℝ × M} (hy : y ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y | |y.1| < T}) :
    ∃ N ∈ 𝓝 (⟨treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ y,
        subset_closure (mem_image_of_mem _ ⟨hy.1, show |y.1| ≤ T from le_of_lt hy.2⟩)⟩ :
        closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)),
      ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  set S := hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s
  have hρ := continuousOn_treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' hf₁ hf₂ hf₃ hc₀ hc₁ hc₂ hc₃
  have hB : treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ '' (S ∩ {y | |y.1| < T}) ⊆
      closure (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ '' (S ∩ {y | |y.1| ≤ T})) :=
    (image_mono (inter_subset_inter_right _ fun z hz ↦ by
      rw [mem_ofPred_eq] at hz ⊢
      exact hz.le)).trans subset_closure
  have key := fun (A : Set (ℝ × M)) (hA : A ∈ 𝓝[S] y) (hAS : A ⊆ S) (V : Set ℝ) (hV : IsOpen V)
      (e : V ≃ₜ A) ↦ exists_nhds_homeomorph_of_leftInvOn_of_mem_nhdsWithin
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const)
    (continuous_fst.comp continuous_snd).continuousOn
    (fun _ _ ↦ by simp only [comp_apply, treeRecord_apply]) (hρ.mono inter_subset_left) hB hP hy hA
    hAS hV e
  by_cases hy₀ : y.1 = 0
  · -- Near a tree of length zero the tree slice is an arc parametrized by the length.
    obtain ⟨U, hUo, hyU, ε, -, γ, hγ, -, heq⟩ :=
      h.exists_morseTreeSlice_inter_eq_image_of_fst_eq_zero hf₀ hind hy.1 hy₀
    let G : Ioo (-ε) ε → ℝ × M := fun t ↦ ((t : ℝ), γ t)
    have hG : Continuous G := continuous_subtypeVal.prodMk
      (hγ.comp_continuous continuous_subtypeVal fun t ↦ t.property)
    have hGe : IsEmbedding G := IsEmbedding.of_comp hG continuous_fst IsEmbedding.subtypeVal
    have hrange : range G = S ∩ U := by
      rw [heq]
      ext z
      simp [G]
    exact key (S ∩ U) (inter_mem_nhdsWithin S (hUo.mem_nhds hyU)) inter_subset_left _ isOpen_Ioo
      (hGe.toHomeomorph.trans (Homeomorph.setCongr hrange))
  · -- Away from length zero the tree slice is a one-dimensional manifold.
    obtain ⟨L, hL, C, -, -⟩ := h.exists_morseTreeSlice_fst_ne_zero_isManifold hf₀ ⟨y, hy.1, hy₀⟩
    let _ := C
    obtain ⟨A, hA, hAS, V, hV, ⟨e⟩⟩ :=
      exists_mem_nhdsWithin_homeomorph_of_chartedSpace (L := L) (S := {x ∈ S | x.1 ≠ 0})
        (by omega) ⟨hy.1, hy₀⟩
    -- Near `y`, the tree slice consists of trees of nonzero length.
    have hnhds : 𝓝[{x ∈ S | x.1 ≠ 0}] y = 𝓝[S] y := nhdsWithin_inter_of_mem'
      (mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds hy₀))
    exact key A (hnhds ▸ hA) (hAS.trans (sep_subset _ _)) V hV e

end Endpoints

/-! ### Counting the ends -/

section Counting

variable (hX₀ hX₁ hX₂ hX₃ hY hY') (p : criticalPoints 𝓘(ℝ, E) f₀)
  (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
  (s : criticalPoints 𝓘(ℝ, E) f₃) (hc₀ : c₀ < f₀ p)
  (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
  (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
  (hc₂ : f₂ r < c₂) (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x)
  (hc₃ : f₃ s < c₃) (hgap₃ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c₃ < f₃ x)
include hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃

/-- **The broken records correspond to the broken trees.** Moving the point of the broken trajectory
to the level `c₀` or `cᵢ` and completing it to a record is a bijection from the trees broken at the
root, respectively at each leaf, onto their records. -/
private theorem bijOn_brokenRecords :
    BijOn (fun x ↦ rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ (hX₀.levelPoint c₀ x.2.1, x.2.2))
        (morseRootBrokenTreeSet f₁ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₀ p q r s)
        (rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ ''
          rootPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₀ p q r s) ∧
      BijOn (fun x ↦ firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ (x.2.1, hX₁.levelPoint c₁ x.2.2))
        (morseFirstLeafBrokenTreeSet f₀ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₁ p q r s)
        (firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ ''
          firstLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₁ p q r s) ∧
      BijOn (fun x ↦ secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃ (x.2.1, hX₂.levelPoint c₂ x.2.2))
        (morseSecondLeafBrokenTreeSet f₀ f₁ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₂ p q r s)
        (secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃ ''
          secondLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₂ p q r s) ∧
      BijOn (fun x ↦ thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂ (x.2.1, hX₃.levelPoint c₃ x.2.2))
        (morseThirdLeafBrokenTreeSet f₀ f₁ f₂ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₃ p q r s)
        (thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂ ''
          thirdLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₃ p q r s) := by
  exact ⟨(rootRecord_injective hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃).injOn.bijOn_image.comp
      (bijOn_rootPairs hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀),
    (firstLeafRecord_injective hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃).injOn.bijOn_image.comp
      (bijOn_firstLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₁ hgap₁),
    (secondLeafRecord_injective hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃).injOn.bijOn_image.comp
      (bijOn_secondLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₂ hgap₂),
    (thirdLeafRecord_injective hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂).injOn.bijOn_image.comp
      (bijOn_thirdLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₃ hgap₃)⟩

/-- **The broken records are the records of the broken trees**: of the trees broken at the root or
at a leaf, with the point of the broken trajectory moved to the level `c₀` or `cᵢ`. -/
theorem brokenTreeRecords_eq :
    brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s =
      (fun x ↦ rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ (hX₀.levelPoint c₀ x.2.1, x.2.2)) ''
          morseRootBrokenTreeSet f₁ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₀ p q r s ∪
        (fun x ↦ firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ (x.2.1, hX₁.levelPoint c₁ x.2.2)) ''
          morseFirstLeafBrokenTreeSet f₀ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₁
            p q r s ∪
        (fun x ↦ secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃ (x.2.1, hX₂.levelPoint c₂ x.2.2)) ''
          morseSecondLeafBrokenTreeSet f₀ f₁ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₂
            p q r s ∪
        (fun x ↦ thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂ (x.2.1, hX₃.levelPoint c₃ x.2.2)) ''
          morseThirdLeafBrokenTreeSet f₀ f₁ f₂ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₃
            p q r s := by
  obtain ⟨hb₀, hb₁, hb₂, hb₃⟩ := bijOn_brokenRecords hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀ hc₁
    hgap₁ hc₂ hgap₂ hc₃ hgap₃
  rw [brokenTreeRecords, hb₀.image_eq, hb₁.image_eq, hb₂.image_eq, hb₃.image_eq]

/-- The records of the broken trees are finitely many when the rigid tree slices are finite. -/
theorem finite_brokenTreeRecords (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hfinT : ∀ a b c d : M, manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ b + manifoldMorseIndex 𝓘(ℝ, E) f₂ c +
        manifoldMorseIndex 𝓘(ℝ, E) f₃ d →
          (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d).Finite) :
    (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite := by
  rw [brokenTreeRecords_eq hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃]
  exact ((((finite_morseRootBrokenTreeSet h₀ hf₀ p q r s fun _ ↦ hfinT _ _ _ _).image _).union
    ((finite_morseFirstLeafBrokenTreeSet h₁ hf₁ p q r s fun _ ↦ hfinT _ _ _ _).image _)).union
    ((finite_morseSecondLeafBrokenTreeSet h₂ hf₂ p q r s fun _ ↦ hfinT _ _ _ _).image _)).union
    ((finite_morseThirdLeafBrokenTreeSet h₃ hf₃ p q r s fun _ ↦ hfinT _ _ _ _).image _)

end Counting

/-- **The tree in a broken record is not a tree from `p` to `q`, `r` and `s`**: each kind of broken
tree misses one of the unstable and stable manifolds on which the vertices of such a tree lie. In
particular the record of a tree is not a broken record. -/
theorem notMem_morseTreeSlice_of_mem_brokenTreeRecords {u : M × (ℝ × M) × M × M × M}
    (hu : u ∈ brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s) :
    u.2.1 ∉ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s := fun hy ↦ by
  obtain ⟨h₀', h₁', h₂', h₃'⟩ := mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hy
  have hcls := mem_of_mem_brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' p q r s c₀ c₁ c₂ c₃ u
  rcases hu with (((hu | hu) | hu) | hu)
  · exact hcls.1 hu h₀'
  · exact (hcls.2.1 hu).2 h₁'
  · exact (hcls.2.2.1 hu).2.2 h₂'
  · exact (hcls.2.2.2 hu).2.2.2 h₃'

section ClosureRecords

variable (hcl : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ⊆
  truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T ∪
    brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s)
  (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
include hcl

/-- **The unbroken records in the closure are records of trees.** When the closure of the records of
the trees of lengths in `[-T, T]` adds only broken records (`closure_truncTreeRecords_subset`), its
points which are records of trees of the tree slice are those which are not broken records. -/
theorem mem_morseTreeSlice_iff_notMem_brokenTreeRecords
    (w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)) :
    w.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ↔
      w.val ∉ brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s := by
  refine ⟨fun hw hB ↦ notMem_morseTreeSlice_of_mem_brokenTreeRecords hB hw, fun hw ↦ ?_⟩
  obtain ⟨y, hyS, -, hyw⟩ := mem_truncTreeRecords_iff.1 ((hcl w.property).resolve_right hw)
  rwa [← hyw, treeRecord_apply]

/-- **The records of trees in the closure.** When the closure of the records of the trees of lengths
in `[-T, T]` adds only broken records, its points `w` whose tree `w.2.1` lies in the tree slice are
the records of these trees, of lengths in `[-T, T]`. -/
theorem eq_treeRecord_and_abs_le_of_mem_morseTreeSlice
    (w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))
    (hw : w.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :
    w.val = treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ w.val.2.1 ∧ |w.val.2.1.1| ≤ T := by
  obtain ⟨y, -, hyT, hyw⟩ := mem_truncTreeRecords_iff.1 ((hcl w.property).resolve_right
    ((mem_morseTreeSlice_iff_notMem_brokenTreeRecords hcl w).1 hw))
  rw [← hyw, treeRecord_apply]
  exact ⟨(treeRecord_apply ..).symm, hyT⟩

include hBfin in
/-- **The records of trees form an open set of the closure.** When the closure of the records of the
trees of lengths in `[-T, T]` adds only finitely many broken records, its points which are records
of trees of the tree slice form an open set. -/
theorem isOpen_setOf_mem_morseTreeSlice :
    IsOpen {w : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) |
      w.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s} := by
  simp_rw [mem_morseTreeSlice_iff_notMem_brokenTreeRecords hcl]
  exact (hBfin.isClosed.preimage continuous_subtypeVal).isOpen_compl

include hBfin in
/-- **The records of trees surround every point of the closure.** When the closure of the records of
the trees of lengths in `[-T, T]` adds only finitely many broken records, near each of its points
the other points are records of trees of the tree slice. -/
theorem eventually_mem_morseTreeSlice
    (x : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)) :
    ∀ᶠ w in 𝓝[≠] x, w.val.2.1 ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s := by
  have hfin := (hBfin.preimage Subtype.val_injective.injOn).sdiff (t := {x})
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hfin.isClosed.isOpen_compl.mem_nhds fun hx ↦ hx.2 rfl), self_mem_nhdsWithin] with w hw hwx
  exact (mem_morseTreeSlice_iff_notMem_brokenTreeRecords hcl w).2 fun hB ↦ hw ⟨hB, hwx⟩

end ClosureRecords

/-- The records of the trees of length `t` correspond to the points `v` with `(t, v)` in the tree
slice. -/
private theorem bijOn_treeRecord_mk (t : ℝ) :
    BijOn (fun v ↦ treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ (t, v))
      {v | (t, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}
      (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ ''
        (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y | y.1 = t})) := by
  refine ⟨fun v hv ↦ ⟨(t, v), ⟨hv, rfl⟩, rfl⟩, fun _ _ _ _ h ↦
    congrArg Prod.snd (treeRecord_injective hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ h), ?_⟩
  rintro _ ⟨⟨t', v⟩, ⟨hv, rfl : t' = t⟩, rfl⟩
  exact ⟨v, hv, rfl⟩

/-- The ends of the truncated tree slice are finitely many when the broken trees and the trees of
lengths `±T` are. -/
theorem finite_endTreeRecords
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hfinp : {v | (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.Finite)
    (hfinm : {v | (-T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.Finite) :
    (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T).Finite :=
  hBfin.union ((hfinp.image fun v ↦ treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ (T, v)).union
    (hfinm.image fun v ↦ treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ (-T, v)) |>.subset <|
      union_subset_union (bijOn_treeRecord_mk T).image_eq.ge (bijOn_treeRecord_mk (-T)).image_eq.ge)

/-- **The six families of ends are disjoint**: the records of the trees broken at the root and at
each leaf, and of the trees of lengths `T` and `-T`, for `T ≠ 0`. -/
private theorem disjoint_endTreeRecords (hT : T ≠ 0) :
    Disjoint (rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ '' rootPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₀ p q r s)
        (firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ ''
          firstLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₁ p q r s) ∧
      Disjoint (rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ ''
            rootPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₀ p q r s ∪
          firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ ''
            firstLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₁ p q r s)
        (secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃ ''
          secondLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₂ p q r s) ∧
      Disjoint (rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ ''
            rootPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₀ p q r s ∪
          firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ ''
            firstLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₁ p q r s ∪
          secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃ ''
            secondLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₂ p q r s)
        (thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂ ''
          thirdLeafPairs hX₀ hX₁ hX₂ hX₃ hY hY' c₃ p q r s) ∧
      Disjoint (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s)
        (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ ''
          (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y | y.1 = T})) ∧
      Disjoint (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s ∪
          treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ ''
            (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y | y.1 = T}))
        (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ ''
          (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y | y.1 = -T})) := by
  have hcls := mem_of_mem_brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' p q r s c₀ c₁ c₂ c₃
  refine ⟨disjoint_left.2 fun u hu hu' ↦ (hcls u).1 hu ((hcls u).2.1 hu').1,
    disjoint_left.2 fun u hu hu' ↦ ?_, disjoint_left.2 fun u hu hu' ↦ ?_,
    disjoint_right.2 ?_, disjoint_right.2 ?_⟩
  · rcases hu with hu | hu
    · exact (hcls u).1 hu ((hcls u).2.2.1 hu').1
    · exact ((hcls u).2.1 hu).2 ((hcls u).2.2.1 hu').2.1
  · rcases hu with (hu | hu) | hu
    · exact (hcls u).1 hu ((hcls u).2.2.2 hu').1
    · exact ((hcls u).2.1 hu).2 ((hcls u).2.2.2 hu').2.1
    · exact ((hcls u).2.2.1 hu).2.2 ((hcls u).2.2.2 hu').2.2.1
  · rintro _ ⟨y, ⟨hyS, -⟩, rfl⟩
    exact fun hu ↦ notMem_morseTreeSlice_of_mem_brokenTreeRecords hu (by rwa [treeRecord_apply])
  · rintro _ ⟨y, ⟨hyS, hy⟩, rfl⟩ (hu | ⟨y', ⟨-, hy'⟩, hyy'⟩)
    · exact notMem_morseTreeSlice_of_mem_brokenTreeRecords hu (by rwa [treeRecord_apply])
    · obtain rfl : y' = y := treeRecord_injective hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ hyy'
      have h₁ : y'.1 = T := hy'
      have h₂ : y'.1 = -T := hy
      exact hT (by linarith)

/-- **Prescribing a function on the ends of the truncated tree slice, and summing it.** Given
weights of the trees broken at the root and at each leaf and of the trees of lengths `T` and `-T`,
for `T ≠ 0`, some function `σ` of the records takes these values at the records of these trees. When
these trees are finitely many, its sum over the records of the ends of the tree slice truncated at
lengths `±T` is the sum of the weights. -/
theorem exists_finsum_mem_endTreeRecords_eq (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) (hc₀ : c₀ < f₀ p)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
    (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
    (hc₂ : f₂ r < c₂) (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x)
    (hc₃ : f₃ s < c₃) (hgap₃ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c₃ < f₃ x)
    (hT : T ≠ 0) (hfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hfinp : {v | (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.Finite)
    (hfinm : {v | (-T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.Finite)
    {A : Type*} [AddCommMonoid A] (a₀ : criticalPoints 𝓘(ℝ, E) f₀ × M × (ℝ × M) → A)
    (a₁ : criticalPoints 𝓘(ℝ, E) f₁ × (ℝ × M) × M → A)
    (a₂ : criticalPoints 𝓘(ℝ, E) f₂ × (ℝ × M) × M → A)
    (a₃ : criticalPoints 𝓘(ℝ, E) f₃ × (ℝ × M) × M → A) (ap am : M → A) :
    ∃ σ : M × (ℝ × M) × M × M × M → A,
      (∀ x ∈ morseRootBrokenTreeSet f₁ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₀ p q r s,
        σ (rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ (hX₀.levelPoint c₀ x.2.1, x.2.2)) = a₀ x) ∧
      (∀ x ∈ morseFirstLeafBrokenTreeSet f₀ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₁
        p q r s, σ (firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃
          (x.2.1, hX₁.levelPoint c₁ x.2.2)) = a₁ x) ∧
      (∀ x ∈ morseSecondLeafBrokenTreeSet f₀ f₁ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₂
        p q r s, σ (secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃
          (x.2.1, hX₂.levelPoint c₂ x.2.2)) = a₂ x) ∧
      (∀ x ∈ morseThirdLeafBrokenTreeSet f₀ f₁ f₂ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₃
        p q r s, σ (thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂
          (x.2.1, hX₃.levelPoint c₃ x.2.2)) = a₃ x) ∧
      (∀ v, (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s →
        σ (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ (T, v)) = ap v) ∧
      (∀ v, (-T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s →
        σ (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ (-T, v)) = am v) ∧
      ∑ᶠ u ∈ endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T, σ u =
        ∑ᶠ x ∈ morseRootBrokenTreeSet f₁ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₀ p q r s,
          a₀ x +
        ∑ᶠ x ∈ morseFirstLeafBrokenTreeSet f₀ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₁
          p q r s, a₁ x +
        ∑ᶠ x ∈ morseSecondLeafBrokenTreeSet f₀ f₁ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₂
          p q r s, a₂ x +
        ∑ᶠ x ∈ morseThirdLeafBrokenTreeSet f₀ f₁ f₂ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₃
          p q r s, a₃ x +
        ∑ᶠ v ∈ {v | (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}, ap v +
        ∑ᶠ v ∈ {v | (-T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}, am v := by
  obtain ⟨hb₀, hb₁, hb₂, hb₃⟩ := bijOn_brokenRecords hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀ hc₁
    hgap₁ hc₂ hgap₂ hc₃ hgap₃
  have hbp := bijOn_treeRecord_mk (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂) (hX₃ := hX₃) (hY := hY)
    (hY' := hY') (p := p) (q := q) (r := r) (s := s) (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) T
  have hbm := bijOn_treeRecord_mk (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂) (hX₃ := hX₃) (hY := hY)
    (hY' := hY') (p := p) (q := q) (r := r) (s := s) (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    (-T)
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := disjoint_endTreeRecords (hX₀ := hX₀) (hX₁ := hX₁) (hX₂ := hX₂)
    (hX₃ := hX₃) (hY := hY) (hY' := hY') (p := p) (q := q) (r := r) (s := s) (c₀ := c₀) (c₁ := c₁)
    (c₂ := c₂) (c₃ := c₃) hT
  rw [endTreeRecords, ← union_assoc]
  rw [brokenTreeRecords] at hfin d₄ d₅ ⊢
  have hfin₂ := hfin.subset subset_union_left
  have hfin₁ := hfin₂.subset subset_union_left
  -- Add the six families one after the other, extending the function to each new one.
  obtain ⟨σ₀, -, v₀, t₀⟩ := hb₀.exists_eqOn_and_finsum_mem_union_eq (empty_disjoint _) finite_empty
    (hfin₁.subset subset_union_left) (fun _ ↦ 0) a₀
  rw [empty_union, finsum_mem_empty, zero_add] at t₀
  obtain ⟨σ₁, e₁, v₁, t₁⟩ := hb₁.exists_eqOn_and_finsum_mem_union_eq d₁
    (hfin₁.subset subset_union_left) (hfin₁.subset subset_union_right) σ₀ a₁
  obtain ⟨σ₂, e₂, v₂, t₂⟩ := hb₂.exists_eqOn_and_finsum_mem_union_eq d₂ hfin₁
    (hfin₂.subset subset_union_right) σ₁ a₂
  obtain ⟨σ₃, e₃, v₃, t₃⟩ := hb₃.exists_eqOn_and_finsum_mem_union_eq d₃ hfin₂
    (hfin.subset subset_union_right) σ₂ a₃
  obtain ⟨σ₄, e₄, v₄, t₄⟩ := hbp.exists_eqOn_and_finsum_mem_union_eq d₄ hfin
    (hbp.image_eq ▸ hfinp.image _) σ₃ ap
  obtain ⟨σ₅, e₅, v₅, t₅⟩ := hbm.exists_eqOn_and_finsum_mem_union_eq d₅
    (hfin.union (hbp.image_eq ▸ hfinp.image _)) (hbm.image_eq ▸ hfinm.image _) σ₄ am
  -- Each extension keeps the earlier values.
  have e₃₅ := (e₅.mono subset_union_left).trans e₄
  have e₂₅ := (e₃₅.mono subset_union_left).trans e₃
  have e₁₅ := (e₂₅.mono subset_union_left).trans e₂
  have e₀₅ := (e₁₅.mono subset_union_left).trans e₁
  refine ⟨σ₅, fun x hx ↦ (e₀₅ (hb₀.mapsTo hx)).trans (v₀ x hx),
    fun x hx ↦ (e₁₅ (.inr (hb₁.mapsTo hx))).trans (v₁ x hx),
    fun x hx ↦ (e₂₅ (.inr (hb₂.mapsTo hx))).trans (v₂ x hx),
    fun x hx ↦ (e₃₅ (.inr (hb₃.mapsTo hx))).trans (v₃ x hx),
    fun v hv ↦ (e₅ (.inr (hbp.mapsTo hv))).trans (v₄ v hv), v₅, ?_⟩
  rw [t₅, t₄, t₃, t₂, t₁, t₀]

/-- **The number of ends of the truncated tree slice.** The records of the ends of the tree slice
truncated at lengths `±T`, for `T ≠ 0`, are as many as the trees broken at the root and at each
leaf and the trees of lengths `T` and `-T` together, when all of these are finitely many. -/
private theorem ncard_endTreeRecords (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) (hc₀ : c₀ < f₀ p)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
    (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
    (hc₂ : f₂ r < c₂) (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x)
    (hc₃ : f₃ s < c₃) (hgap₃ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c₃ < f₃ x)
    (hT : T ≠ 0) (hfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite)
    (hfinp : {v | (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.Finite)
    (hfinm : {v | (-T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.Finite) :
    (endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T).ncard =
      (morseRootBrokenTreeSet f₁ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₀ p q r s).ncard +
        (morseFirstLeafBrokenTreeSet f₀ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₁
          p q r s).ncard +
        (morseSecondLeafBrokenTreeSet f₀ f₁ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₂
          p q r s).ncard +
        (morseThirdLeafBrokenTreeSet f₀ f₁ f₂ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₃
          p q r s).ncard +
        {v | (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.ncard +
        {v | (-T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.ncard := by
  obtain ⟨σ, v₀, v₁, v₂, v₃, vp, vm, hsum⟩ := exists_finsum_mem_endTreeRecords_eq p q r s hc₀ hgap₀
    hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hT hfin hfinp hfinm (A := ℕ) 1 1 1 1 1 1
  -- The function with value `1` at all the ends sums to their number.
  have h1 : ∀ u ∈ endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T, σ u = 1 := by
    intro u hu
    rw [mem_endTreeRecords_iff, brokenTreeRecords_eq hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀ hc₁
      hgap₁ hc₂ hgap₂ hc₃ hgap₃] at hu
    obtain ((((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
      ⟨⟨_, v⟩, hv, rfl | rfl, rfl⟩) := hu
    exacts [v₀ x hx, v₁ x hx, v₂ x hx, v₃ x hx, vp v hv, vm v hv]
  simpa only [finsum_mem_congr rfl h1, Pi.one_apply, finsum_one] using hsum

/-- **The ends of the truncated tree slice are endpoints.** The record of a tree broken at the root
or at a leaf, or of a tree of length `T` or `-T`, has a neighbourhood in the closure of the records
of the trees of lengths in `[-T, T]` homeomorphic to a half-open interval `[0, δ)`, by a
homeomorphism sending `0` to it, when the rigid trees have lengths in `(-T, T)` and the trees of
lengths `T` and `-T` have half-open charts among the trees of lengths in `[-T, T]`. -/
private theorem exists_homeomorph_Ico_of_mem_endTreeRecords
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (h₀ : hX₀.IsMorseSmale)
    (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀)
    (hq : q ∈ criticalPoints 𝓘(ℝ, E) f₁) (hr : r ∈ criticalPoints 𝓘(ℝ, E) f₂)
    (hs : s ∈ criticalPoints 𝓘(ℝ, E) f₃) (hc₀ : c₀ < f₀ p) (hc₁ : f₁ q < c₁)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x) (hc₂ : f₂ r < c₂)
    (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x) (hc₃ : f₃ s < c₃)
    (hgap₃ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c₃ < f₃ x)
    (hfin : (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) \
      truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T).Finite)
    (hbound : ∀ (a : criticalPoints 𝓘(ℝ, E) f₀) (b : criticalPoints 𝓘(ℝ, E) f₁)
      (c : criticalPoints 𝓘(ℝ, E) f₂) (d : criticalPoints 𝓘(ℝ, E) f₃),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d →
      ∀ x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d, |x.1| < T)
    (hedge : ∀ t ∈ ({T, -T} : Set ℝ), ∀ v, (t, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s →
      ∃ (N : Set (ℝ × M)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
        (e ⟨0, left_mem_Ico.2 hδ⟩ : ℝ × M) = (t, v) ∧
        N ⊆ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y | |y.1| ≤ T} ∧
        N ∈ 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y | |y.1| ≤ T}] (t, v))
    {u : M × (ℝ × M) × M × M × M}
    (hu : u ∈ endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) :
    ∃ hb : u ∈ closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      ∃ N ∈ 𝓝 (⟨u, hb⟩ : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)),
        ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ :
            closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T)) = ⟨u, hb⟩ := by
  have hρQ := (continuousOn_treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' hf₁ hf₂ hf₃ hc₀ hc₁ hc₂ hc₃).mono
      (inter_subset_left (t := {x : ℝ × M | |x.1| ≤ T}))
  rcases mem_endTreeRecords_iff.1 hu with
    (((hu | hu) | hu) | hu) | ⟨⟨t, v⟩, hyS, (rfl : t = T) | (rfl : t = -T), rfl⟩
  · obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨a, -, haqrs, ha, -, hx⟩ := id hw
    exact exists_homeomorph_Ico_of_mem_rootPairs h h₀ hf₀ hf₁ hf₂ hf₃ hc₀ hc₁ hc₂ hc₃ hfin hw
      (hbound ⟨a, hX₀.mem_criticalPoints_of_mem_stableSet ha.2⟩ ⟨q, hq⟩ ⟨r, hr⟩ ⟨s, hs⟩ haqrs _ hx)
  · obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨b, hrig, -, hx, hb, -⟩ := id hw
    exact exists_homeomorph_Ico_of_mem_firstLeafPairs h h₁ hf₀ hf₁ hf₂ hf₃ hc₀ hc₁ hc₂ hc₃
      hgap₁ hfin hw (hbound ⟨p, hp⟩ ⟨b, hX₁.mem_criticalPoints_of_mem_unstableSet hb.1⟩ ⟨r, hr⟩
        ⟨s, hs⟩ hrig _ hx)
  · obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨c, hrig, -, hx, hc, -⟩ := id hw
    exact exists_homeomorph_Ico_of_mem_secondLeafPairs h h₂ hf₀ hf₁ hf₂ hf₃ hc₀ hc₁ hc₂ hc₃
      hgap₂ hfin hw (hbound ⟨p, hp⟩ ⟨q, hq⟩ ⟨c, hX₂.mem_criticalPoints_of_mem_unstableSet hc.1⟩
        ⟨s, hs⟩ hrig _ hx)
  · obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨d, hrig, -, hx, hd, -⟩ := id hw
    exact exists_homeomorph_Ico_of_mem_thirdLeafPairs h h₃ hf₀ hf₁ hf₂ hf₃ hc₀ hc₁ hc₂ hc₃
      hgap₃ hfin hw (hbound ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩
        ⟨d, hX₃.mem_criticalPoints_of_mem_unstableSet hd.1⟩ hrig _ hx)
  · obtain ⟨N, δ, hδ, e, he, hNQ, hN⟩ := hedge _ (mem_insert _ _) v hyS
    exact exists_homeomorph_Ico_closure_image_of_homeomorph_Ico
      (continuous_fst.comp continuous_snd)
      (fun _ _ ↦ by simp only [comp_apply, treeRecord_apply]) hρQ hfin hδ e he hNQ hN
  · obtain ⟨N, δ, hδ, e, he, hNQ, hN⟩ := hedge _ (mem_insert_of_mem _ rfl) v hyS
    exact exists_homeomorph_Ico_closure_image_of_homeomorph_Ico
      (continuous_fst.comp continuous_snd)
      (fun _ _ ↦ by simp only [comp_apply, treeRecord_apply]) hρQ hfin hδ e he hNQ hN

/-- **The truncated tree slice is one-dimensional away from its ends.** For
`ind p = ind q + ind r + ind s` and `T > 0`, every point of the closure of the records of the trees
of lengths in `[-T, T]` other than the records of the ends has a neighbourhood there homeomorphic
to an open subset of `ℝ`. -/
theorem exists_nhds_homeomorph_of_notMem_endTreeRecords
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY') (h₀ : hX₀.IsMorseSmale)
    (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hc₀ : c₀ < f₀ p) (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
    (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
    (hc₂ : f₂ r < c₂) (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x)
    (hc₃ : f₃ s < c₃) (hgap₃ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c₃ < f₃ x)
    (hBfin : (brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s).Finite) (hT : 0 < T) :
    ∀ x : closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T),
      (x : M × (ℝ × M) × M × M × M) ∉ endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T →
      ∃ N ∈ 𝓝 x, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  set S := hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s
  set ρ := treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃
  have hcl := h.closure_truncTreeRecords_subset (T := T) h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀ hgap₀
    hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃
  -- The records of the trees of lengths in `(-T, T)` are the records of trees in the closure of
  -- length in `(-T, T)`, an open subset of the closure.
  have hopen : IsOpen ((↑) ⁻¹' (ρ '' (S ∩ {y | |y.1| < T})) :
      Set (closure (ρ '' (S ∩ {x | |x.1| ≤ T})))) := by
    have heq : ((↑) ⁻¹' (ρ '' (S ∩ {y | |y.1| < T})) :
        Set (closure (ρ '' (S ∩ {x | |x.1| ≤ T})))) =
          {w | w.val.2.1 ∈ S} ∩ {w | |w.val.2.1.1| < T} := by
      ext w
      refine ⟨?_, fun hw ↦
        ⟨_, hw, (eq_treeRecord_and_abs_le_of_mem_morseTreeSlice hcl w hw.1).1.symm⟩⟩
      obtain ⟨u, hu⟩ := w
      rintro ⟨y, hy, rfl : ρ y = u⟩
      have hy' : (ρ y).2.1 = y := by simp only [ρ, treeRecord_apply]
      change (ρ y).2.1 ∈ S ∩ {y | |y.1| < T}
      rwa [hy']
    exact heq ▸ (isOpen_setOf_mem_morseTreeSlice hcl hBfin).inter (isOpen_lt (continuous_abs.comp
      (continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))))
        continuous_const)
  intro x hx
  rw [mem_endTreeRecords_iff, not_or] at hx
  obtain ⟨y, hyS, hyT, hyx⟩ := mem_truncTreeRecords_iff.1 ((hcl x.property).resolve_right hx.1)
  -- The tree has length in `(-T, T)`, since the trees of lengths `±T` are ends.
  have hyT' : |y.1| < T :=
    lt_of_le_of_ne hyT fun heq ↦ hx.2 ⟨y, hyS, (abs_eq hT.le).1 heq, hyx⟩
  obtain rfl : x = ⟨ρ y, subset_closure (mem_image_of_mem _ ⟨hyS, hyT⟩)⟩ := Subtype.ext hyx.symm
  exact exists_nhds_homeomorph_of_abs_lt h hf₀ hf₁ hf₂ hf₃ hc₀ hc₁ hc₂ hc₃ hind hopen ⟨hyS, hyT'⟩

/-- For all large `T`, the rigid trees have lengths in `(-T, T)`, the trees of lengths `±T` are as
many as the trees broken along an internal edge of the corresponding shape, and they have half-open
charts among the trees of lengths in `[-T, T]`. -/
private theorem eventually_truncation (hL : IsMorseSmaleTriple hX₀ hY hX₃)
    (hL' : IsMorseSmaleTriple hY hX₁ hX₂)
    (hR : IsMorseSmaleTriple hX₀ hX₁ hY') (hR' : IsMorseSmaleTriple hY' hX₂ hX₃)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale) (hY's : hY'.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
    {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
    {r : criticalPoints 𝓘(ℝ, E) f₂} {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    ∀ᶠ T in atTop, (∀ (a : criticalPoints 𝓘(ℝ, E) f₀) (b : criticalPoints 𝓘(ℝ, E) f₁)
        (c : criticalPoints 𝓘(ℝ, E) f₂) (d : criticalPoints 𝓘(ℝ, E) f₃),
        manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ b +
          manifoldMorseIndex 𝓘(ℝ, E) f₂ c + manifoldMorseIndex 𝓘(ℝ, E) f₃ d →
        ∀ x ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' a b c d, |x.1| < T) ∧
      {v | (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.encard =
        (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' (hX₀.morseYSlice hX₁ hY')
          (hY'.morseYSlice hX₂ hX₃) p q r s).encard ∧
      {v | (-T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.encard =
        (morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hY hX₃)
          (hY.morseYSlice hX₁ hX₂) p q r s).encard ∧
      (∀ t ∈ ({T, -T} : Set ℝ), ∀ v, (t, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s →
        ∃ (N : Set (ℝ × M)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ : ℝ × M) = (t, v) ∧
          N ⊆ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y | |y.1| ≤ T} ∧
          N ∈ 𝓝[hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s ∩ {y | |y.1| ≤ T}] (t, v)) ∧
      0 < T := by
  filter_upwards [eventually_forall_mem_morseTreeSlice_abs_fst_lt hL hL' hR hR' h₀ h₁ h₂ h₃ hYs
      hY's hf₀ hf₁ hf₂ hf₃ hg hg',
    eventually_encard_setOf_mk_mem_morseTreeSlice_eq_encard_morseRightBrokenTreeSet (hY := hY)
      hR hR' h₀ h₁ h₂ h₃ hY's hf₀ hf₁ hf₂ hf₃ hg' hind,
    tendsto_neg_atTop_atBot.eventually
      (eventually_encard_setOf_mk_mem_morseTreeSlice_eq_encard_morseLeftBrokenTreeSet (hY' := hY')
        hL hL' h₀ h₁ h₂ h₃ hYs hf₀ hf₁ hf₂ hf₃ hg hind),
    eventually_exists_homeomorph_Ico_of_mk_mem_morseTreeSlice (hY := hY) hR hR' h₀ h₁ h₂ h₃ hY's
      hf₀ hf₁ hf₂ hf₃ hg' hind.le,
    eventually_exists_homeomorph_Ico_of_neg_mk_mem_morseTreeSlice (hY' := hY') hL hL' h₀ h₁ h₂ h₃
      hYs hf₀ hf₁ hf₂ hf₃ hg hind.le, eventually_gt_atTop 0] with T hT hTr hTl hcR hcL hT₀
  refine ⟨fun a b c d habcd ↦ hT a b c d (by omega), hTr, hTl, fun t ht ↦ ?_, hT₀⟩
  rcases ht with rfl | rfl
  exacts [hcR, hcL]

/-- **The ends of the truncated tree slice are endpoints.** In the setting of
`even_ncard_ends_morseTreeSlice`, with levels `c₀` just below `f₀ p` and `cᵢ` just above the leaves,
for all large `T` the records of the ends of the tree slice truncated at lengths `±T` lie in the
closure of the records of the trees of lengths in `[-T, T]`, and have half-open charts there
(`TauCeti.HasHalfOpenCharts`). -/
theorem eventually_endTreeRecords_subset_closure_and_hasHalfOpenCharts
    (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hL : IsMorseSmaleTriple hX₀ hY hX₃) (hL' : IsMorseSmaleTriple hY hX₁ hX₂)
    (hR : IsMorseSmaleTriple hX₀ hX₁ hY') (hR' : IsMorseSmaleTriple hY' hX₂ hX₃)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale) (hY's : hY'.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
    {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
    {r : criticalPoints 𝓘(ℝ, E) f₂} {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (hc₀ : c₀ < f₀ p) (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
    (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
    (hc₂ : f₂ r < c₂) (hgap₂ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₂, f₂ r < f₂ x → c₂ < f₂ x)
    (hc₃ : f₃ s < c₃) (hgap₃ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₃, f₃ s < f₃ x → c₃ < f₃ x) :
    ∀ᶠ T in atTop, endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T ⊆
        closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) ∧
      HasHalfOpenCharts (Subtype.val ⁻¹' endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T
        : Set (closure (truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T))) := by
  have hBfin := finite_brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀ hc₁ hgap₁ hc₂
    hgap₂ hc₃ hgap₃ h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ fun a b c d habcd ↦
      h.finite_morseTreeSlice hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂ hf₃ hg hg' habcd.le
  refine (eventually_truncation (hX₂ := hX₂) hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂ hf₃ hg
    hg' hind).mono fun T ⟨hbound, _, _, hedge, _⟩ ↦ ?_
  have key {u} (hu : u ∈ endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) :=
    exists_homeomorph_Ico_of_mem_endTreeRecords h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ p.property
      q.property r.property s.property hc₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃
      (hBfin.subset fun u hu ↦ (h.closure_truncTreeRecords_subset h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind
        hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hu.1).resolve_left hu.2) hbound hedge hu
  exact ⟨fun u hu ↦ (key hu).1, hasHalfOpenCharts_iff.2 fun x hx ↦ (key hx).2⟩

/-- **Broken metric flow trees come in pairs.** Let `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` be
Morse–Smale pseudo-gradients adapted to Morse functions `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` on a
compact boundaryless manifold, Morse–Smale for trees, with the triples `(X₀; Y, X₃)`, `(Y; X₁, X₂)`,
`(X₀; X₁, Y')` and `(Y'; X₂, X₃)` of both bracketings Morse–Smale. If
`ind p = ind q + ind r + ind s`, the trees from `p` to `q`, `r` and `s` broken along the internal
edge of either shape, at the root and at each leaf are evenly many in total: they are the ends of
the one-dimensional tree slice. -/
theorem even_ncard_ends_morseTreeSlice (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hL : IsMorseSmaleTriple hX₀ hY hX₃) (hL' : IsMorseSmaleTriple hY hX₁ hX₂)
    (hR : IsMorseSmaleTriple hX₀ hX₁ hY') (hR' : IsMorseSmaleTriple hY' hX₂ hX₃)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale) (hY's : hY'.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    Even ((morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hY hX₃)
          (hY.morseYSlice hX₁ hX₂) p q r s).ncard +
        (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' (hX₀.morseYSlice hX₁ hY')
          (hY'.morseYSlice hX₂ hX₃) p q r s).ncard +
        (morseRootBrokenTreeSet f₁ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₀
          p q r s).ncard +
        (morseFirstLeafBrokenTreeSet f₀ f₂ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₁
          p q r s).ncard +
        (morseSecondLeafBrokenTreeSet f₀ f₁ f₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₂
          p q r s).ncard +
        (morseThirdLeafBrokenTreeSet f₀ f₁ f₂ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') hX₃
          p q r s).ncard) := by
  -- Record the trees on levels `c₀` below `p` and `cᵢ` above the leaves, and truncate their
  -- lengths at a large `T`.
  obtain ⟨c₀, hc₀, hgap₀⟩ := hf₀.exists_lt_forall_lt (f₀ p)
  obtain ⟨c₁, hc₁, hgap₁⟩ := hf₁.exists_gt_forall_gt (f₁ q)
  obtain ⟨c₂, hc₂, hgap₂⟩ := hf₂.exists_gt_forall_gt (f₂ r)
  obtain ⟨c₃, hc₃, hgap₃⟩ := hf₃.exists_gt_forall_gt (f₃ s)
  have hBfin := finite_brokenTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' p q r s hc₀ hgap₀ hc₁ hgap₁ hc₂
    hgap₂ hc₃ hgap₃ h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ fun a b c d habcd ↦
      h.finite_morseTreeSlice hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂ hf₃ hg hg' habcd.le
  obtain ⟨T, ⟨-, hTr, hTl, -, hT₀⟩, hpfin, hmfin, hsub, hchart⟩ :=
    ((eventually_truncation (hX₂ := hX₂) hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂ hf₃ hg hg'
      hind).and <| (eventually_finite_setOf_mk_mem_morseTreeSlice_atTop (hY := hY) hR hR' h₀ h₁
      h₂ h₃ hY's hf₀ hf₁ hf₂ hf₃ hg' hind).and <| (tendsto_neg_atTop_atBot.eventually
      (eventually_finite_setOf_mk_mem_morseTreeSlice_atBot (hY' := hY') hL hL' h₀ h₁ h₂ h₃ hYs hf₀
        hf₁ hf₂ hf₃ hg hind)).and <|
      h.eventually_endTreeRecords_subset_closure_and_hasHalfOpenCharts hL hL' hR hR' h₀ h₁ h₂ h₃ hYs
        hY's hf₀ hf₁ hf₂ hf₃ hg hg' hind hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃).exists
  set P := truncTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T
  -- The closure of the records is locally modelled on the half-line, with the ends as endpoints.
  have hE := even_ncard_of_forall_exists_homeomorph_Ico (X := closure P) (F := ℝ)
    (B := (Subtype.val : closure P → M × (ℝ × M) × M × M × M) ⁻¹'
      endTreeRecords hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ p q r s T) (Module.finrank_self ℝ)
    (hasHalfOpenCharts_iff.1 hchart)
    (exists_nhds_homeomorph_of_notMem_endTreeRecords h h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃ hind hc₀
      hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hBfin hT₀)
  -- Count the endpoints: the trees of lengths `±T` count the trees broken along an internal edge.
  have hnp : {v | (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.ncard =
      (morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g' (hX₀.morseYSlice hX₁ hY')
        (hY'.morseYSlice hX₂ hX₃) p q r s).ncard := by
    rw [ncard_def, ncard_def, hTr]
  have hnm : {v | (-T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s}.ncard =
      (morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hY hX₃)
        (hY.morseYSlice hX₁ hX₂) p q r s).ncard := by
    rw [ncard_def, ncard_def, hTl]
  rw [ncard_preimage_of_injective_subset_range Subtype.val_injective (by
      rw [Subtype.range_coe]
      exact hsub),
    ncard_endTreeRecords p q r s hc₀ hgap₀ hc₁ hgap₁ hc₂ hgap₂ hc₃ hgap₃ hT₀.ne' hBfin hpfin hmfin,
    hnp, hnm] at hE
  convert hE using 1
  ring

/-- **The associativity homotopy formula of the mod-two Morse cup product.** Under the hypotheses
of `IsMorseSmaleTree.even_ncard_ends_morseTreeSlice`, the associativity homotopy `H` counting the
rigid metric flow trees satisfies

`(a ∪ b) ∪ c + a ∪ (b ∪ c) = H(a, b, c) ∘ ∂₀ + H(a ∘ ∂₁, b, c) + H(a, b ∘ ∂₂, c) + H(a, b, c ∘ ∂₃)`

for all linear forms `a`, `b` and `c` on the mod-two Morse chains of `f₁`, `f₂` and `f₃`, the left
bracketing through `g` and the right one through `g'`. -/
theorem morseCupProduct_morseCupProduct_add_eq (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (hL : IsMorseSmaleTriple hX₀ hY hX₃) (hL' : IsMorseSmaleTriple hY hX₁ hX₂)
    (hR : IsMorseSmaleTriple hX₀ hX₁ hY') (hR' : IsMorseSmaleTriple hY' hX₂ hX₃)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hYs : hY.IsMorseSmale) (hY's : hY'.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    morseCupProduct f₀ hg hf₃ (hX₀.morseYSlice hY hX₃)
        (morseCupProduct g hf₁ hf₂ (hY.morseYSlice hX₁ hX₂) a b) c +
      morseCupProduct f₀ hf₁ hg' (hX₀.morseYSlice hX₁ hY') a
        (morseCupProduct g' hf₂ hf₃ (hY'.morseYSlice hX₂ hX₃) b c) =
    morseTreeHomotopy f₀ hf₁ hf₂ hf₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') a b c ∘ₗ
        h₀.morseBoundary hf₀ +
      morseTreeHomotopy f₀ hf₁ hf₂ hf₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY')
        (a ∘ₗ h₁.morseBoundary hf₁) b c +
      morseTreeHomotopy f₀ hf₁ hf₂ hf₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') a
        (b ∘ₗ h₂.morseBoundary hf₂) c +
      morseTreeHomotopy f₀ hf₁ hf₂ hf₃ (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY') a b
        (c ∘ₗ h₃.morseBoundary hf₃) :=
  (morseCupProduct_morseCupProduct_add_eq_iff h₀ hf₀ h₁ hf₁ h₂ hf₂ h₃ hf₃ hg hg'
    (fun _ _ _ hind ↦ hL.finite_morseYSlice h₀ hYs h₃ hf₀ hg hf₃ hind.le)
    (fun _ _ _ hind ↦ hL'.finite_morseYSlice hYs h₁ h₂ hg hf₁ hf₂ hind.le)
    (fun _ _ _ hind ↦ hR.finite_morseYSlice h₀ h₁ hY's hf₀ hf₁ hg' hind.le)
    (fun _ _ _ hind ↦ hR'.finite_morseYSlice hY's h₂ h₃ hg' hf₂ hf₃ hind.le)
    (fun _ _ _ _ hind ↦ h.finite_morseTreeSlice hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀ hf₁ hf₂
      hf₃ hg hg' hind.le)).2
    (fun p q r s hind ↦ h.even_ncard_ends_morseTreeSlice hL hL' hR hR' h₀ h₁ h₂ h₃ hYs hY's hf₀
      hf₁ hf₂ hf₃ hg hg' p q r s hind) a b c

end IsMorseSmaleTree

/-! ### Associativity of the mod-two Morse cup product -/

namespace IsMorseSmaleTriple

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-- **The mod-two Morse cup product is associative on cohomology.** Let `X₀`, `X₁`, `X₂`, `X₃`,
`Y` and `Y'` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀`, `f₁`, `f₂`, `f₃`, `g`
and `g'` on a compact boundaryless manifold, with Morse–Smale triples `(X₀; Y, X₃)`, `(Y; X₁, X₂)`,
`(X₀; X₁, Y')` and `(Y'; X₂, X₃)`, and Morse–Smale for trees. Then for classes `α`, `β` and `γ` of
degrees `i`, `j` and `k`, `(α ∪ β) ∪ γ = α ∪ (β ∪ γ)` in the mod-two Morse cohomology of `f₀`, the
left side bracketed through `g` and the right side through `g'`. The associativity homotopy counts
the rigid metric flow trees, and its formula holds because the broken trees are the ends of the
one-dimensional tree slices (`IsMorseSmaleTree.even_ncard_ends_morseTreeSlice`). -/
theorem morseCohomologyCupProduct_assoc (hL : IsMorseSmaleTriple hX₀ hY hX₃)
    (hL' : IsMorseSmaleTriple hY hX₁ hX₂) (hR : IsMorseSmaleTriple hX₀ hX₁ hY')
    (hR' : IsMorseSmaleTriple hY' hX₂ hX₃) (h : IsMorseSmaleTree hX₀ hX₁ hX₂ hX₃ hY hY')
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
    (h₃ : hX₃.IsMorseSmale) (hₑ : hY.IsMorseSmale) (hₑ' : hY'.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g')
    {i j k m l n : ℕ} (him : i + j = m) (hmn : m + k = n) (hjl : j + k = l) (hln : i + l = n)
    (α : (h₁.morseCochainComplex hf₁).homology i) (β : (h₂.morseCochainComplex hf₂).homology j)
    (γ : (h₃.morseCochainComplex hf₃).homology k) :
    hL.morseCohomologyCupProduct h₀ hₑ h₃ hf₀ hg hf₃ m k n hmn
        (hL'.morseCohomologyCupProduct hₑ h₁ h₂ hg hf₁ hf₂ i j m him α β) γ =
      hR.morseCohomologyCupProduct h₀ h₁ hₑ' hf₀ hf₁ hg' i l n hln α
        (hR'.morseCohomologyCupProduct hₑ' h₂ h₃ hg' hf₂ hf₃ j k l hjl β γ) :=
  hL.morseCohomologyCupProduct_assoc_of_even hL' hR hR' h₀ h₁ h₂ h₃ hₑ hₑ' hf₀ hf₁ hf₂ hf₃ hg hg'
    (T := hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY')
    (fun _ _ _ _ hind ↦ h.finite_morseTreeSlice hL hL' hR hR' h₀ h₁ h₂ h₃ hₑ hₑ' hf₀ hf₁ hf₂ hf₃
      hg hg' hind.le)
    (fun p q r s hind ↦ h.even_ncard_ends_morseTreeSlice hL hL' hR hR' h₀ h₁ h₂ h₃ hₑ hₑ' hf₀ hf₁
      hf₂ hf₃ hg hg' p q r s hind)
    him hmn hjl hln α β γ

end IsMorseSmaleTriple

end IsAdaptedPseudoGradient

end TauCeti
