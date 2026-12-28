/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice

/-!
# Records of metric flow trees with three leaves

To compactify the tree slice from `p` to `q`, `r` and `s`, each tree `x` is recorded by the point of
the `X₀`-orbit of its root vertex on the level `max (f₀ x.2) c₀`, the tree `x` itself, and the
points of the orbits of the vertices at which its three leaves start, under `X₁`, `X₂` and `X₃`, on
the levels `min (fᵢ v) cᵢ`. A tree broken at the root or at a leaf is recorded in the same way, with
the point of the broken trajectory in place of the corresponding level point. The limits of records
of trees, and the compactified tree slice they form, are studied in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Ends`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `treeRecord`, `rootRecord`, `firstLeafRecord`, `secondLeafRecord`, `thirdLeafRecord`: the records
  of a tree and of the trees broken at the root and at each leaf, with their components
  (`treeRecord_apply` and its counterparts).

## Main results

* `treeRecord_injective`, `rootRecord_injective`, `firstLeafRecord_injective`,
  `secondLeafRecord_injective`, `thirdLeafRecord_injective`: the records determine the trees, and
  the points of the broken trajectories.
* `continuousOn_treeRecord`: the record of a tree depends continuously on the tree, as each of its
  components does (`continuousOn_treeRecord_components`).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
  (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y') (c₀ c₁ c₂ c₃ : ℝ)

/-- The record of a tree `x`: the point of the `X₀`-orbit of its root vertex on the level
`max (f₀ x.2) c₀`, the tree itself, and the points of the orbits of the vertices at which its leaves
start under `X₁`, `X₂` and `X₃` on the levels `min (fᵢ v) cᵢ`. -/
noncomputable def treeRecord (x : ℝ × M) : M × (ℝ × M) × M × M × M :=
  (hX₀.upperLevelPoint c₀ x.2, x, hX₁.lowerLevelPoint c₁ (morseTreeFirstLeafStart hY x),
    hX₂.lowerLevelPoint c₂ (morseTreeSecondLeafStart hY hY' x),
    hX₃.lowerLevelPoint c₃ (morseTreeThirdLeafStart hY' x))

/-- The record of a tree broken at the root, from a point of the broken trajectory and the rigid
tree. -/
noncomputable def rootRecord (w : M × (ℝ × M)) : M × (ℝ × M) × M × M × M :=
  (w.1, w.2, hX₁.lowerLevelPoint c₁ (morseTreeFirstLeafStart hY w.2),
    hX₂.lowerLevelPoint c₂ (morseTreeSecondLeafStart hY hY' w.2),
    hX₃.lowerLevelPoint c₃ (morseTreeThirdLeafStart hY' w.2))

/-- The record of a tree broken at the first leaf, from the rigid tree and a point of the broken
trajectory. -/
noncomputable def firstLeafRecord (w : (ℝ × M) × M) : M × (ℝ × M) × M × M × M :=
  (hX₀.upperLevelPoint c₀ w.1.2, w.1, w.2,
    hX₂.lowerLevelPoint c₂ (morseTreeSecondLeafStart hY hY' w.1),
    hX₃.lowerLevelPoint c₃ (morseTreeThirdLeafStart hY' w.1))

/-- The record of a tree broken at the second leaf, from the rigid tree and a point of the broken
trajectory. -/
noncomputable def secondLeafRecord (w : (ℝ × M) × M) : M × (ℝ × M) × M × M × M :=
  (hX₀.upperLevelPoint c₀ w.1.2, w.1, hX₁.lowerLevelPoint c₁ (morseTreeFirstLeafStart hY w.1), w.2,
    hX₃.lowerLevelPoint c₃ (morseTreeThirdLeafStart hY' w.1))

/-- The record of a tree broken at the third leaf, from the rigid tree and a point of the broken
trajectory. -/
noncomputable def thirdLeafRecord (w : (ℝ × M) × M) : M × (ℝ × M) × M × M × M :=
  (hX₀.upperLevelPoint c₀ w.1.2, w.1, hX₁.lowerLevelPoint c₁ (morseTreeFirstLeafStart hY w.1),
    hX₂.lowerLevelPoint c₂ (morseTreeSecondLeafStart hY hY' w.1), w.2)

/-- The components of the record of a tree. -/
@[simp]
theorem treeRecord_apply (x : ℝ × M) :
    treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃ x =
      (hX₀.upperLevelPoint c₀ x.2, x, hX₁.lowerLevelPoint c₁ (morseTreeFirstLeafStart hY x),
        hX₂.lowerLevelPoint c₂ (morseTreeSecondLeafStart hY hY' x),
        hX₃.lowerLevelPoint c₃ (morseTreeThirdLeafStart hY' x)) :=
  (rfl)

/-- The components of the record of a tree broken at the root. -/
@[simp]
theorem rootRecord_apply (w : M × (ℝ × M)) :
    rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃ w =
      (w.1, w.2, hX₁.lowerLevelPoint c₁ (morseTreeFirstLeafStart hY w.2),
        hX₂.lowerLevelPoint c₂ (morseTreeSecondLeafStart hY hY' w.2),
        hX₃.lowerLevelPoint c₃ (morseTreeThirdLeafStart hY' w.2)) :=
  (rfl)

/-- The components of the record of a tree broken at the first leaf. -/
@[simp]
theorem firstLeafRecord_apply (w : (ℝ × M) × M) :
    firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃ w =
      (hX₀.upperLevelPoint c₀ w.1.2, w.1, w.2,
        hX₂.lowerLevelPoint c₂ (morseTreeSecondLeafStart hY hY' w.1),
        hX₃.lowerLevelPoint c₃ (morseTreeThirdLeafStart hY' w.1)) :=
  (rfl)

/-- The components of the record of a tree broken at the second leaf. -/
@[simp]
theorem secondLeafRecord_apply (w : (ℝ × M) × M) :
    secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃ w =
      (hX₀.upperLevelPoint c₀ w.1.2, w.1,
        hX₁.lowerLevelPoint c₁ (morseTreeFirstLeafStart hY w.1), w.2,
        hX₃.lowerLevelPoint c₃ (morseTreeThirdLeafStart hY' w.1)) :=
  (rfl)

/-- The components of the record of a tree broken at the third leaf. -/
@[simp]
theorem thirdLeafRecord_apply (w : (ℝ × M) × M) :
    thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂ w =
      (hX₀.upperLevelPoint c₀ w.1.2, w.1,
        hX₁.lowerLevelPoint c₁ (morseTreeFirstLeafStart hY w.1),
        hX₂.lowerLevelPoint c₂ (morseTreeSecondLeafStart hY hY' w.1), w.2) :=
  (rfl)

/-- A tree is determined by its record. -/
theorem treeRecord_injective :
    Injective (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃) :=
  fun _ _ h ↦ congrArg (fun u : M × (ℝ × M) × M × M × M ↦ u.2.1) h

/-- A rigid tree and a point of the trajectory broken at the root are determined by their record. -/
theorem rootRecord_injective : Injective (rootRecord hX₁ hX₂ hX₃ hY hY' c₁ c₂ c₃) :=
  fun _ _ h ↦ Prod.ext (congrArg (fun u : M × (ℝ × M) × M × M × M ↦ u.1) h)
    (congrArg (fun u : M × (ℝ × M) × M × M × M ↦ u.2.1) h)

/-- A rigid tree and a point of the trajectory broken at the first leaf are determined by their
record. -/
theorem firstLeafRecord_injective :
    Injective (firstLeafRecord hX₀ hX₂ hX₃ hY hY' c₀ c₂ c₃) :=
  fun _ _ h ↦ Prod.ext (congrArg (fun u : M × (ℝ × M) × M × M × M ↦ u.2.1) h)
    (congrArg (fun u : M × (ℝ × M) × M × M × M ↦ u.2.2.1) h)

/-- A rigid tree and a point of the trajectory broken at the second leaf are determined by their
record. -/
theorem secondLeafRecord_injective :
    Injective (secondLeafRecord hX₀ hX₁ hX₃ hY hY' c₀ c₁ c₃) :=
  fun _ _ h ↦ Prod.ext (congrArg (fun u : M × (ℝ × M) × M × M × M ↦ u.2.1) h)
    (congrArg (fun u : M × (ℝ × M) × M × M × M ↦ u.2.2.2.1) h)

/-- A rigid tree and a point of the trajectory broken at the third leaf are determined by their
record. -/
theorem thirdLeafRecord_injective :
    Injective (thirdLeafRecord hX₀ hX₁ hX₂ hY hY' c₀ c₁ c₂) :=
  fun _ _ h ↦ Prod.ext (congrArg (fun u : M × (ℝ × M) × M × M × M ↦ u.2.1) h)
    (congrArg (fun u : M × (ℝ × M) × M × M × M ↦ u.2.2.2.2) h)

variable {c₀ c₁ c₂ c₃} {p q r s : M}

/-- The components of the records of trees are continuous where the vertices lie on the unstable
and stable manifolds. -/
theorem continuousOn_treeRecord_components (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hc₀ : c₀ < f₀ p) (hc₁ : f₁ q < c₁) (hc₂ : f₂ r < c₂)
    (hc₃ : f₃ s < c₃) :
    ContinuousOn (fun y : ℝ × M ↦ hX₀.upperLevelPoint c₀ y.2) {y | y.2 ∈ hX₀.flow.unstableSet p} ∧
      ContinuousOn (fun y ↦ hX₁.lowerLevelPoint c₁ (morseTreeFirstLeafStart hY y))
        {y | morseTreeFirstLeafStart hY y ∈ hX₁.flow.stableSet q} ∧
      ContinuousOn (fun y ↦ hX₂.lowerLevelPoint c₂ (morseTreeSecondLeafStart hY hY' y))
        {y | morseTreeSecondLeafStart hY hY' y ∈ hX₂.flow.stableSet r} ∧
      ContinuousOn (fun y ↦ hX₃.lowerLevelPoint c₃ (morseTreeThirdLeafStart hY' y))
        {y | morseTreeThirdLeafStart hY' y ∈ hX₃.flow.stableSet s} :=
  ⟨(hX₀.continuousOn_upperLevelPoint hc₀).comp continuous_snd.continuousOn fun _ h ↦ h,
    (hX₁.continuousOn_lowerLevelPoint hf₁ hc₁).comp
      (continuous_morseTreeFirstLeafStart hY).continuousOn
      fun _ h ↦ h,
    (hX₂.continuousOn_lowerLevelPoint hf₂ hc₂).comp
      (continuous_morseTreeSecondLeafStart hY hY').continuousOn fun _ h ↦ h,
    (hX₃.continuousOn_lowerLevelPoint hf₃ hc₃).comp
      (continuous_morseTreeThirdLeafStart hY').continuousOn
      fun _ h ↦ h⟩

/-- The record of a tree depends continuously on the tree. -/
theorem continuousOn_treeRecord (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hc₀ : c₀ < f₀ p) (hc₁ : f₁ q < c₁) (hc₂ : f₂ r < c₂)
    (hc₃ : f₃ s < c₃) : ContinuousOn (treeRecord hX₀ hX₁ hX₂ hX₃ hY hY' c₀ c₁ c₂ c₃)
      (hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) := by
  obtain ⟨hU, hL₁, hL₂, hL₃⟩ := continuousOn_treeRecord_components hX₀ hX₁ hX₂ hX₃ hY hY' hf₁
    hf₂ hf₃ hc₀ hc₁ hc₂ hc₃
  have hm (z : ℝ × M) (hz : z ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s) :=
    mem_unstableSet_and_mem_stableSet_of_mem_morseTreeSlice hY hY' hz
  exact ((hU.mono fun z hz ↦ (hm z hz).1).prodMk (continuousOn_id.prodMk
    ((hL₁.mono fun z hz ↦ (hm z hz).2.1).prodMk ((hL₂.mono fun z hz ↦ (hm z hz).2.2.1).prodMk
      (hL₃.mono fun z hz ↦ (hm z hz).2.2.2))))).congr fun _ _ ↦ treeRecord_apply ..

end IsAdaptedPseudoGradient

end TauCeti
