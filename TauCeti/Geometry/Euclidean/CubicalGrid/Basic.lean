/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Instances.ZMultiples

/-!
# The skeleta of a cubical grid

The cubical grid of side `ε` in `ℝⁿ` has the cubes `∏ᵢ [ε zᵢ, ε (zᵢ + 1)]`, `z ∈ ℤⁿ`. Its
`j`-skeleton consists of the points with at least `n - j` coordinates in `εℤ`.

## Main declarations

* `TauCeti.gridSkeleton ε j`: the `j`-skeleton, with `TauCeti.gridSkeleton_mono`
  and `TauCeti.isClosed_gridSkeleton`.
* `TauCeti.gridCoords ε y`: the coordinates of `y` in `εℤ`, with
  `TauCeti.mem_gridSkeleton_iff_le_card_gridCoords`.

## References

* H. Federer, *Geometric Measure Theory*, 4.2.6–4.2.9 (the cubical subdivision of `ℝⁿ`).
-/

public section

namespace TauCeti

variable {n : ℕ}

/-- The **`j`-skeleton of the cubical grid of side `ε`** in `ℝⁿ`: the points at least `n - j` of
whose coordinates are multiples of `ε`. It contains every closed grid cube of
dimension `j` (`TauCeti.dsupport_gridCubeCurrent_subset_gridSkeleton`). -/
def gridSkeleton (ε : ℝ) (j : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ S : Finset (Fin n), n ≤ j + S.card ∧ ∀ i ∈ S, y i ∈ AddSubgroup.zmultiples ε}

@[simp]
theorem mem_gridSkeleton {ε : ℝ} {j : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ gridSkeleton ε j ↔
      ∃ S : Finset (Fin n), n ≤ j + S.card ∧ ∀ i ∈ S, y i ∈ AddSubgroup.zmultiples ε :=
  Iff.rfl

open Classical in
/-- The **grid coordinates** of `y`: the coordinates of `y` that are multiples of `ε`. They are
the canonical witness for membership of `y` in the skeleta of the grid of side `ε`
(`TauCeti.mem_gridSkeleton_iff_le_card_gridCoords`). -/
noncomputable def gridCoords (ε : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ y i ∈ AddSubgroup.zmultiples ε

@[simp]
theorem mem_gridCoords {ε : ℝ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ gridCoords ε y ↔ y i ∈ AddSubgroup.zmultiples ε := by
  simp [gridCoords]

/-- Every set of coordinates of `y` that are multiples of `ε` is contained in the grid coordinates
of `y`. -/
theorem subset_gridCoords {ε : ℝ} {y : EuclideanSpace ℝ (Fin n)} {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, y i ∈ AddSubgroup.zmultiples ε) : S ⊆ gridCoords ε y :=
  fun i hi ↦ mem_gridCoords.2 (hS i hi)

/-- A point lies in the `j`-skeleton exactly when at least `n - j` of its coordinates are
multiples of `ε`: its grid coordinates are the canonical witness. -/
theorem mem_gridSkeleton_iff_le_card_gridCoords {ε : ℝ} {j : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ gridSkeleton ε j ↔ n ≤ j + (gridCoords ε y).card :=
  ⟨fun ⟨_, hS, hSy⟩ ↦ hS.trans (Nat.add_le_add_left (Finset.card_le_card (subset_gridCoords hSy))
      j),
    fun h ↦ ⟨_, h, fun _ ↦ mem_gridCoords.1⟩⟩

/-- The skeleta of a grid increase with the dimension. -/
theorem gridSkeleton_mono (ε : ℝ) :
    Monotone (gridSkeleton ε : ℕ → Set (EuclideanSpace ℝ (Fin n))) := by
  rintro j j' h y ⟨S, hS, hy⟩
  exact ⟨S, by omega, hy⟩

/-- The skeleta of a grid are closed. -/
theorem isClosed_gridSkeleton (ε : ℝ) (j : ℕ) :
    IsClosed (gridSkeleton ε j : Set (EuclideanSpace ℝ (Fin n))) := by
  have h : (gridSkeleton ε j : Set (EuclideanSpace ℝ (Fin n))) =
      ⋃ S ∈ {S : Finset (Fin n) | n ≤ j + S.card},
        ⋂ i ∈ S, {y | y i ∈ (AddSubgroup.zmultiples ε : Set ℝ)} := by
    ext y
    simp
  rw [h]
  refine (Set.toFinite _).isClosed_biUnion fun S _ ↦ isClosed_biInter fun i _ ↦ ?_
  exact AddSubgroup.isClosed_of_discreteTopology.preimage (PiLp.continuous_apply 2 _ i)

end TauCeti
