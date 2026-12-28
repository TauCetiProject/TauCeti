/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Joints
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Axis-parallel lines of a grid

Over a nontrivial ring, a grid with coordinate set `S` determines one line for each choice of a
free coordinate and fixed values in `S` for all other coordinates. In dimension at least two,
a point is a joint of this family exactly when all its coordinates lie in `S`. Together with the
line count this gives the sharp exponent in the joints theorem.
-/

public section

open AffineSubspace

namespace Finset

variable {K σ : Type*} [Ring K] [Fintype σ]

open Classical in
/-- Lines parallel to a coordinate axis with all the fixed coordinates in `S`.
The free coordinate ranges over the entire ring. -/
noncomputable def axisParallelLines (S : Finset K) (σ : Type*) [Fintype σ] :
    Finset (AffineSubspace K (σ → K)) :=
  univ.image fun p : Σ i : σ, {j // j ≠ i} → S ↦
    mk' (fun j ↦ if h : j ≠ p.1 then (p.2 ⟨j, h⟩ : K) else 0) (Pi.spanSubset K {p.1})

open Classical in
/-- Enumerate the lines using the unique point with free coordinate zero as base point. -/
theorem axisParallelLines_def (S : Finset K) :
    S.axisParallelLines σ = univ.image fun p : Σ i : σ, {j // j ≠ i} → S ↦
      mk' (fun j ↦ if h : j ≠ p.1 then (p.2 ⟨j, h⟩ : K) else 0) (Pi.spanSubset K {p.1}) :=
  (rfl)

/-- A grid line is specified by its free coordinate and any point on it.
Only the other coordinates of that point must belong to `S`. -/
@[simp]
theorem mem_axisParallelLines {S : Finset K} {ℓ : AffineSubspace K (σ → K)} :
    ℓ ∈ S.axisParallelLines σ ↔
      ∃ (i : σ) (x : σ → K), (∀ j ≠ i, x j ∈ S) ∧ mk' x (Pi.spanSubset K {i}) = ℓ := by
  classical
  rw [axisParallelLines_def]
  constructor
  · intro h
    obtain ⟨⟨i, a⟩, -, rfl⟩ := mem_image.mp h
    refine ⟨i, _, ?_, rfl⟩
    intro j hj
    simp [hj]
  · rintro ⟨i, x, hx, rfl⟩
    refine mem_image.mpr ⟨⟨i, fun j ↦ ⟨x j, hx j j.property⟩⟩, mem_univ _, ?_⟩
    rw [mk'_eq_mk'_iff, vsub_eq_sub, Pi.mem_spanSubset_iff]
    intro j hj
    simp only [Set.mem_singleton_iff] at hj
    simp [hj]

/-- Every member of the grid family has one-dimensional direction. -/
theorem finrank_direction_of_mem_axisParallelLines [StrongRankCondition K] {S : Finset K}
    {ℓ : AffineSubspace K (σ → K)} (hℓ : ℓ ∈ S.axisParallelLines σ) :
    Module.finrank K ℓ.direction = 1 := by
  obtain ⟨i, _, _, rfl⟩ := mem_axisParallelLines.mp hℓ
  rw [direction_mk']
  simp

/-- Each coordinate contributes one line per choice of the remaining coordinates. -/
@[simp]
theorem card_axisParallelLines [Nontrivial K] (S : Finset K) :
    #(S.axisParallelLines σ) = Fintype.card σ * #S ^ (Fintype.card σ - 1) := by
  classical
  rw [axisParallelLines_def, card_image_of_injective, card_univ, Fintype.card_sigma]
  · simp
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    have hd := congrArg direction he
    simp only [direction_mk'] at hd
    have hij : i = j := by
      by_contra h
      have hv : Pi.single i (1 : K) ∈ Pi.spanSubset K {j} := by
        rw [← hd]
        simp [Pi.mem_spanSubset_iff, Pi.single_apply]
      simpa using Pi.mem_spanSubset_iff.mp hv i h
    subst j
    rw [mk'_eq_mk'_iff, vsub_eq_sub, Pi.mem_spanSubset_iff] at he
    suffices a = b by subst b; rfl
    funext k
    apply Subtype.ext
    simpa [k.property, sub_eq_zero] using he k k.property

/-- In dimension at least two the joints of the coordinate lines are exactly the grid.
Off the grid, only the direction of a coordinate outside `S` can occur. -/
@[simp]
theorem isJoint_axisParallelLines_iff [Nontrivial K] [Nontrivial σ] {S : Finset K}
    {x : σ → K} : (S.axisParallelLines σ).IsJoint x ↔ ∀ i, x i ∈ S := by
  classical
  rw [isJoint_iff]
  constructor
  · intro hx j
    by_contra hj
    obtain ⟨i, hi⟩ := exists_ne j
    have htop : Pi.spanSubset K {j} = ⊤ := by
      apply hx
      intro ℓ hℓ hxℓ
      obtain ⟨k, a, ha, rfl⟩ := mem_axisParallelLines.mp hℓ
      rw [direction_mk']
      suffices j = k by rw [this]
      by_contra h
      rw [mem_mk', vsub_eq_sub, Pi.mem_spanSubset_iff] at hxℓ
      have he := sub_eq_zero.mp (hxℓ j h)
      exact hj (he.symm ▸ ha j h)
    have hv : (1 : σ → K) ∈ Pi.spanSubset K {j} := by simp [htop]
    simpa using Pi.mem_spanSubset_iff.mp hv i hi
  · intro hx V hV
    refine top_unique ?_
    rw [← (Pi.basisFun K σ).span_eq, Submodule.span_le, Set.range_subset_iff]
    intro i
    have h := hV _ (mem_axisParallelLines.mpr ⟨i, x, fun j _ ↦ hx j, rfl⟩) (self_mem_mk' _ _)
    rw [direction_mk'] at h
    apply h
    simp [Pi.mem_spanSubset_iff, Pi.single_apply]

end Finset
