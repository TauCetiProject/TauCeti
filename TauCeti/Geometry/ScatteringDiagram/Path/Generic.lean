/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Normed.Affine.Generic
public import TauCeti.Geometry.ScatteringDiagram.SingularSupport

/-!
# Transverse segments from allowed wall endpoints

For a countable family of codimension-one polyhedra, countably many endpoints off
all walls can be joined to a freely chosen vertex by segments transverse to every
wall. The vertex lies off every wall and may be chosen in any nonempty open set.
The full affine lines avoid the actual singular support.

Adapted from `Mei/Geometry/Convex/Polyhedron/GenericPath.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`a79c57178cc83666fc244ca6e6eeaa722e9b8bc7` (Apache 2.0).
Original copyright (c) 2026 Mei contributors; original author: Codex.
-/

public section

open Set AffineSubspace

namespace TauCeti

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For countably many endpoints outside a countable family of walls, a vertex can be chosen
in any nonempty open set so that it avoids all walls, every segment direction
is transverse to every wall, and all full affine lines avoid actual singular support.

The endpoints need not avoid the affine subspaces covering singular support. -/
theorem exists_mem_open_transverse_lineMaps {α : Type*} [Countable ι] [Countable α]
    (W : ι → Set V) (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (x : α → V) (hx : ∀ a i, x a ∉ W i)
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, (∀ i, z ∉ W i) ∧
      (∀ a i, z - x a ∉ (affineSpan ℝ (W i)).direction) ∧
      ∀ a (t : ℝ), AffineMap.lineMap (x a) z t ∉ singularSupport W := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨z, hz⟩ := hne
    exact ⟨z, hz, by simp, by simp, by simp [mem_singularSupport]⟩
  let : FiniteDimensional ℝ V := .of_finrank_pos (by
    have := hdim (Classical.arbitrary ι)
    omega)
  obtain ⟨S, hcount, hcover, hS⟩ := exists_countable_singularSupport_cover W hpoly hdim
  let : Countable S := hcount.to_subtype
  let A : ι ⊕ (α × ι) → AffineSubspace ℝ V := Sum.elim
    (fun i => affineSpan ℝ (W i))
    (fun (a, i) => mk' (x a) (affineSpan ℝ (W i)).direction)
  have hA : ∀ i, A i ≠ ⊤ := by
    rintro (i | ⟨a, i⟩)
    · exact (affineSpan ℝ (W i)).ne_top_of_finrank_direction_add_one_eq (hdim i)
    · apply (mk' (x a) (affineSpan ℝ (W i)).direction).ne_top_of_finrank_direction_add_one_eq
      rw [direction_mk']
      exact hdim i
  have hcover' : singularSupport W ⊆ ⋃ k : S, (k.val : Set V) := by
    intro p hp
    obtain ⟨B, hB, hpB⟩ := Set.mem_iUnion₂.mp (hcover hp)
    exact Set.mem_iUnion.mpr ⟨⟨B, hB⟩, hpB⟩
  have hxE (a : α) : x a ∉ singularSupport W := by
    intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (singularSupport_subset_iUnion W
      (fun i => (hpoly i).isClosed) hp)
    exact hx a i hi
  obtain ⟨z, hzU, hzA, hzE⟩ := AffineSubspace.exists_mem_open_lineMaps_avoid_set
    (fun k : S => k.val) (fun k => hS k.val k.property) A hA hcover' x hxE hU hne
  refine ⟨z, hzU, ?_, ?_, hzE⟩
  · intro i hzi
    exact hzA (.inl i) (subset_affineSpan ℝ (W i) hzi)
  · intro a i
    simpa only [A, Sum.elim_inr, mem_mk', vsub_eq_sub] using hzA (.inr (a, i))

end TauCeti
