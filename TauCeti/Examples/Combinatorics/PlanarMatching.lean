/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.Basic

/-!
# Regression examples: planar matchings as noncrossing pair partitions

These examples evaluate `TauCeti.PerfectMatching.noncrossingPairingEquiv`, which sends a planar
matching to the noncrossing partition whose blocks are its arcs, on six and on four points, and
compare rotation on the two sides.

* On six points, the matching with arcs `{0, 1}`, `{2, 5}`, `{3, 4}` rotates to the one with arcs
  `{1, 2}`, `{0, 3}`, `{4, 5}`, and its partition rotates to the partition with those blocks. The
  inverse rotation gives `{0, 5}`, `{1, 4}`, `{2, 3}` instead, on both sides, so the example fixes
  the direction of both rotations.
* On four points, the crossing pairing `{0, 2}`, `{1, 3}` is a perfect matching whose partition is
  not noncrossing. The two planar matchings, with arcs `{0, 3}`, `{1, 2}` and `{0, 1}`, `{2, 3}`,
  are the only ones, and rotation exchanges their partitions.
-/

public section

open Equiv Finset TauCeti.PerfectMatching

namespace TauCeti.Examples.PlanarMatching

/-! ### Six points -/

/-- The planar matching of six points with arcs `{0, 1}`, `{2, 5}`, `{3, 4}`. -/
def sixPoints : PlanarMatching 6 :=
  ⟨⟨swap 0 1 * swap 2 5 * swap 3 4, by decide⟩, by decide⟩

-- The blocks of its partition are its arcs.
example : (noncrossingPairingEquiv sixPoints).val.val.parts = {{0, 1}, {2, 5}, {3, 4}} := by
  rw [noncrossingPairingEquiv_apply_coe, parts_toFinpartition]
  decide

-- Rotating the matching moves each arc one step up.
example : (PlanarMatching.rotate 6 sixPoints).val.val = swap 1 2 * swap 0 3 * swap 4 5 := by
  rw [PlanarMatching.coe_rotate_apply, congr_val]
  decide

-- The partition of the rotated matching has the rotated arcs as blocks.
example : (noncrossingPairingEquiv (PlanarMatching.rotate 6 sixPoints)).val.val.parts =
    {{0, 3}, {1, 2}, {4, 5}} := by
  rw [noncrossingPairingEquiv_apply_coe, parts_toFinpartition, PlanarMatching.coe_rotate_apply,
    congr_val]
  decide

-- Rotating the partition gives the same blocks.
example : (NoncrossingPartition.rotate 6 (noncrossingPairingEquiv sixPoints).val).val.parts =
    {{0, 3}, {1, 2}, {4, 5}} := by
  rw [NoncrossingPartition.parts_rotate, noncrossingPairingEquiv_apply_coe, parts_toFinpartition]
  decide

-- The inverse rotation gives other blocks, the same ones for the matching and for the partition.
example : (noncrossingPairingEquiv ((PlanarMatching.rotate 6).symm sixPoints)).val.val.parts =
    {{0, 5}, {1, 4}, {2, 3}} := by
  rw [noncrossingPairingEquiv_apply_coe, parts_toFinpartition, PlanarMatching.coe_rotate_symm_apply,
    congr_val]
  decide

example :
    ((NoncrossingPartition.rotate 6).symm (noncrossingPairingEquiv sixPoints).val).val.parts =
      {{0, 5}, {1, 4}, {2, 3}} := by
  rw [NoncrossingPartition.parts_rotate_symm, noncrossingPairingEquiv_apply_coe,
    parts_toFinpartition]
  decide

/-! ### Four points -/

/-- The crossing pairing of four points, with arcs `{0, 2}`, `{1, 3}`. -/
def crossing : PerfectMatching (Fin 4) := ⟨swap 0 2 * swap 1 3, by decide⟩

-- The crossing pairing is a pair partition, but not a noncrossing one.
example : crossing.toFinpartition.parts = {{0, 2}, {1, 3}} ∧ crossing.toFinpartition.IsPairing ∧
    ¬ crossing.toFinpartition.IsNoncrossing := by
  refine ⟨?_, crossing.isPairing_toFinpartition, ?_⟩
  · rw [parts_toFinpartition]
    decide
  · rw [isNoncrossing_toFinpartition_iff]
    decide

/-- The side-by-side planar matching of four points, with arcs `{0, 1}`, `{2, 3}`. -/
def sideBySide : PlanarMatching 4 := ⟨⟨swap 0 1 * swap 2 3, by decide⟩, by decide⟩

-- The nested matching `PlanarMatching.nested 2` has arcs `{0, 3}`, `{1, 2}`.
example : (PlanarMatching.nested 2).val.val = swap 0 3 * swap 1 2 := by
  rw [PlanarMatching.nested_val]
  decide

-- These are the only planar matchings of four points.
example : (univ : Finset (PlanarMatching 4)) = {PlanarMatching.nested 2, sideBySide} := by
  refine (eq_univ_iff_forall.2 fun x ↦ ?_).symm
  have h : x.val.val = Fin.revPerm ∨ x = sideBySide := by decide +revert
  rw [mem_insert, mem_singleton]
  exact h.imp_left fun h ↦ PlanarMatching.ext fun a ↦ by rw [h, PlanarMatching.nested_val]

/-- Rotation takes the nested matching to the side-by-side one. -/
theorem rotate_nested_two :
    PlanarMatching.rotate 4 (PlanarMatching.nested 2) = sideBySide := by
  apply Subtype.ext
  rw [PlanarMatching.coe_rotate_apply]
  apply Subtype.ext
  rw [congr_val, PlanarMatching.nested_val]
  decide

/-- Rotation takes the side-by-side matching to the nested one. -/
theorem rotate_sideBySide :
    PlanarMatching.rotate 4 sideBySide = PlanarMatching.nested 2 := by
  apply Subtype.ext
  rw [PlanarMatching.coe_rotate_apply]
  apply Subtype.ext
  rw [congr_val, PlanarMatching.nested_val]
  decide

-- Their partitions have the blocks `{0, 3}`, `{1, 2}` and `{0, 1}`, `{2, 3}`.
example : (noncrossingPairingEquiv (PlanarMatching.nested 2)).val.val.parts =
      {{0, 3}, {1, 2}} ∧
    (noncrossingPairingEquiv sideBySide).val.val.parts = {{0, 1}, {2, 3}} := by
  simp only [noncrossingPairingEquiv_apply_coe, parts_toFinpartition, PlanarMatching.nested_val]
  decide

-- Rotation of noncrossing partitions exchanges those two partitions.
example : NoncrossingPartition.rotate 4
        (noncrossingPairingEquiv (PlanarMatching.nested 2)).val =
      (noncrossingPairingEquiv sideBySide).val ∧
    NoncrossingPartition.rotate 4 (noncrossingPairingEquiv sideBySide).val =
      (noncrossingPairingEquiv (PlanarMatching.nested 2)).val := by
  have h₁ := congrArg Subtype.val (noncrossingPairingEquiv_rotate (PlanarMatching.nested 2))
  have h₂ := congrArg Subtype.val (noncrossingPairingEquiv_rotate sideBySide)
  rw [rotate_nested_two] at h₁
  rw [rotate_sideBySide] at h₂
  exact ⟨h₁.symm, h₂.symm⟩

-- They are the only noncrossing pair partitions of four points.
example (P : NoncrossingPartition (univ : Finset (Fin 4))) (hP : P.val.IsPairing) :
    P.val.parts = {{0, 3}, {1, 2}} ∨ P.val.parts = {{0, 1}, {2, 3}} := by
  obtain ⟨x, hx⟩ := noncrossingPairingEquiv.surjective ⟨P, hP⟩
  have hP : P.val = x.val.toFinpartition := by
    rw [← noncrossingPairingEquiv_apply_coe, hx]
  rw [hP, parts_toFinpartition]
  clear hx hP
  decide +revert

end TauCeti.Examples.PlanarMatching
