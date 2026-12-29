/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Labelling.AncestralWalk
public import TauCeti.Combinatorics.Tree.Plane.Labelling.ConditionedLaw
public import TauCeti.Combinatorics.Tree.Plane.Mirror
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The mirror image of a labelled plane tree

The mirror image of a labelled tree reverses the order of the children at every vertex and lets
every vertex keep its label. The depth-first walk around the mirror image is the reversed
depth-first walk around the tree, so the vertex visited at the time `k` becomes the vertex visited
at the time `2 * n - k`, with the same depth, the same label and the same ancestral labels.

This is taken as the definition: the walk of ancestral labels of the mirror image is the reversed
walk of the tree. The underlying plane tree is then `TauCeti.PlaneTree.mirror`.

Mirroring is an involution that preserves the uniform law on the trees with positive labels. It
exchanges what is known about a tree from its visits up to a time with what is known from its visits
after a time.

## Main definitions

* `TauCeti.LabelledTree.mirror x`: the mirror image of the labelled tree `x`.

## Main statements

* `TauCeti.LabelledTree.val_fst_mirror`: the underlying plane tree is the mirror image.
* `TauCeti.LabelledTree.mirror_involutive`: mirroring is an involution.
* `TauCeti.LabelledTree.visit_mirror`, `TauCeti.LabelledTree.ancestorLabel_mirror`: the visits and
  the ancestral labels of the mirror image.
* `TauCeti.LabelledTree.image_mirror_visitAtom`: the mirror images of the trees with prescribed
  visits at some times are the trees with prescribed visits at the reversed times.
* `TauCeti.LabelledTree.map_mirror_positiveLaw`: mirroring preserves the uniform law on the
  labelled trees with positive labels.

## References

* J.-F. Le Gall, *Geodesics in large planar maps and in the Brownian map*, Acta Math. 205 (2010),
  287–360, appendix, for the use of this symmetry.
  https://www.imo.universite-paris-saclay.fr/~jean-francois.le-gall/GeoFinal.pdf
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.PlaneTree TauCeti.Probability

namespace TauCeti.LabelledTree

variable {n i : ℕ}

private theorem existsUnique_mirror (x : LabelledTree n) :
    ∃! y : LabelledTree n, y.ancestralWalk = x.ancestralWalk.reverse :=
  existsUnique_ancestralWalk_eq
    (List.isChain_reverse.2 (x.isChain_ancestralWalk.imp fun _ _ h ↦ h.symm)) (by simp) (by simp)
    (by simp)

/-- The mirror image of a labelled tree: reverse the order of the children at every vertex and keep
the label of every vertex. It is the labelled tree whose walk of ancestral labels is the reversed
walk of the given tree. -/
noncomputable def mirror (x : LabelledTree n) : LabelledTree n := (existsUnique_mirror x).choose

/-- The walk of ancestral labels of the mirror image is the reversed walk. -/
@[simp] theorem ancestralWalk_mirror (x : LabelledTree n) :
    x.mirror.ancestralWalk = x.ancestralWalk.reverse :=
  (existsUnique_mirror x).choose_spec.1

/-- Mirroring a labelled tree twice recovers the tree. -/
@[simp] theorem mirror_mirror (x : LabelledTree n) : x.mirror.mirror = x :=
  ancestralWalk_injective (by simp)

/-- Mirroring is an involution. -/
theorem mirror_involutive : Function.Involutive (mirror : LabelledTree n → LabelledTree n) :=
  mirror_mirror

private theorem getElem_ancestralWalk_mirror (x : LabelledTree n) {k : ℕ} (hk : k ≤ 2 * n) :
    x.mirror.ancestralWalk[k]'(by simpa using Nat.lt_succ_of_le hk) =
      x.ancestralWalk[2 * n - k]'(by rw [length_ancestralWalk]; omega) := by
  simp

/-- The vertex visited at the time `k` around the mirror image has the depth and the label of the
vertex visited at the time `2 * n - k` around the tree. -/
theorem visit_mirror (x : LabelledTree n) (k : ℕ) : x.mirror.visit k = x.visit (2 * n - k) := by
  rcases le_or_gt k (2 * n) with hk | hk
  · have h := getElem_ancestralWalk_mirror x hk
    refine Prod.ext ?_ ?_
    · simpa only [length_ancestralWalk_getElem, Nat.add_right_cancel_iff] using
        congrArg List.length h
    · simpa only [getLast?_ancestralWalk_getElem, Option.some_inj] using congrArg List.getLast? h
  · rw [visit_of_le _ hk.le, Nat.sub_eq_zero_of_le hk.le, visit_zero]

/-- The ancestral labels at the time `k` around the mirror image are those at the time `2 * n - k`
around the tree. -/
theorem ancestorLabel_mirror (x : LabelledTree n) (k : ℕ) :
    x.mirror.ancestorLabel k = x.ancestorLabel (2 * n - k) := by
  funext j
  rcases le_or_gt (x.visit (2 * n - k)).1 j with hj | hj
  · rw [ancestorLabel_of_le x hj, ancestorLabel_of_le _ (by rwa [visit_mirror]), visit_mirror]
  · have hk : k ≤ 2 * n := by
      by_contra hk
      rw [Nat.sub_eq_zero_of_le (by omega), visit_zero] at hj
      exact Nat.not_lt_zero _ hj
    have h := getElem_ancestralWalk_mirror x hk
    rw [ancestralWalk_getElem, ancestralWalk_getElem, visit_mirror, List.map_inj_left] at h
    exact h j (List.mem_range.2 (Nat.lt_succ_of_lt hj))

/-- The underlying plane tree of the mirror image is the mirror image of the underlying tree. -/
@[simp] theorem val_fst_mirror (x : LabelledTree n) : x.mirror.val.1 = x.val.1.mirror := by
  have hw (y : LabelledTree n) : y.val.1.contour = y.ancestralWalk.map (List.length · - 1) := by
    rw [← map_length_contourAddresses, ancestralWalk_def, List.map_map]
    exact List.map_congr_left fun u _ ↦ by simp
  refine contour_injective ?_
  rw [contour_mirror, hw, hw, ancestralWalk_mirror, List.map_reverse]

/-- The labels of the mirror image have a property iff the labels of the tree have it. -/
theorem forall_mem_vertices_mirror_iff (x : LabelledTree n) (P : ℤ → Prop) :
    (∀ u ∈ x.mirror.val.1.vertices, P (x.mirror.val.2 u)) ↔
      ∀ u ∈ x.val.1.vertices, P (x.val.2 u) := by
  rw [forall_mem_vertices_iff_forall_visit, forall_mem_vertices_iff_forall_visit]
  refine ⟨fun h k hk ↦ ?_, fun h k _ ↦ ?_⟩
  · simpa [visit_mirror, Nat.sub_sub_self hk] using h (2 * n - k) (Nat.sub_le _ _)
  · simpa [visit_mirror] using h (2 * n - k) (Nat.sub_le _ _)

/-- The mirror image has positive labels iff the tree has positive labels. -/
theorem mirror_mem_positive_iff {x : LabelledTree n} :
    x.mirror ∈ positive n i ↔ x ∈ positive n i :=
  mem_positive_iff.trans <| (forall_mem_vertices_mirror_iff x (0 < (i : ℤ) + ·)).trans
    mem_positive_iff.symm

/-- The mirror images of the trees with positive labels are the trees with positive labels. -/
@[simp] theorem image_mirror_positive (n i : ℕ) : mirror '' positive n i = positive n i := by
  ext x
  rw [mirror_involutive.image_eq_preimage_symm, Set.mem_preimage, mirror_mem_positive_iff]

/-- A tree has the visits of `x` at the times `j, …, k` iff its mirror image has the visits of the
mirror image of `x` at the times `2 * n - k, …, 2 * n - j`. -/
theorem mirror_mem_visitAtom_iff {x y : LabelledTree n} {j k : ℕ} :
    y.mirror ∈ visitAtom (2 * n - k) (2 * n - j) x.mirror ↔ y ∈ visitAtom j k x := by
  simp only [mem_visitAtom, Set.mem_Icc, visit_mirror]
  refine ⟨fun h l hl ↦ ?_, fun h l hl ↦ ?_⟩
  · rcases le_or_gt l (2 * n) with hl' | hl'
    · simpa only [Nat.sub_sub_self hl'] using h (2 * n - l) ⟨by omega, by omega⟩
    · rw [visit_of_le _ hl'.le, visit_of_le _ hl'.le]
  · rcases le_or_gt j (2 * n) with hj | hj
    · exact h _ ⟨by omega, by omega⟩
    · rw [visit_of_le _ (by omega), visit_of_le _ (by omega)]

/-- The mirror images of the trees with the visits of `x` at the times `j, …, k` are the trees with
the visits of the mirror image of `x` at the times `2 * n - k, …, 2 * n - j`. -/
theorem image_mirror_visitAtom (x : LabelledTree n) (j k : ℕ) :
    mirror '' visitAtom j k x = visitAtom (2 * n - k) (2 * n - j) x.mirror := by
  ext y
  rw [mirror_involutive.image_eq_preimage_symm, Set.mem_preimage, ← mirror_mem_visitAtom_iff,
    mirror_mirror]

/-- **Mirroring preserves the uniform law on the labelled trees with positive labels.** -/
@[simp] theorem map_mirror_positiveLaw (n i : ℕ) :
    (positiveLaw n i).map mirror = positiveLaw n i := by
  rw [positiveLaw_def]
  have h := (mirror_involutive.injective.injOn (s := positive n i)).bijOn_image
  rw [image_mirror_positive] at h
  exact h.map_uniformOn

end TauCeti.LabelledTree
