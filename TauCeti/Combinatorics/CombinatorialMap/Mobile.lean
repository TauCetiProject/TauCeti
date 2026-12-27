/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
public import TauCeti.Combinatorics.CombinatorialMap.IsTree
public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Successor

/-!
# Labelled mobiles drawn as tree maps

A *labelled mobile* is a plane tree whose vertices are coloured by the parity of their depth: the
root is white, and the two ends of every edge have different colours. Its white vertices carry
integer labels, the root has label `0`, and around every black vertex the labels of its white
neighbours, read in cyclic rotation order, never drop by more than `1` from one neighbour to the
next (`TauCeti.CombinatorialMap.IsMobileMap`). Black vertices carry the junk label `0`, so a
labelling is determined by its values on the white vertices.

Drawn as a combinatorial map, the colour is a function `c` on the darts that is constant around
each vertex and changes along each edge, and a dart is white when its starting vertex is white.
The face permutation `φ = σ α` also changes colour, so the white corners of the single face are
visited in steps of two: for a white corner `d`, the next white corner along the contour is
`φ² d` (`TauCeti.CombinatorialMap.IsMobileMap.nextVisit_white`). The constraint at the black dart
`T.α d` compares the labels of two consecutive white neighbours of its vertex and therefore
rewrites as `ℓ d - 1 ≤ ℓ (φ² d)`
(`TauCeti.CombinatorialMap.IsMobileMap.sub_one_le_facePerm_facePerm`). This is the unit-drop
condition of `TauCeti.CombinatorialMap.IsUnitDrop` for the white corners
(`TauCeti.CombinatorialMap.IsMobileMap.isUnitDrop`).

## Main definitions

* `TauCeti.CombinatorialMap.IsMobileMap`: labelled mobiles drawn as tree maps.

## Main statements

* `TauCeti.CombinatorialMap.isMobileMap_transport_iff`: being a labelled mobile is preserved by
  transport along a bijection of the dart types.
* `TauCeti.CombinatorialMap.IsMobileMap.color_α_eq_not`: the two ends of an edge have opposite
  colours.
* `TauCeti.CombinatorialMap.IsMobileMap.color_facePerm`: the face permutation changes the colour.
* `TauCeti.CombinatorialMap.IsMobileMap.label_σ`,
  `TauCeti.CombinatorialMap.IsMobileMap.color_eq_of_vertexOf_eq`,
  `TauCeti.CombinatorialMap.IsMobileMap.apply_eq_of_vertexOf_eq`: the label and the colour are
  constant around vertices.
* `TauCeti.CombinatorialMap.IsMobileMap.nextVisit_white`: the next white corner after a white
  corner on the contour is that corner advanced by two face steps.
* `TauCeti.CombinatorialMap.IsMobileMap.sub_one_le_facePerm_facePerm`: the mobile constraint
  rewritten along the contour.
* `TauCeti.CombinatorialMap.IsMobileMap.isUnitDrop`: a labelled mobile satisfies the unit-drop
  condition for its white corners.

## References

* J.-F. Marckert and G. Miermont, *Invariance principles for random bipartite planar maps*,
  Ann. Probab. 35 (2007), 1642–1705, (8), p. 16 of arXiv:math/0504110v3.
* S. Janson and S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large
  face*, Ann. Probab. 43 (2015), 1045–1081, (2.1), p. 6 of arXiv:1212.5072v2, for the labels of a
  mobile.
-/

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} [Finite D]

/-- A *labelled mobile map* on a finite dart type: the map is a tree, the function `c` is a proper
2-colouring of the vertices, with `true` for white and `false` for black: it is constant around
each vertex, differs at the two ends of every edge, and is white at the root. The integer labels
`ℓ` vanish at the root, are constant around white vertices, vanish on black darts, and do not drop
by more than `1` from one white neighbour of a black vertex to the next in clockwise rotation
order. A dart is white when its starting vertex is white. -/
@[mk_iff]
structure IsMobileMap (T : CombinatorialMap D) (c : D → Bool) (ℓ : D → ℤ) (r : D) : Prop where
  /-- The map is a tree. -/
  isTree : T.IsTree
  /-- The colour is constant around each vertex. -/
  color_σ : ∀ d, c (T.σ d) = c d
  /-- The two darts of an edge have different colours. -/
  color_α : ∀ d, c (T.α d) ≠ c d
  /-- The root dart is white. -/
  color_root : c r = true
  /-- The label is constant around each white vertex. -/
  apply_σ : ∀ d, c d = true → ℓ (T.σ d) = ℓ d
  /-- Black darts carry the junk label `0`. -/
  apply_black : ∀ d, c d = false → ℓ d = 0
  /-- The root has label `0`. -/
  apply_root : ℓ r = 0
  /-- Around a black vertex, the next white neighbour in the rotation has label at least the
  previous one minus `1`. -/
  sub_one_le : ∀ d, c d = false → ℓ (T.α d) - 1 ≤ ℓ (T.α (T.σ d))

/-- Being a labelled mobile is preserved by transport along a bijection of the dart types, with
the colour, the labels and the root read through the bijection. -/
@[simp]
theorem isMobileMap_transport_iff {D' : Type*} [Finite D'] (T : CombinatorialMap D)
    (e : D ≃ D') {c : D' → Bool} {ℓ : D' → ℤ} {r : D'} :
    IsMobileMap (T.transport e) c ℓ r ↔ IsMobileMap T (c ∘ e) (ℓ ∘ e) (e.symm r) := by
  simp [isMobileMap_iff, e.symm.surjective.forall]

namespace IsMobileMap

variable {T : CombinatorialMap D} {c : D → Bool} {ℓ : D → ℤ} {r : D}

/-- The two ends of an edge have opposite colours. -/
theorem color_α_eq_not (h : IsMobileMap T c ℓ r) (d : D) : c (T.α d) = !c d :=
  Bool.eq_not.2 (h.color_α d)

/-- The face permutation changes the colour of a dart: it sends a white dart to a black one and a
black dart to a white one. -/
theorem color_facePerm (h : IsMobileMap T c ℓ r) (d : D) :
    c (T.facePerm d) = !c d :=
  TauCeti.CombinatorialMap.color_facePerm T h.color_σ h.color_α d

/-- Two darts with the same starting vertex have the same colour. -/
theorem color_eq_of_vertexOf_eq (h : IsMobileMap T c ℓ r) {d d' : D}
    (hV : T.vertexOf d = T.vertexOf d') : c d = c d' :=
  (T.vertexOf_eq_vertexOf_iff.1 hV).apply_eq_of_apply_eq h.color_σ

/-- The label is constant around each vertex: a white dart keeps its label under `σ`, while a
black dart carries the junk label `0`. -/
theorem label_σ (h : IsMobileMap T c ℓ r) (d : D) : ℓ (T.σ d) = ℓ d := by
  cases hc : c d with
  | true => exact h.apply_σ d hc
  | false =>
    rw [h.apply_black d hc, h.apply_black (T.σ d) (by rw [h.color_σ, hc])]

/-- Two darts at the same vertex have the same label. -/
theorem apply_eq_of_vertexOf_eq (h : IsMobileMap T c ℓ r) {d d' : D}
    (hV : T.vertexOf d = T.vertexOf d') : ℓ d = ℓ d' :=
  (T.vertexOf_eq_vertexOf_iff.1 hV).apply_eq_of_apply_eq h.label_σ

/-- **The next white corner of a mobile.** For a white dart `d`, the next white corner of the
face of `d` is `T.facePerm (T.facePerm d)`: the first face step crosses the edge of `d` and turns
around the black vertex reached, giving a black dart; the second crosses the edge of that dart and
turns around the white vertex reached, giving a white dart. This includes the degenerate case in
which `T.facePerm (T.facePerm d) = d`, since a return to `d` at time `2` is the next visit to the
white corners. -/
theorem nextVisit_white (h : IsMobileMap T c ℓ r) (d : D) (hd : c d = true) :
    nextVisit T.facePerm {x | c x = true} d =
      some (T.facePerm (T.facePerm d)) := by
  have hφ : c (T.facePerm d) = false := by
    rw [h.color_facePerm d, hd]
    rfl
  have hφ₂ : c (T.facePerm (T.facePerm d)) = true := by
    rw [h.color_facePerm, hφ]
    rfl
  have hstep : nextVisit T.facePerm {x | c x = true} (T.facePerm d) =
      some (T.facePerm (T.facePerm d)) :=
    nextVisit_of_apply_mem (by simpa using hφ₂)
  have hno : ∀ i, 0 < i → i ≤ 1 → T.facePerm^[i] d ∉ {x | c x = true} := by
    intro i hi hi1
    obtain rfl : i = 1 := by omega
    simpa [Function.iterate_one, facePerm_apply] using hφ
  have hiter := nextVisit_iterate (T := T.facePerm) (A := {x | c x = true})
    (x := d) (n := 1) hno
  simpa only [Function.iterate_one] using hiter.symm.trans hstep

/-- **The mobile constraint along the contour.** For every dart `d`, the label of
`T.facePerm (T.facePerm d)` is at least `ℓ d - 1`. For a white dart `d`, this compares consecutive
white neighbours of a black vertex. -/
theorem sub_one_le_facePerm_facePerm (h : IsMobileMap T c ℓ r) (d : D) :
    ℓ d - 1 ≤ ℓ (T.facePerm (T.facePerm d)) := by
  cases hd : c d with
  | true =>
    have hblack : c (T.α d) = false := by
      rw [h.color_α_eq_not d, hd]
      rfl
    have hl := h.sub_one_le (T.α d) hblack
    simp only [T.α_α] at hl
    rw [facePerm_apply, facePerm_apply, h.label_σ (T.α (T.σ (T.α d)))]
    exact hl
  | false =>
    have hblack : c (T.facePerm (T.facePerm d)) = false := by
      rw [h.color_facePerm, h.color_facePerm, hd]
      rfl
    rw [h.apply_black d hd, h.apply_black (T.facePerm (T.facePerm d)) hblack]
    omega

/-- **The mobile constraint is the unit-drop condition for the white corners.** A labelled
mobile satisfies the unit-drop condition of `TauCeti.CombinatorialMap.IsUnitDrop` for the set of
white darts. -/
theorem isUnitDrop (h : IsMobileMap T c ℓ r) : T.IsUnitDrop ℓ {d | c d = true} := by
  rw [isUnitDrop_iff]
  intro d hd d' hnext
  rw [h.nextVisit_white d (by simpa using hd)] at hnext
  obtain rfl := Option.some.inj hnext
  exact h.sub_one_le_facePerm_facePerm d

end IsMobileMap

end CombinatorialMap

end TauCeti
