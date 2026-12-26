/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.AddCircle.Annulus
import Mathlib.Topology.Order.Separable
import TauCeti.Topology.Order.OrderEmbedding

/-!
# The vertical part of a region of the strip, and what hangs off it

Let `U` be an open connected region of the strip `ℝ × Y` containing the bottom line `y = ⊥`, where
`Y` is an interval of `ℝ` with a least element. The *vertical part* of `U` (`TauCeti.verticalPart`)
is the set of points reached from the bottom line by a vertical segment inside `U`. Suppose that
each vertical column `{x} × [⊥, h)` of the vertical part separates its two sides in `U`
(`TauCeti.HasSeparatingVerticals`), as happens when `U` is simply connected and no whole vertical
lies in `U`. Then every point of `U` outside the vertical part hangs off exactly one column, from
one of its two sides. This gives the decomposition of `U` in A. Fathi's proof of Birkhoff's theorem
on invariant regions of twist maps (Appendice to Herman (1983)): `U` is the disjoint union of its
vertical part, its *right part* `TauCeti.rightPart U` and its *left part* `TauCeti.leftPart U`. The
right part consists of the components of `U` minus the closure of the vertical part which lie to the
right of the vertical segment that cuts them off, together with these segments, and the left part is
its mirror image.

The components themselves are not used. For a point `p` and an abscissa `x`, the point is on the
left or on the right of the column at `x`, according to the side of the bottom line to which it can
be connected in `U` without crossing that column (`TauCeti.leftSide`, `TauCeti.rightSide`). For `p`
outside the vertical part this is a Dedekind cut of `ℝ`, whose value `c` is the abscissa of the
column off which `p` hangs; `p` belongs to the right part when it is on the left of the column at
`c`, since a path from the bottom line then reaches it through columns at abscissas `x < c`.

The interval enters as a linear order `Y` with its order topology and an order embedding
`j : Y ↪o ℝ` with order-connected range, as in `TauCeti.Dynamics.Annulus.Sides`.

## Main definitions

* `TauCeti.verticalPart U`: the points reached from the bottom line by vertical segments in `U`.
* `TauCeti.leftSide U x`, `TauCeti.rightSide U x`: the points of `U` on the left and on the right
  of the column at `x`.
* `TauCeti.HasSeparatingVerticals U`: `U` is open, preconnected, contains the bottom line, and each
  column separates its two sides.
* `TauCeti.rightPart U`, `TauCeti.leftPart U`: the points of `U` hanging off the vertical part to
  the right and to the left.

## Main results

* `TauCeti.HasSeparatingVerticals.eq_union`,
  `TauCeti.HasSeparatingVerticals.disjoint_rightPart_leftPart`: `U` is the disjoint union of its
  vertical, right and left parts.
* `TauCeti.HasSeparatingVerticals.exists_nhds_of_mem_rightPart`: near a point `p` of the right part,
  either every point is in the right part, or `p` is on a vertical boundary segment: the points on
  its left are in the vertical part, and the others are in the right part.
* `TauCeti.rightPart_preimage_stripReflection`,
  `TauCeti.HasSeparatingVerticals.preimage_stripReflection`: the reflection `(x, y) ↦ (-x, y)`
  exchanges the right and the left part, and preserves regions with separating verticals.

## References

* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, Vol. 1,
  Astérisque 103-104, 1983, Appendice au Chapitre I (A. Fathi), Théorème de Birkhoff.
-/

public section

open Function Set Filter
open scoped Topology

namespace TauCeti

variable {Y : Type*} [LinearOrder Y]

section Defs

variable {U V : Set (ℝ × Y)} {x x' : ℝ} {p q : ℝ × Y}

/-- The **vertical part** of a region `U` of the strip `ℝ × Y`: the points `(x, y)` such that the
whole vertical segment below `(x, y)` lies in `U`. When `Y` has a least element, these are the
points reached from the bottom line by vertical segments in `U`. -/
def verticalPart (U : Set (ℝ × Y)) : Set (ℝ × Y) :=
  {p | ∀ y ≤ p.2, (p.1, y) ∈ U}

@[simp]
theorem mem_verticalPart_iff : p ∈ verticalPart U ↔ ∀ y ≤ p.2, (p.1, y) ∈ U := Iff.rfl

/-- The vertical part of `U` is contained in `U`. -/
theorem verticalPart_subset : verticalPart U ⊆ U := fun p hp ↦ hp p.2 le_rfl

/-- The vertical part is closed under moving down. -/
theorem mk_mem_verticalPart_of_le {y y' : Y} (h : (x, y) ∈ verticalPart U) (hy : y' ≤ y) :
    (x, y') ∈ verticalPart U := fun z hz ↦ h z (hz.trans hy)

/-- The column of the vertical part of `U` at the abscissa `x`. -/
def verticalColumn (U : Set (ℝ × Y)) (x : ℝ) : Set (ℝ × Y) :=
  {p | p ∈ verticalPart U ∧ p.1 = x}

@[simp]
theorem mem_verticalColumn_iff : p ∈ verticalColumn U x ↔ p ∈ verticalPart U ∧ p.1 = x := Iff.rfl

variable [TopologicalSpace Y] [OrderBot Y]

/-- The points of `U` in the connected component, in `U` minus the column at `x`, of a point
`(t, ⊥)` of the bottom line with `t ∈ S`. The two sides of the column are the cases `S = Iio x` and
`S = Ioi x`. -/
private noncomputable def side (U : Set (ℝ × Y)) (x : ℝ) (S : Set ℝ) : Set (ℝ × Y) :=
  ⋃ t ∈ S, connectedComponentIn (U \ verticalColumn U x) (t, ⊥)

private theorem mem_side_iff {S : Set ℝ} : p ∈ side U x S ↔
    ∃ K ⊆ U \ verticalColumn U x, IsPreconnected K ∧ p ∈ K ∧ ∃ t ∈ S, (t, ⊥) ∈ K := by
  refine mem_iUnion₂.trans ⟨?_, ?_⟩
  · rintro ⟨t, ht, hp⟩
    exact ⟨_, connectedComponentIn_subset _ _, isPreconnected_connectedComponentIn, hp, t, ht,
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨p, hp⟩)⟩
  · rintro ⟨K, hKU, hK, hpK, t, ht, htK⟩
    exact ⟨t, ht, hK.subset_connectedComponentIn htK hKU hpK⟩

private theorem side_subset {S : Set ℝ} : side U x S ⊆ U \ verticalColumn U x :=
  iUnion₂_subset fun _ _ ↦ connectedComponentIn_subset _ _

private theorem subset_side {S : Set ℝ} {K : Set (ℝ × Y)} (hK : IsPreconnected K)
    (hKU : K ⊆ U \ verticalColumn U x) (hpK : p ∈ K) (hp : p ∈ side U x S) : K ⊆ side U x S := by
  obtain ⟨t, ht, hp⟩ := mem_iUnion₂.1 hp
  refine subset_iUnion₂_of_subset t ht ?_
  rw [connectedComponentIn_eq hp]
  exact hK.subset_connectedComponentIn hpK hKU

/-- A continuous map which respects the regions, the columns and the bottom lines maps a side of one
column into the corresponding side of the other. -/
private theorem apply_mem_side {f : ℝ × Y → ℝ × Y} (hf : Continuous f)
    (hfU : MapsTo f (U \ verticalColumn U x) (V \ verticalColumn V x')) {S S' : Set ℝ}
    (hS : ∀ t ∈ S, ∃ t' ∈ S', f (t, ⊥) = (t', ⊥)) (hp : p ∈ side U x S) : f p ∈ side V x' S' := by
  obtain ⟨t, ht, hp⟩ := mem_iUnion₂.1 hp
  obtain ⟨t', ht', h⟩ := hS t ht
  refine mem_iUnion₂.2 ⟨t', ht', h ▸ connectedComponentIn_mono _ hfU.image_subset ?_⟩
  exact hf.continuousOn.image_connectedComponentIn_subset
    (connectedComponentIn_nonempty_iff.1 ⟨p, hp⟩) (mem_image_of_mem f hp)

/-- The points of `U` **on the left** of the column at `x`: those lying, with a point `(t, ⊥)` of
the bottom line with `t < x`, in a preconnected subset of `U` that does not meet the column. -/
noncomputable def leftSide (U : Set (ℝ × Y)) (x : ℝ) : Set (ℝ × Y) := side U x (Iio x)

/-- The points of `U` **on the right** of the column at `x`: those lying, with a point `(t, ⊥)` of
the bottom line with `x < t`, in a preconnected subset of `U` that does not meet the column. -/
noncomputable def rightSide (U : Set (ℝ × Y)) (x : ℝ) : Set (ℝ × Y) := side U x (Ioi x)

theorem mem_leftSide_iff : p ∈ leftSide U x ↔
    ∃ K ⊆ U \ verticalColumn U x, IsPreconnected K ∧ p ∈ K ∧ ∃ t < x, (t, ⊥) ∈ K := mem_side_iff

theorem mem_rightSide_iff : p ∈ rightSide U x ↔
    ∃ K ⊆ U \ verticalColumn U x, IsPreconnected K ∧ p ∈ K ∧ ∃ t > x, (t, ⊥) ∈ K := mem_side_iff

theorem leftSide_subset : leftSide U x ⊆ U \ verticalColumn U x := side_subset

theorem rightSide_subset : rightSide U x ⊆ U \ verticalColumn U x := side_subset

/-- A preconnected subset of `U` that does not meet the column at `x` and contains a point on its
left lies on its left. -/
theorem subset_leftSide {K : Set (ℝ × Y)} (hK : IsPreconnected K)
    (hKU : K ⊆ U \ verticalColumn U x) (hpK : p ∈ K) (hp : p ∈ leftSide U x) :
    K ⊆ leftSide U x := subset_side hK hKU hpK hp

/-- A preconnected subset of `U` that does not meet the column at `x` and contains a point on its
right lies on its right. -/
theorem subset_rightSide {K : Set (ℝ × Y)} (hK : IsPreconnected K)
    (hKU : K ⊆ U \ verticalColumn U x) (hpK : p ∈ K) (hp : p ∈ rightSide U x) :
    K ⊆ rightSide U x := subset_side hK hKU hpK hp

/-- The **right part** of `U`: the points of `U` outside its vertical part which hang to the right
of a column. They are on the right of the columns at every `x < c` and on the left of the column at
`c`, for some `c`. -/
def rightPart (U : Set (ℝ × Y)) : Set (ℝ × Y) :=
  {p | p ∈ U ∧ p ∉ verticalPart U ∧ ∃ c, p ∈ leftSide U c ∧ ∀ x < c, p ∈ rightSide U x}

/-- The **left part** of `U`: the points of `U` outside its vertical part which hang to the left
of a column. They are on the left of the columns at every `x > c` and on the right of the column at
`c`, for some `c`. -/
def leftPart (U : Set (ℝ × Y)) : Set (ℝ × Y) :=
  {p | p ∈ U ∧ p ∉ verticalPart U ∧ ∃ c, p ∈ rightSide U c ∧ ∀ x > c, p ∈ leftSide U x}

theorem mem_rightPart_iff : p ∈ rightPart U ↔ p ∈ U ∧ p ∉ verticalPart U ∧
    ∃ c, p ∈ leftSide U c ∧ ∀ x < c, p ∈ rightSide U x := Iff.rfl

theorem mem_leftPart_iff : p ∈ leftPart U ↔ p ∈ U ∧ p ∉ verticalPart U ∧
    ∃ c, p ∈ rightSide U c ∧ ∀ x > c, p ∈ leftSide U x := Iff.rfl

/-- A preconnected subset of `U` that misses the vertical part and contains a point of the right
part is contained in the right part. -/
theorem subset_rightPart {K : Set (ℝ × Y)} (hK : IsPreconnected K) (hKU : K ⊆ U)
    (hKV : Disjoint K (verticalPart U)) (hpK : p ∈ K) (hp : p ∈ rightPart U) : K ⊆ rightPart U := by
  obtain ⟨-, -, c, hc, hlt⟩ := hp
  have hKd (x : ℝ) : K ⊆ U \ verticalColumn U x := fun r hr ↦
    ⟨hKU hr, fun h ↦ disjoint_left.1 hKV hr h.1⟩
  exact fun q hq ↦ ⟨hKU hq, disjoint_left.1 hKV hq, c, subset_leftSide hK (hKd c) hpK hc hq,
    fun x hx ↦ subset_rightSide hK (hKd x) hpK (hlt x hx) hq⟩

theorem rightPart_subset : rightPart U ⊆ U := fun _ h ↦ h.1

theorem leftPart_subset : leftPart U ⊆ U := fun _ h ↦ h.1

/-- The right part of `U` is disjoint from its vertical part. -/
theorem disjoint_rightPart_verticalPart : Disjoint (rightPart U) (verticalPart U) :=
  disjoint_left.2 fun _ h ↦ h.2.1

/-- The left part of `U` is disjoint from its vertical part. -/
theorem disjoint_leftPart_verticalPart : Disjoint (leftPart U) (verticalPart U) :=
  disjoint_left.2 fun _ h ↦ h.2.1

/-- A region `U` of the strip `ℝ × Y` with **separating verticals**: it is open and preconnected,
contains the bottom line, and no preconnected subset of `U` connects the two sides of a column of
its vertical part without crossing that column. -/
structure HasSeparatingVerticals (U : Set (ℝ × Y)) : Prop where
  /-- The region is open. -/
  isOpen : IsOpen U
  /-- The region is preconnected. -/
  isPreconnected : IsPreconnected U
  /-- The region contains the bottom line. -/
  mk_bot_mem (x : ℝ) : (x, ⊥) ∈ U
  /-- Every column separates its two sides. -/
  disjoint_sides (x : ℝ) : Disjoint (leftSide U x) (rightSide U x)

end Defs

/-! ### Symmetries -/

section Symmetry

variable [TopologicalSpace Y]

variable {U : Set (ℝ × Y)} {x a : ℝ} {p : ℝ × Y}

/-- The reflection maps the vertical part onto the vertical part of the reflected region. -/
@[simp]
theorem verticalPart_preimage_stripReflection :
    verticalPart (stripReflection Y ⁻¹' U) = stripReflection Y ⁻¹' verticalPart U := by
  ext p
  simp [mem_verticalPart_iff]

/-- The reflection maps the column at `x` of the reflected region onto the column at `-x`. -/
@[simp]
theorem verticalColumn_preimage_stripReflection :
    verticalColumn (stripReflection Y ⁻¹' U) x = stripReflection Y ⁻¹' verticalColumn U (-x) := by
  ext p
  simp [mem_verticalColumn_iff]

variable [OrderBot Y]

private theorem side_preimage_subset (U : Set (ℝ × Y)) (x : ℝ) {S S' : Set ℝ}
    (hS : ∀ t ∈ S, -t ∈ S') :
    side (stripReflection Y ⁻¹' U) x S ⊆ stripReflection Y ⁻¹' side U (-x) S' := by
  refine fun p hp ↦ apply_mem_side (stripReflection Y).continuous (fun q hq ↦ ?_)
    (fun t ht ↦ ⟨-t, hS t ht, by simp⟩) hp
  rwa [verticalColumn_preimage_stripReflection] at hq

private theorem side_preimage_stripReflection (U : Set (ℝ × Y)) (x : ℝ) {S S' : Set ℝ}
    (hS : ∀ t ∈ S, -t ∈ S') (hS' : ∀ t ∈ S', -t ∈ S) :
    side (stripReflection Y ⁻¹' U) x S = stripReflection Y ⁻¹' side U (-x) S' := by
  refine (side_preimage_subset U x hS).antisymm fun p hp ↦ ?_
  have := side_preimage_subset (stripReflection Y ⁻¹' U) (-x) hS'
    (by rwa [preimage_preimage_stripReflection]) (a := stripReflection Y p)
  simpa using this

/-- The reflection exchanges the two sides of a column. -/
@[simp]
theorem leftSide_preimage_stripReflection (U : Set (ℝ × Y)) (x : ℝ) :
    leftSide (stripReflection Y ⁻¹' U) x = stripReflection Y ⁻¹' rightSide U (-x) :=
  side_preimage_stripReflection U x (fun _ ↦ neg_lt_neg) fun _ ↦ neg_lt.1

/-- The reflection exchanges the two sides of a column. -/
@[simp]
theorem rightSide_preimage_stripReflection (U : Set (ℝ × Y)) (x : ℝ) :
    rightSide (stripReflection Y ⁻¹' U) x = stripReflection Y ⁻¹' leftSide U (-x) :=
  side_preimage_stripReflection U x (fun _ ↦ neg_lt_neg) fun _ ↦ lt_neg.1

/-- The reflection `(x, y) ↦ (-x, y)` exchanges the right part and the left part. -/
@[simp]
theorem rightPart_preimage_stripReflection (U : Set (ℝ × Y)) :
    rightPart (stripReflection Y ⁻¹' U) = stripReflection Y ⁻¹' leftPart U := by
  ext p
  simp only [mem_rightPart_iff, mem_leftPart_iff, mem_preimage,
    verticalPart_preimage_stripReflection, leftSide_preimage_stripReflection,
    rightSide_preimage_stripReflection]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨-c, hc, fun x hx ↦ by simpa using h (-x) (by linarith)⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨-c, by simpa using hc, fun x hx ↦ h (-x) (by linarith)⟩

/-- The reflection `(x, y) ↦ (-x, y)` exchanges the left part and the right part. -/
@[simp]
theorem leftPart_preimage_stripReflection (U : Set (ℝ × Y)) :
    leftPart (stripReflection Y ⁻¹' U) = stripReflection Y ⁻¹' rightPart U := by
  have h := rightPart_preimage_stripReflection (stripReflection Y ⁻¹' U)
  rw [preimage_preimage_stripReflection] at h
  rw [h, preimage_preimage_stripReflection]

/-- A preconnected subset of `U` that misses the vertical part and contains a point of the left part
is contained in the left part, the mirror image of `TauCeti.subset_rightPart`. -/
theorem subset_leftPart {K : Set (ℝ × Y)} (hK : IsPreconnected K) (hKU : K ⊆ U)
    (hKV : Disjoint K (verticalPart U)) (hpK : p ∈ K) (hp : p ∈ leftPart U) : K ⊆ leftPart U := by
  have h := subset_rightPart ((stripReflection Y).isPreconnected_preimage.2 hK)
    (preimage_mono hKU)
    (by rw [verticalPart_preimage_stripReflection]; exact hKV.preimage _)
    (p := stripReflection Y p) (by simpa using hpK)
    (by simpa using hp)
  rw [rightPart_preimage_stripReflection] at h
  exact (stripReflection Y).surjective.preimage_subset_preimage_iff.1 h

/-- The reflection of a region with separating verticals has separating verticals. -/
theorem HasSeparatingVerticals.preimage_stripReflection (hU : HasSeparatingVerticals U) :
    HasSeparatingVerticals (stripReflection Y ⁻¹' U) where
  isOpen := hU.isOpen.preimage (stripReflection Y).continuous
  isPreconnected := (stripReflection Y).isPreconnected_preimage.2 hU.isPreconnected
  mk_bot_mem x := by simpa using hU.mk_bot_mem (-x)
  disjoint_sides x := by
    rw [leftSide_preimage_stripReflection, rightSide_preimage_stripReflection]
    exact (hU.disjoint_sides (-x)).symm.preimage _

/-! A horizontal translation preserving the region preserves its vertical, right and left parts. -/

omit [TopologicalSpace Y] [OrderBot Y] in
/-- A horizontal translation that preserves the region preserves its vertical part. -/
theorem mk_add_mem_verticalPart_iff (hUa : ∀ p : ℝ × Y, (p.1 + a, p.2) ∈ U ↔ p ∈ U) :
    (p.1 + a, p.2) ∈ verticalPart U ↔ p ∈ verticalPart U :=
  forall₂_congr fun y _ ↦ hUa (p.1, y)

omit [TopologicalSpace Y] [OrderBot Y] in
/-- A horizontal translation by `a` that preserves the region maps its column at `x` onto its column
at `x + a`. -/
theorem mk_add_mem_verticalColumn_iff (hUa : ∀ p : ℝ × Y, (p.1 + a, p.2) ∈ U ↔ p ∈ U) :
    (p.1 + a, p.2) ∈ verticalColumn U (x + a) ↔ p ∈ verticalColumn U x :=
  and_congr (mk_add_mem_verticalPart_iff hUa) (add_left_inj a)

private theorem mk_add_mem_side (hUa : ∀ p : ℝ × Y, (p.1 + a, p.2) ∈ U ↔ p ∈ U) {S S' : Set ℝ}
    (hS : ∀ t ∈ S, t + a ∈ S') (hp : p ∈ side U x S) : (p.1 + a, p.2) ∈ side U (x + a) S' :=
  apply_mem_side (f := fun q ↦ (q.1 + a, q.2)) (by fun_prop)
    (fun q hq ↦ ⟨(hUa q).2 hq.1, fun h ↦ hq.2 ((mk_add_mem_verticalColumn_iff hUa).1 h)⟩)
    (fun t ht ↦ ⟨t + a, hS t ht, rfl⟩) hp

private theorem mk_add_mem_rightPart (hUa : ∀ p : ℝ × Y, (p.1 + a, p.2) ∈ U ↔ p ∈ U)
    (hp : p ∈ rightPart U) : (p.1 + a, p.2) ∈ rightPart U := by
  obtain ⟨hpU, hpV, c, hc, h⟩ := hp
  refine ⟨(hUa p).2 hpU, fun hV ↦ hpV ((mk_add_mem_verticalPart_iff hUa).1 hV), c + a,
    mk_add_mem_side hUa (fun _ ht ↦ add_lt_add_left ht a) hc, fun x hx ↦ ?_⟩
  have := mk_add_mem_side (S' := Ioi (x - a + a)) hUa (fun _ ht ↦ add_lt_add_left ht a)
    (h (x - a) (by linarith))
  rwa [sub_add_cancel] at this

/-- A horizontal translation that preserves the region preserves its right part. -/
theorem mk_add_mem_rightPart_iff (hUa : ∀ p : ℝ × Y, (p.1 + a, p.2) ∈ U ↔ p ∈ U) :
    (p.1 + a, p.2) ∈ rightPart U ↔ p ∈ rightPart U := by
  refine ⟨fun hp ↦ ?_, mk_add_mem_rightPart hUa⟩
  have hUa' (p : ℝ × Y) : (p.1 + -a, p.2) ∈ U ↔ p ∈ U := by
    simpa using (hUa (p.1 + -a, p.2)).symm
  simpa using mk_add_mem_rightPart hUa' hp

/-- A horizontal translation that preserves the region preserves its left part. -/
theorem mk_add_mem_leftPart_iff (hUa : ∀ p : ℝ × Y, (p.1 + a, p.2) ∈ U ↔ p ∈ U) :
    (p.1 + a, p.2) ∈ leftPart U ↔ p ∈ leftPart U := by
  have h := mk_add_mem_rightPart_iff (U := stripReflection Y ⁻¹' U) (a := -a)
    (p := stripReflection Y p) fun q ↦ by simpa [add_comm] using hUa (-q.1, q.2)
  simpa [add_comm] using h

end Symmetry

/-! ### Topology of the parts -/

variable [TopologicalSpace Y] [OrderTopology Y] {j : Y ↪o ℝ} {U : Set (ℝ × Y)}
  {x x' : ℝ} {p q : ℝ × Y}

/-- Boxes `(x - ε, x + ε) × M` with `M` open and order-connected are a neighbourhood basis. -/
private theorem exists_box {W : Set (ℝ × Y)} (hW : W ∈ 𝓝 p) :
    ∃ ε > 0, ∃ M : Set Y, IsOpen M ∧ M.OrdConnected ∧ p.2 ∈ M ∧
      Ioo (p.1 - ε) (p.1 + ε) ×ˢ M ⊆ W := by
  obtain ⟨A, B, hA, hpA, hB, hpB, hAB⟩ := mem_nhds_prod_iff'.1 hW
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 (hA.mem_nhds hpA)
  obtain ⟨M, hMo, hM, hpM, hMB⟩ := exists_isOpen_ordConnected_mem_subset hB hpB
  exact ⟨ε, hε, M, hMo, hM, hpM, by
    rw [← Real.ball_eq_Ioo]
    exact (prod_mono hεA hMB).trans hAB⟩

omit [LinearOrder Y] [OrderTopology Y] in
private theorem box_mem_nhds {ε : ℝ} (hε : 0 < ε) {M : Set Y} (hMo : IsOpen M) (hpM : p.2 ∈ M) :
    Ioo (p.1 - ε) (p.1 + ε) ×ˢ M ∈ 𝓝 p :=
  prod_mem_nhds (Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)) (hMo.mem_nhds hpM)

private theorem isPreconnected_box (hj : (range j).OrdConnected) {I : Set ℝ} {M : Set Y}
    (hI : I.OrdConnected) (hM : M.OrdConnected) : IsPreconnected (I ×ˢ M) :=
  hI.isPreconnected.prod (j.isPreconnected_of_ordConnected hj hM)

variable [OrderBot Y]

/-- If a vertical is not contained in an open subset `U` of the strip, it has a lowest point outside
`U`. -/
theorem exists_mk_notMem_forall_lt_mem (hj : (range j).OrdConnected) (hU : IsOpen U)
    (h : ∃ y, (x, y) ∉ U) : ∃ y₀, (x, y₀) ∉ U ∧ ∀ y < y₀, (x, y) ∈ U := by
  obtain ⟨y₁, hy₁⟩ := h
  have := j.compactIccSpace_of_ordConnected hj
  have hcl : IsClosed {y | (x, y) ∉ U} :=
    (hU.preimage (by fun_prop : Continuous fun y : Y ↦ (x, y))).isClosed_compl
  obtain ⟨y₀, ⟨hy₀₁, hy₀⟩, h⟩ :=
    ((isCompact_Icc (a := ⊥) (b := y₁)).inter_right hcl).exists_isLeast
      ⟨y₁, ⟨bot_le, le_rfl⟩, hy₁⟩
  exact ⟨y₀, hy₀, fun y hy ↦ of_not_not fun hyU ↦
    hy.not_ge (h ⟨⟨bot_le, hy.le.trans hy₀₁.2⟩, hyU⟩)⟩

/-- The vertical part of an open region is open. -/
theorem isOpen_verticalPart (hj : (range j).OrdConnected) (hU : IsOpen U) :
    IsOpen (verticalPart U) := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  have hcomp : IsCompact (Iic p.2) := by
    have := j.compactIccSpace_of_ordConnected hj
    rw [← Icc_bot]
    exact isCompact_Icc
  obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := generalized_tube_lemma isCompact_singleton hcomp hU
    (s := {p.1}) (by rintro ⟨x, y⟩ ⟨rfl, hy⟩; exact hp y hy)
  obtain ⟨ε, hε, M, hMo, hM, hpM, hMB⟩ := exists_box
    (prod_mem_nhds (hA.mem_nhds (hpA rfl)) (hB.mem_nhds (hpB self_mem_Iic)) : A ×ˢ B ∈ 𝓝 (p.1, p.2))
  refine mem_of_superset (box_mem_nhds hε hMo hpM) fun q hq y hy ↦ hAB ⟨(hMB hq).1, ?_⟩
  rcases le_total y p.2 with h | h
  · exact hpB h
  · exact (hMB (mk_mem_prod hq.1 (hM.out hpM hq.2 ⟨h, hy⟩))).2

private theorem isPreconnected_verticalColumn (hj : (range j).OrdConnected) :
    IsPreconnected (verticalColumn U x) := by
  refine isPreconnected_of_forall (x, ⊥) fun p hp ↦ ?_
  obtain ⟨z, y⟩ := p
  obtain ⟨hp, rfl⟩ := hp
  refine ⟨{z} ×ˢ Iic y, ?_, ⟨rfl, bot_le⟩, ⟨rfl, le_rfl⟩,
    isPreconnected_box hj ordConnected_singleton ordConnected_Iic⟩
  rintro ⟨_, y'⟩ ⟨rfl, hy'⟩
  exact ⟨mk_mem_verticalPart_of_le hp hy', rfl⟩

omit [TopologicalSpace Y] [OrderTopology Y] [OrderBot Y] in
/-- In a box contained in `U`, a column that contains one point of a vertical contains them all. -/
private theorem mk_mem_verticalPart_of_box {I : Set ℝ} {M : Set Y} (hM : M.OrdConnected)
    (hB : I ×ˢ M ⊆ U) (hq : q ∈ I ×ˢ M) (hqV : q ∈ verticalPart U) {y : Y} (hy : y ∈ M) :
    (q.1, y) ∈ verticalPart U := by
  intro z hz
  rcases le_total z q.2 with h | h
  · exact hqV z h
  · exact hB (mk_mem_prod hq.1 (hM.out hq.2 hy ⟨h, hz⟩))

omit [OrderBot Y] in
private theorem isOpen_sdiff_verticalColumn (hU : IsOpen U) (x : ℝ) :
    IsOpen (U \ verticalColumn U x) := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨hpU, hp⟩ ↦ ?_
  by_cases hpx : p.1 = x
  · obtain ⟨ε, hε, M, hMo, hM, hpM, hB⟩ := exists_box (hU.mem_nhds hpU)
    refine mem_of_superset (box_mem_nhds hε hMo hpM) fun q hq ↦ ⟨hB hq, fun hqx ↦ hp ⟨?_, hpx⟩⟩
    have := mk_mem_verticalPart_of_box hM hB hq hqx.1 hpM
    rwa [hqx.2, ← hpx] at this
  · filter_upwards [hU.mem_nhds hpU, continuousAt_fst.eventually_ne hpx] with q hq hqx
    exact ⟨hq, fun h ↦ hqx h.2⟩

namespace HasSeparatingVerticals

variable (hU : HasSeparatingVerticals U) (hj : (range j).OrdConnected)
include hU

omit [OrderTopology Y] in
/-- The bottom line lies in the vertical part. -/
theorem mk_bot_mem_verticalPart (x : ℝ) : (x, ⊥) ∈ verticalPart U := fun y hy ↦ by
  rw [le_bot_iff.1 hy]
  exact hU.mk_bot_mem x

omit [OrderTopology Y] in
/-- A point of the bottom line is on the left of the columns further right. -/
theorem mk_bot_mem_leftSide {t : ℝ} (ht : t < x) : (t, ⊥) ∈ leftSide U x :=
  mem_leftSide_iff.2 ⟨{(t, ⊥)}, singleton_subset_iff.2 ⟨hU.mk_bot_mem t, fun h ↦ ht.ne h.2⟩,
    isPreconnected_singleton, rfl, t, ht, rfl⟩

omit [OrderTopology Y] in
/-- A point of the bottom line is on the right of the columns further left. -/
theorem mk_bot_mem_rightSide {t : ℝ} (ht : x < t) : (t, ⊥) ∈ rightSide U x :=
  mem_rightSide_iff.2 ⟨{(t, ⊥)}, singleton_subset_iff.2 ⟨hU.mk_bot_mem t, fun h ↦ ht.ne' h.2⟩,
    isPreconnected_singleton, rfl, t, ht, rfl⟩

include hj

/-- A point of the vertical part is on the left of every column with a larger abscissa. -/
theorem mem_leftSide_of_mem_verticalPart (hp : p ∈ verticalPart U) (hx : p.1 < x) :
    p ∈ leftSide U x :=
  subset_leftSide (isPreconnected_verticalColumn hj (U := U) (x := p.1))
    (fun _ hq ↦ ⟨verticalPart_subset hq.1, fun h ↦ hx.ne (hq.2.symm.trans h.2)⟩)
    ⟨hU.mk_bot_mem_verticalPart p.1, rfl⟩ (hU.mk_bot_mem_leftSide hx) ⟨hp, rfl⟩

/-- A point of the vertical part is on the right of every column with a smaller abscissa. -/
theorem mem_rightSide_of_mem_verticalPart (hp : p ∈ verticalPart U) (hx : x < p.1) :
    p ∈ rightSide U x :=
  subset_rightSide (isPreconnected_verticalColumn hj (U := U) (x := p.1))
    (fun _ hq ↦ ⟨verticalPart_subset hq.1, fun h ↦ hx.ne' (hq.2.symm.trans h.2)⟩)
    ⟨hU.mk_bot_mem_verticalPart p.1, rfl⟩ (hU.mk_bot_mem_rightSide hx) ⟨hp, rfl⟩

/-- Every point of `U` outside the column at `x` is on one of its two sides. -/
theorem mem_leftSide_or_mem_rightSide (hp : p ∈ U) (hpx : p ∉ verticalColumn U x) :
    p ∈ leftSide U x ∨ p ∈ rightSide U x := by
  -- The two sides and the vertical part form a nonempty relatively clopen subset of `U`.
  have hD := isOpen_sdiff_verticalColumn hU.isOpen x
  set A := leftSide U x ∪ rightSide U x ∪ verticalPart U
  have hbox : ∀ q ∈ U \ verticalColumn U x, ∃ B ∈ 𝓝 q, IsPreconnected B ∧
      B ⊆ U \ verticalColumn U x := by
    intro q hq
    obtain ⟨ε, hε, M, hMo, hM, hqM, hB⟩ := exists_box (hD.mem_nhds hq)
    exact ⟨_, box_mem_nhds hε hMo hqM,
      isPreconnected_box hj ordConnected_Ioo hM, hB⟩
  have hV : verticalPart U ⊆ leftSide U x ∪ rightSide U x ∪ verticalColumn U x := by
    intro q hq
    rcases lt_trichotomy q.1 x with h | h | h
    · exact .inl (.inl (hU.mem_leftSide_of_mem_verticalPart hj hq h))
    · exact .inr ⟨hq, h⟩
    · exact .inl (.inr (hU.mem_rightSide_of_mem_verticalPart hj hq h))
  have hAo : IsOpen A := by
    refine IsOpen.union (IsOpen.union ?_ ?_) (isOpen_verticalPart hj hU.isOpen) <;>
      refine isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
    · obtain ⟨B, hB, hBc, hBU⟩ := hbox q (leftSide_subset hq)
      exact mem_of_superset hB (subset_leftSide hBc hBU (mem_of_mem_nhds hB) hq)
    · obtain ⟨B, hB, hBc, hBU⟩ := hbox q (rightSide_subset hq)
      exact mem_of_superset hB (subset_rightSide hBc hBU (mem_of_mem_nhds hB) hq)
  have hUA : U ⊆ A := by
    refine hU.isPreconnected.subset_of_closure_inter_subset hAo
      ⟨(x, ⊥), hU.mk_bot_mem x, .inr (hU.mk_bot_mem_verticalPart x)⟩ ?_
    rintro q ⟨hqA, hqU⟩
    by_cases hqx : q ∈ verticalColumn U x
    · exact .inr hqx.1
    obtain ⟨B, hB, hBc, hBU⟩ := hbox q ⟨hqU, hqx⟩
    obtain ⟨r, hrB, hrA⟩ := mem_closure_iff_nhds.1 hqA B hB
    have hr : r ∈ leftSide U x ∪ rightSide U x := by
      rcases hrA with hr | hr
      · exact hr
      · exact (hV hr).resolve_right (hBU hrB).2
    rcases hr with hr | hr
    · exact .inl (.inl (subset_leftSide hBc hBU hrB hr (mem_of_mem_nhds hB)))
    · exact .inl (.inr (subset_rightSide hBc hBU hrB hr (mem_of_mem_nhds hB)))
  rcases hUA hp with h | h
  · exact h
  · exact (hV h).resolve_right hpx

/-- A point on the left of a column is on the left of every column further right. -/
theorem leftSide_subset_leftSide (hx : x ≤ x') : leftSide U x ⊆ leftSide U x' := by
  rcases hx.eq_or_lt with rfl | hx
  · exact subset_rfl
  intro p hp
  obtain ⟨K, hKU, hK, hpK, t, ht, htK⟩ := mem_leftSide_iff.1 hp
  have hKl : K ⊆ leftSide U x := subset_leftSide hK hKU hpK hp
  refine mem_leftSide_iff.2 ⟨K, fun q hq ↦ ⟨(hKU hq).1, fun h ↦ ?_⟩, hK, hpK, t, ht.trans hx, htK⟩
  exact disjoint_left.1 (hU.disjoint_sides x) (hKl hq)
    (hU.mem_rightSide_of_mem_verticalPart hj h.1 (h.2 ▸ hx))

/-- A point on the right of a column is on the right of every column further left. -/
theorem rightSide_subset_rightSide (hx : x ≤ x') : rightSide U x' ⊆ rightSide U x := by
  have h := hU.preimage_stripReflection.leftSide_subset_leftSide hj (neg_le_neg hx)
  simp only [leftSide_preimage_stripReflection, neg_neg] at h
  exact (stripReflection Y).surjective.preimage_subset_preimage_iff.1 h

/-- Every point of `U` is on the left of some column. -/
theorem exists_mem_leftSide (hp : p ∈ U) : ∃ x, p ∈ leftSide U x := by
  -- The union of the left sides is a nonempty relatively clopen subset of `U`.
  have hstep : ∀ q ∈ U, ∃ B ∈ 𝓝 q, ∀ r ∈ B, ∀ x, r ∈ leftSide U x →
      B ⊆ ⋃ x, leftSide U x := by
    intro q hq
    obtain ⟨ε, hε, M, hMo, hM, hqM, hB⟩ := exists_box (hU.isOpen.mem_nhds hq)
    refine ⟨_, box_mem_nhds hε hMo hqM,
      fun r hr x hrx ↦ ?_⟩
    refine (subset_leftSide (x := max x (q.1 + ε)) (isPreconnected_box hj ordConnected_Ioo hM)
      (fun s hs ↦ ⟨hB hs, fun h ↦ ?_⟩) hr
      (hU.leftSide_subset_leftSide hj (le_max_left _ _) hrx)).trans (subset_iUnion _ _)
    exact (hs.1.2.trans_le (le_max_right _ _)).ne h.2
  have hsub : U ⊆ ⋃ x, leftSide U x := by
    refine hU.isPreconnected.subset_of_closure_inter_subset ?_
      ⟨(0, ⊥), hU.mk_bot_mem 0, mem_iUnion.2 ⟨1, hU.mk_bot_mem_leftSide one_pos⟩⟩ ?_
    · refine isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
      obtain ⟨x, hx⟩ := mem_iUnion.1 hq
      obtain ⟨B, hB, h⟩ := hstep q (leftSide_subset hx).1
      exact mem_of_superset hB (h q (mem_of_mem_nhds hB) x hx)
    · rintro q ⟨hq, hqU⟩
      obtain ⟨B, hB, h⟩ := hstep q hqU
      obtain ⟨r, hrB, hr⟩ := mem_closure_iff_nhds.1 hq B hB
      obtain ⟨x, hx⟩ := mem_iUnion.1 hr
      exact h r hrB x hx (mem_of_mem_nhds hB)
  exact mem_iUnion.1 (hsub hp)

/-- Every point of `U` is on the right of some column. -/
theorem exists_mem_rightSide (hp : p ∈ U) : ∃ x, p ∈ rightSide U x := by
  obtain ⟨x, hx⟩ := hU.preimage_stripReflection.exists_mem_leftSide hj
    (p := stripReflection Y p) (by simpa using hp)
  exact ⟨-x, by simpa using hx⟩

/-- Every point of `U` outside its vertical part is in the right part or in the left part. -/
theorem mem_rightPart_or_mem_leftPart (hp : p ∈ U) (hpV : p ∉ verticalPart U) :
    p ∈ rightPart U ∨ p ∈ leftPart U := by
  have hor (x : ℝ) : p ∈ leftSide U x ∨ p ∈ rightSide U x :=
    hU.mem_leftSide_or_mem_rightSide hj hp fun h ↦ hpV h.1
  set S := {x | p ∈ leftSide U x}
  have hne : S.Nonempty := hU.exists_mem_leftSide hj hp
  have hbdd : BddBelow S := by
    obtain ⟨x, hx⟩ := hU.exists_mem_rightSide hj hp
    refine ⟨x, fun x' hx' ↦ le_of_not_gt fun h ↦ ?_⟩
    exact disjoint_left.1 (hU.disjoint_sides x) (hU.leftSide_subset_leftSide hj h.le hx') hx
  have hlt : ∀ x < sInf S, p ∈ rightSide U x := fun x hx ↦
    (hor x).resolve_left (notMem_of_lt_csInf (s := S) hx hbdd)
  have hgt : ∀ x > sInf S, p ∈ leftSide U x := fun x hx ↦ by
    obtain ⟨x', hx', h⟩ := exists_lt_of_csInf_lt hne hx
    exact hU.leftSide_subset_leftSide hj h.le hx'
  exact (hor (sInf S)).imp (fun h ↦ ⟨hp, hpV, _, h, hlt⟩) fun h ↦ ⟨hp, hpV, _, h, hgt⟩

/-- The right part and the left part are disjoint. -/
theorem disjoint_rightPart_leftPart : Disjoint (rightPart U) (leftPart U) := by
  refine disjoint_left.2 fun p ⟨_, _, c, hc, h⟩ ⟨_, _, c', hc', h'⟩ ↦ ?_
  have hd (x : ℝ) : p ∈ leftSide U x → p ∉ rightSide U x :=
    fun h ↦ disjoint_left.1 (hU.disjoint_sides x) h
  rcases le_or_gt c c' with hcc | hcc
  · exact hd c' (hU.leftSide_subset_leftSide hj hcc hc) hc'
  · obtain ⟨x, hx, hx'⟩ := exists_between hcc
    exact hd x (h' x hx) (h x hx')

/-- A region with separating verticals is the union of its vertical part, its right part and its
left part. -/
theorem eq_union : U = verticalPart U ∪ rightPart U ∪ leftPart U := by
  refine Subset.antisymm (fun p hp ↦ ?_)
    (union_subset (union_subset verticalPart_subset rightPart_subset) leftPart_subset)
  by_cases hpV : p ∈ verticalPart U
  · exact .inl (.inl hpV)
  · exact (hU.mem_rightPart_or_mem_leftPart hj hp hpV).imp .inr id

/-- Let `p` be a point outside the vertical part and `r` a point of the vertical part, in a box
contained in `U`. Then `r.1 ≠ p.1`, and `p` is on the left of every column at `x` with `r.1 < x` and
`p.1 ≤ x`, and on the right of every column at `x` with `x < r.1` and `x ≤ p.1`, by the horizontal
segment from the column of `r` to `p`. -/
private theorem sides_of_mem_box {I : Set ℝ} {M : Set Y} (hI : I.OrdConnected)
    (hM : M.OrdConnected) (hB : I ×ˢ M ⊆ U) (hp : p ∈ I ×ˢ M) (hpV : p ∉ verticalPart U)
    {r : ℝ × Y} (hr : r ∈ I ×ˢ M) (hrV : r ∈ verticalPart U) :
    r.1 ≠ p.1 ∧ (∀ x, r.1 < x → p.1 ≤ x → p ∈ leftSide U x) ∧
      ∀ x, x < r.1 → x ≤ p.1 → p ∈ rightSide U x := by
  have hr' : (r.1, p.2) ∈ verticalPart U := mk_mem_verticalPart_of_box hM hB hr hrV hp.2
  have hne : r.1 ≠ p.1 := fun h ↦ hpV (by rwa [h] at hr')
  have hc : IsPreconnected (uIcc r.1 p.1 ×ˢ {p.2}) :=
    isPreconnected_box hj ordConnected_uIcc ordConnected_singleton
  have hseg (x : ℝ) (hx : x ∈ uIcc r.1 p.1 → x = p.1) :
      uIcc r.1 p.1 ×ˢ {p.2} ⊆ U \ verticalColumn U x := by
    rintro ⟨s, _⟩ ⟨hs, rfl⟩
    refine ⟨hB ⟨hI.uIcc_subset hr.1 hp.1 hs, hp.2⟩, fun ⟨hV, h⟩ ↦ hpV ?_⟩
    obtain rfl : s = x := h
    rwa [hx hs] at hV
  refine ⟨hne, fun x hrx hpx ↦ ?_, fun x hrx hpx ↦ ?_⟩
  · exact subset_leftSide hc (hseg x fun hx ↦ (le_max_iff.1 hx.2).elim (absurd · hrx.not_ge)
      fun h ↦ h.antisymm hpx) (mk_mem_prod left_mem_uIcc rfl : (r.1, p.2) ∈ _)
      (hU.mem_leftSide_of_mem_verticalPart hj hr' hrx) (mk_mem_prod right_mem_uIcc rfl)
  · exact subset_rightSide hc (hseg x fun hx ↦ (min_le_iff.1 hx.1).elim (absurd · hrx.not_ge)
      fun h ↦ hpx.antisymm h) (mk_mem_prod left_mem_uIcc rfl : (r.1, p.2) ∈ _)
      (hU.mem_rightSide_of_mem_verticalPart hj hr' hrx) (mk_mem_prod right_mem_uIcc rfl)

/-- Near a point `p` of the right part in the closure of the vertical part, the points of the
vertical part are on the left of `p`. -/
private theorem fst_lt_of_mem_box {ε : ℝ} (hε : 0 < ε) {M : Set Y} (hMo : IsOpen M)
    (hM : M.OrdConnected) (hB : Ioo (p.1 - ε) (p.1 + ε) ×ˢ M ⊆ U) (hpM : p.2 ∈ M)
    (hp : p ∈ rightPart U) (hcl : p ∈ closure (verticalPart U)) {r : ℝ × Y}
    (hr : r ∈ Ioo (p.1 - ε) (p.1 + ε) ×ˢ M) (hrV : r ∈ verticalPart U) : r.1 < p.1 := by
  have hside {s : ℝ × Y} := hU.sides_of_mem_box (r := s) hj ordConnected_Ioo hM hB
    (mem_of_mem_nhds (box_mem_nhds hε hMo hpM)) hp.2.1
  obtain ⟨hne, -, h⟩ := hside hr hrV
  refine lt_of_not_ge fun hge ↦ disjoint_left.1 (hU.disjoint_rightPart_leftPart hj) hp
    ⟨hp.1, hp.2.1, p.1, h p.1 (hge.lt_of_ne' hne) le_rfl, fun x hx ↦ ?_⟩
  obtain ⟨s, hs, hsV⟩ := mem_closure_iff_nhds.1 hcl _
    (inter_mem (box_mem_nhds hε hMo hpM) (box_mem_nhds (sub_pos.2 hx) hMo hpM))
  exact (hside hs.1 hsV).2.1 x (by linarith [hs.2.1.2]) hx.le

/-- Near a point `p` of the right part in the closure of the vertical part, the points between `p`
and a point `r` of the vertical part are in the vertical part. -/
private theorem mem_verticalPart_of_mem_box {ε : ℝ} (hε : 0 < ε) {M : Set Y} (hMo : IsOpen M)
    (hM : M.OrdConnected) (hB : Ioo (p.1 - ε) (p.1 + ε) ×ˢ M ⊆ U) (hpM : p.2 ∈ M)
    (hp : p ∈ rightPart U) (hcl : p ∈ closure (verticalPart U)) {r q : ℝ × Y}
    (hr : r ∈ Ioo (p.1 - ε) (p.1 + ε) ×ˢ M) (hrV : r ∈ verticalPart U)
    (hq : q ∈ Ioo (p.1 - ε) (p.1 + ε) ×ˢ M) (hrq : r.1 < q.1) (hqp : q.1 < p.1) :
    q ∈ verticalPart U := by
  by_contra hqV
  have hBq : Ioo (p.1 - ε) (p.1 + ε) ×ˢ M ⊆ U \ verticalColumn U q.1 := by
    refine fun s hs ↦ ⟨hB hs, fun h ↦ hqV ?_⟩
    have := mk_mem_verticalPart_of_box hM hB hs h.1 hq.2
    rwa [h.2] at this
  have hBc := isPreconnected_box hj (I := Ioo (p.1 - ε) (p.1 + ε)) ordConnected_Ioo hM
  have hpB := mem_of_mem_nhds (box_mem_nhds hε hMo hpM)
  -- A point of the vertical part between `q` and `p` puts `p` on the right of `q`.
  obtain ⟨s, hs, hsV⟩ := mem_closure_iff_nhds.1 hcl _
    (inter_mem (box_mem_nhds hε hMo hpM) (box_mem_nhds (sub_pos.2 hqp) hMo hpM))
  have hpq := (hU.sides_of_mem_box hj ordConnected_Ioo hM hB hpB hp.2.1 hs.1 hsV).2.2 q.1
    (by linarith [hs.2.1.1]) hqp.le
  exact disjoint_left.1 (hU.disjoint_sides q.1)
    (subset_leftSide hBc hBq hr (hU.mem_leftSide_of_mem_verticalPart hj hrV hrq) hq)
    (subset_rightSide hBc hBq hpB hpq hq)

/-- **Local structure of the right part.** A point `p` of the right part has a neighbourhood `B` on
which either every point is in the right part, or the points to the left of `p` are in the vertical
part and the others are in the right part. -/
theorem exists_nhds_of_mem_rightPart (hp : p ∈ rightPart U) :
    ∃ B ∈ 𝓝 p, B ⊆ rightPart U ∨
      (∀ q ∈ B, q.1 < p.1 → q ∈ verticalPart U) ∧ ∀ q ∈ B, p.1 ≤ q.1 → q ∈ rightPart U := by
  by_cases hcl : p ∈ closure (verticalPart U)
  swap
  · -- Away from the closure of the vertical part, take a box disjoint from the vertical part.
    obtain ⟨ε, hε, M, hMo, hM, hpM, hB⟩ := exists_box
      (inter_mem (isClosed_closure.isOpen_compl.mem_nhds hcl) (hU.isOpen.mem_nhds hp.1))
    have hBn := box_mem_nhds hε hMo hpM
    exact ⟨_, hBn, .inl (subset_rightPart (isPreconnected_box hj ordConnected_Ioo hM)
      (hB.trans inter_subset_right)
      (disjoint_left.2 fun q hq hqV ↦ (hB hq).1 (subset_closure hqV)) (mem_of_mem_nhds hBn) hp)⟩
  obtain ⟨ε, hε, M, hMo, hM, hpM, hB⟩ := exists_box (hU.isOpen.mem_nhds hp.1)
  obtain ⟨r, hr, hrV⟩ := mem_closure_iff_nhds.1 hcl _ (box_mem_nhds hε hMo hpM)
  have hrp := hU.fst_lt_of_mem_box hj hε hMo hM hB hpM hp hcl hr hrV
  refine ⟨_, box_mem_nhds (sub_pos.2 hrp) hMo hpM, .inr ⟨fun q hq hqp ↦ ?_, fun q hq hpq ↦ ?_⟩⟩
  · have hrq : r.1 < q.1 := by linarith [hq.1.1]
    exact hU.mem_verticalPart_of_mem_box hj hε hMo hM hB hpM hp hcl hr hrV
      ⟨⟨by linarith [hr.1.1], by linarith⟩, hq.2⟩ hrq hqp
  · have hI {s : ℝ × Y} (hs : s ∈ Ico p.1 (p.1 + ε) ×ˢ M) : s ∈ Ioo (p.1 - ε) (p.1 + ε) ×ˢ M :=
      ⟨⟨by linarith [hs.1.1], hs.1.2⟩, hs.2⟩
    exact subset_rightPart (isPreconnected_box hj ordConnected_Ico hM) (fun s hs ↦ hB (hI hs))
      (disjoint_left.2 fun s hs hsV ↦
        (hU.fst_lt_of_mem_box hj hε hMo hM hB hpM hp hcl (hI hs) hsV).not_ge hs.1.1)
      ⟨⟨le_rfl, by linarith⟩, hpM⟩ hp ⟨⟨hpq, by linarith [hq.1.2, hr.1.1]⟩, hq.2⟩

/-- **Local structure of the left part**, the mirror image of
`TauCeti.HasSeparatingVerticals.exists_nhds_of_mem_rightPart`. -/
theorem exists_nhds_of_mem_leftPart (hp : p ∈ leftPart U) :
    ∃ B ∈ 𝓝 p, B ⊆ leftPart U ∨
      (∀ q ∈ B, p.1 < q.1 → q ∈ verticalPart U) ∧ ∀ q ∈ B, q.1 ≤ p.1 → q ∈ leftPart U := by
  have h := hU.preimage_stripReflection.exists_nhds_of_mem_rightPart hj
    (p := stripReflection Y p) (by simpa using hp)
  simp only [rightPart_preimage_stripReflection, verticalPart_preimage_stripReflection] at h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨stripReflection Y ⁻¹' B, (stripReflection Y).continuous.continuousAt hB,
    h.imp (fun h q hq ↦ by simpa using h hq) fun h ↦ ⟨fun q hq hpq ↦ ?_, fun q hq hpq ↦ ?_⟩⟩
  · simpa using h.1 _ hq (by simpa using hpq)
  · simpa using h.2 _ hq (by simpa using hpq)

/-- The part of `U` outside its right part is open: the right part is relatively closed. -/
theorem isOpen_sdiff_rightPart : IsOpen (U \ rightPart U) := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨hpU, hp⟩ ↦ ?_
  have hV := isOpen_verticalPart hj hU.isOpen
  have hVd : verticalPart U ⊆ U \ rightPart U := fun q hq ↦
    ⟨verticalPart_subset hq, fun h ↦ h.2.1 hq⟩
  have hLd : leftPart U ⊆ U \ rightPart U := fun q hq ↦
    ⟨hq.1, disjoint_right.1 (hU.disjoint_rightPart_leftPart hj) hq⟩
  by_cases hpV : p ∈ verticalPart U
  · exact mem_of_superset (hV.mem_nhds hpV) hVd
  obtain ⟨B, hB, h | ⟨h, h'⟩⟩ := hU.exists_nhds_of_mem_leftPart hj
    ((hU.mem_rightPart_or_mem_leftPart hj hpU hpV).resolve_left hp)
  · exact mem_of_superset hB (h.trans hLd)
  · refine mem_of_superset hB fun q hq ↦ ?_
    rcases lt_or_ge p.1 q.1 with hpq | hpq
    · exact hVd (h q hq hpq)
    · exact hLd (h' q hq hpq)

/-- The part of `U` outside its left part is open: the left part is relatively closed. -/
theorem isOpen_sdiff_leftPart : IsOpen (U \ leftPart U) := by
  have h := (hU.preimage_stripReflection.isOpen_sdiff_rightPart hj).preimage
    (stripReflection Y).continuous
  rw [rightPart_preimage_stripReflection, ← preimage_sdiff, ← preimage_comp] at h
  convert h using 1
  ext p
  simp

end HasSeparatingVerticals

end TauCeti
