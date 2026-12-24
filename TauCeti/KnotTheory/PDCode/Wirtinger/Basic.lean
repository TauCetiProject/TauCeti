/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.KnotTheory.PDCode.Basic

/-!
# The Wirtinger group of an oriented PD-code

The Wirtinger presentation reads a group off an oriented link diagram: one generator for each arc,
a meridian of the link, and one relation for each crossing, which conjugates the incoming
under-arc by the over-arc to get the outgoing one. `TauCeti.OrientedPDCode.WirtingerGroup D` is
this presented group for an oriented PD-code `D`. As for `TauCeti.OrientedPDCode.AlexanderModule`,
its generators are the half-edges of `D` together with its crossing-free components, and the
relations are of three kinds.

* The two half-edges of each arc have the same generator.
* At a crossing `i`, the over-strand occupies the slots `overSlot i` and `overSlot i + 2`, and it
  continues through the crossing: these two slots have the same generator.
* The under-strand enters at `underIn i` and leaves at `underOut i`, and
  `x(underOut i) = x(over) ^ ε * x(underIn i) * x(over) ^ (-ε)`, where `ε` is the sign of the
  crossing.

This is the crossing relation whose abelianized Fox derivative the Alexander module
`TauCeti.OrientedPDCode.AlexanderModule` records, with the same sign convention. Goussarov, Polyak
and Viro write the relation of an arrow as `c = a^(-ε) b a^ε`, conjugating the other way; the two
presented groups are anti-isomorphic, hence isomorphic by inversion. Identifying the
half-edges along arcs and over-strands recovers the arcs of the classical Wirtinger presentation.
The group is defined for every code, planar or not; it is a combinatorial object attached to the
code, and its identification with the fundamental group of the complement of a realization of a
planar diagram is a separate theorem, not proved here.

## Main definitions

* `TauCeti.OrientedPDCode.overSlot`, `TauCeti.OrientedPDCode.underIn`,
  `TauCeti.OrientedPDCode.underOut`: the slots of the strands at a crossing.
* `TauCeti.OrientedPDCode.wirtingerRels`: the relators of the presentation.
* `TauCeti.OrientedPDCode.WirtingerGroup`: the presented group.
* `TauCeti.OrientedPDCode.meridian`, `TauCeti.OrientedPDCode.circleMeridian`: its generators.
* `TauCeti.OrientedPDCode.wirtingerLift`: its universal property.

## Main results

* `TauCeti.OrientedPDCode.meridian_edgePair`, `TauCeti.OrientedPDCode.meridian_overSlot_add_two`
  and `TauCeti.OrientedPDCode.meridian_underOut`: the relations hold.
* `TauCeti.OrientedPDCode.wirtingerGroup_hom_ext`: homomorphisms out of the group agree when they
  agree on the generators.

## References

* M. Goussarov, M. Polyak, O. Viro, *Finite type invariants of classical and virtual knots*,
  Topology 39 (2000), 1045–1068, arXiv:math/9810073, Section 1.4 (the group of a Gauss diagram:
  one generator for each arc between arrowheads, one conjugation relation for each arrow, written
  there as `c = a^(-ε) b a^ε`, the inverse convention of ours).
* S. Kamada, *Wirtinger presentations for higher dimensional manifold knots obtained from
  diagrams*, Fund. Math. 168 (2001), Section 1.
-/

public section

namespace TauCeti.OrientedPDCode

open PDCode

variable {n : ℕ} (D : OrientedPDCode n)

/-- The first slot of the over-strand at crossing `i`: slot `1` when `overPair i` is `true` and
slot `0` otherwise. The over-strand also occupies the opposite slot `overSlot i + 2`. -/
def overSlot (i : Fin n) : Fin 4 :=
  if D.overPair i then 1 else 0

/-- The half-edge at which the under-strand enters crossing `i`. -/
def underIn (i : Fin n) : Fin (4 * n) :=
  if D.orientation (D.crossing i (D.overSlot i + 1)) then D.crossing i (D.overSlot i + 3)
  else D.crossing i (D.overSlot i + 1)

/-- The half-edge at which the under-strand leaves crossing `i`. -/
def underOut (i : Fin n) : Fin (4 * n) :=
  if D.orientation (D.crossing i (D.overSlot i + 1)) then D.crossing i (D.overSlot i + 1)
  else D.crossing i (D.overSlot i + 3)

/-- The defining equation of the over-strand slot. -/
theorem overSlot_def (i : Fin n) : D.overSlot i = if D.overPair i then 1 else 0 := (rfl)

/-- The defining equation of the incoming under-strand half-edge. -/
theorem underIn_def (i : Fin n) :
    D.underIn i =
      if D.orientation (D.crossing i (D.overSlot i + 1)) then D.crossing i (D.overSlot i + 3)
      else D.crossing i (D.overSlot i + 1) := (rfl)

/-- The defining equation of the outgoing under-strand half-edge. -/
theorem underOut_def (i : Fin n) :
    D.underOut i =
      if D.orientation (D.crossing i (D.overSlot i + 1)) then D.crossing i (D.overSlot i + 1)
      else D.crossing i (D.overSlot i + 3) := (rfl)

/-- The relators of the Wirtinger presentation, on the half-edges and the crossing-free
components: the two ends of every arc agree, the over-strand continues through every crossing,
and the outgoing under-strand is the incoming one conjugated by the over-strand. -/
def wirtingerRels : Set (FreeGroup (Fin (4 * n) ⊕ Fin D.crossinglessComponentCount)) :=
  Set.range (fun h ↦ FreeGroup.of (.inl (D.edgePair.val h)) * (FreeGroup.of (.inl h))⁻¹) ∪
    Set.range (fun i ↦ FreeGroup.of (.inl (D.crossing i (D.overSlot i + 2))) *
      (FreeGroup.of (.inl (D.crossing i (D.overSlot i))))⁻¹) ∪
    Set.range (fun i ↦ FreeGroup.of (.inl (D.underOut i)) *
      (FreeGroup.of (.inl (D.crossing i (D.overSlot i))) ^ D.crossingSign i *
        FreeGroup.of (.inl (D.underIn i)) *
        FreeGroup.of (.inl (D.crossing i (D.overSlot i))) ^ (-D.crossingSign i))⁻¹)

/-- **The Wirtinger group of an oriented PD-code**, presented by its meridians, one for each
half-edge and one for each crossing-free component, subject to `wirtingerRels`. -/
abbrev WirtingerGroup : Type := PresentedGroup D.wirtingerRels

/-- The meridian generator of a half-edge. -/
def meridian (h : Fin (4 * n)) : D.WirtingerGroup :=
  PresentedGroup.of (.inl h)

/-- The meridian generator of a crossing-free component. -/
def circleMeridian (j : Fin D.crossinglessComponentCount) : D.WirtingerGroup :=
  PresentedGroup.of (.inr j)

/-- The generator of the presentation at a half-edge is its meridian. -/
@[simp] theorem of_inl_eq_meridian (h : Fin (4 * n)) :
    (PresentedGroup.of (.inl h) : D.WirtingerGroup) = D.meridian h := (rfl)

/-- The generator of the presentation at a crossing-free component is its meridian. -/
@[simp] theorem of_inr_eq_circleMeridian (j : Fin D.crossinglessComponentCount) :
    (PresentedGroup.of (.inr j) : D.WirtingerGroup) = D.circleMeridian j := (rfl)

/-- The two half-edges of an arc have the same meridian. -/
theorem meridian_edgePair (h : Fin (4 * n)) : D.meridian (D.edgePair.val h) = D.meridian h := by
  rw [← mul_inv_eq_one]
  exact (PresentedGroup.one_of_mem (rels := D.wirtingerRels)
    (Or.inl (Or.inl ⟨h, rfl⟩))).trans rfl

/-- The over-strand continues through a crossing: its two slots have the same meridian. -/
theorem meridian_overSlot_add_two (i : Fin n) :
    D.meridian (D.crossing i (D.overSlot i + 2)) = D.meridian (D.crossing i (D.overSlot i)) := by
  rw [← mul_inv_eq_one]
  exact PresentedGroup.one_of_mem (rels := D.wirtingerRels) (Or.inl (Or.inr ⟨i, rfl⟩))

/-- **The Wirtinger relation of a crossing**: the outgoing under-strand is the incoming one
conjugated by the over-strand, to the power of the crossing sign. -/
theorem meridian_underOut (i : Fin n) :
    D.meridian (D.underOut i) =
      D.meridian (D.crossing i (D.overSlot i)) ^ D.crossingSign i * D.meridian (D.underIn i) *
        D.meridian (D.crossing i (D.overSlot i)) ^ (-D.crossingSign i) := by
  rw [← mul_inv_eq_one]
  exact PresentedGroup.one_of_mem (rels := D.wirtingerRels) (Or.inr ⟨i, rfl⟩)

variable {G : Type*} [Group G]

/-- **The universal property of the Wirtinger group**: an assignment of group elements to the
half-edges and the crossing-free components satisfying the three kinds of relations defines a
homomorphism out of the Wirtinger group. -/
def wirtingerLift (f : Fin (4 * n) → G) (g : Fin D.crossinglessComponentCount → G)
    (hedge : ∀ h, f (D.edgePair.val h) = f h)
    (hover : ∀ i, f (D.crossing i (D.overSlot i + 2)) = f (D.crossing i (D.overSlot i)))
    (hunder : ∀ i, f (D.underOut i) =
      f (D.crossing i (D.overSlot i)) ^ D.crossingSign i * f (D.underIn i) *
        f (D.crossing i (D.overSlot i)) ^ (-D.crossingSign i)) :
    D.WirtingerGroup →* G :=
  PresentedGroup.toGroup (f := Sum.elim f g) (by
    rintro r ((⟨h, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · simp [hedge]
    · simp [hover, -crossing_apply]
    · simp [hunder, -crossing_apply])

section Lift

variable {f : Fin (4 * n) → G} {g : Fin D.crossinglessComponentCount → G}
  {hedge : ∀ h, f (D.edgePair.val h) = f h}
  {hover : ∀ i, f (D.crossing i (D.overSlot i + 2)) = f (D.crossing i (D.overSlot i))}
  {hunder : ∀ i, f (D.underOut i) =
    f (D.crossing i (D.overSlot i)) ^ D.crossingSign i * f (D.underIn i) *
      f (D.crossing i (D.overSlot i)) ^ (-D.crossingSign i)}

/-- The lift sends the meridian of a half-edge to its assigned element. -/
@[simp] theorem wirtingerLift_meridian (h : Fin (4 * n)) :
    D.wirtingerLift f g hedge hover hunder (D.meridian h) = f h :=
  PresentedGroup.toGroup.of _

/-- The lift sends the meridian of a crossing-free component to its assigned element. -/
@[simp] theorem wirtingerLift_circleMeridian (j : Fin D.crossinglessComponentCount) :
    D.wirtingerLift f g hedge hover hunder (D.circleMeridian j) = g j :=
  PresentedGroup.toGroup.of _

end Lift

/-- Two homomorphisms out of the Wirtinger group agree once they agree on the meridians of the
half-edges and of the crossing-free components. -/
theorem wirtingerGroup_hom_ext {φ ψ : D.WirtingerGroup →* G}
    (h : ∀ x, φ (D.meridian x) = ψ (D.meridian x))
    (h' : ∀ j, φ (D.circleMeridian j) = ψ (D.circleMeridian j)) : φ = ψ :=
  PresentedGroup.ext fun
    | .inl x => h x
    | .inr j => h' j

end TauCeti.OrientedPDCode
