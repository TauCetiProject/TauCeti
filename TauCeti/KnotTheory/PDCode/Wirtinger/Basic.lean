/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import TauCeti.KnotTheory.PDCode.Visit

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

* `TauCeti.OrientedPDCode.wirtingerRels`: the relators of the presentation.
* `TauCeti.OrientedPDCode.WirtingerGroup`: the presented group.
* `TauCeti.OrientedPDCode.meridian`, `TauCeti.OrientedPDCode.circleMeridian`: its generators.
* `TauCeti.OrientedPDCode.wirtingerLift`: its universal property.

## Main results

* `TauCeti.OrientedPDCode.meridian_edgePair`, `TauCeti.OrientedPDCode.meridian_overSlot_add_two`
  and `TauCeti.OrientedPDCode.meridian_underOut`: the relations hold.
* `TauCeti.OrientedPDCode.WirtingerGroup.hom_ext`: homomorphisms out of the group agree when they
  agree on the generators.
* `TauCeti.OrientedPDCode.wirtingerGroupEquivOfZeroCrossings`: a crossing-free code has the free
  group on its circle meridians, with forward and inverse generator formulas.
* `TauCeti.OrientedPDCode.isCyclic_wirtingerGroup_unknot` and
  `TauCeti.OrientedPDCode.wirtingerGroup_unknot_mul_comm`: the crossing-free unknot
  has a cyclic, hence commutative, Wirtinger group.

## References

* M. Goussarov, M. Polyak, O. Viro, *Finite type invariants of classical and virtual knots*,
  Topology 39 (2000), 1045–1068, arXiv:math/9810073, Section 1.4 (the group of a Gauss diagram:
  one generator for each arc between arrowheads, one conjugation relation for each arrow, written
  there as `c = a^(-ε) b a^ε`, the inverse convention of ours).
-/

public section

namespace TauCeti.OrientedPDCode

open PDCode

variable {n : ℕ} (D : OrientedPDCode n)

/-- The relators of the Wirtinger presentation, on the half-edges and the crossing-free
components: the two ends of every arc agree, the over-strand continues through every crossing,
and the outgoing under-strand is the incoming one conjugated by the over-strand. -/
noncomputable def wirtingerRels :
    Set (FreeGroup (Fin (4 * n) ⊕ Fin D.crossinglessComponentCount)) :=
  Set.range (fun h ↦ FreeGroup.of (.inl (D.edgePair.val h)) * (FreeGroup.of (.inl h))⁻¹) ∪
    Set.range (fun i ↦ FreeGroup.of (.inl (D.crossing i (D.overSlot i + 2))) *
      (FreeGroup.of (.inl (D.crossing i (D.overSlot i))))⁻¹) ∪
    Set.range (fun i ↦ FreeGroup.of (.inl (D.underOut i)) *
      (FreeGroup.of (.inl (D.crossing i (D.overSlot i))) ^ D.crossingSign i *
        FreeGroup.of (.inl (D.underIn i)) *
        FreeGroup.of (.inl (D.crossing i (D.overSlot i))) ^ (-D.crossingSign i))⁻¹)

/-- The three families of defining relators of the Wirtinger presentation. -/
theorem wirtingerRels_def :
    D.wirtingerRels =
      Set.range (fun h ↦ FreeGroup.of (.inl (D.edgePair.val h)) * (FreeGroup.of (.inl h))⁻¹) ∪
    Set.range (fun i ↦ FreeGroup.of (.inl (D.crossing i (D.overSlot i + 2))) *
      (FreeGroup.of (.inl (D.crossing i (D.overSlot i))))⁻¹) ∪
    Set.range (fun i ↦ FreeGroup.of (.inl (D.underOut i)) *
      (FreeGroup.of (.inl (D.crossing i (D.overSlot i))) ^ D.crossingSign i *
        FreeGroup.of (.inl (D.underIn i)) *
        FreeGroup.of (.inl (D.crossing i (D.overSlot i))) ^ (-D.crossingSign i))⁻¹) := (rfl)

/-- **The Wirtinger group of an oriented PD-code**, presented by its meridians, one for each
half-edge and one for each crossing-free component, subject to `wirtingerRels`. -/
abbrev WirtingerGroup : Type := PresentedGroup D.wirtingerRels

/-- The meridian generator of a half-edge. -/
noncomputable def meridian (h : Fin (4 * n)) : D.WirtingerGroup :=
  PresentedGroup.of (.inl h)

/-- The meridian generator of a crossing-free component. -/
noncomputable def circleMeridian (j : Fin D.crossinglessComponentCount) : D.WirtingerGroup :=
  PresentedGroup.of (.inr j)

/-- The generator of the presentation at a half-edge is its meridian. -/
@[simp] theorem of_inl_eq_meridian (h : Fin (4 * n)) :
    (PresentedGroup.of (.inl h) : D.WirtingerGroup) = D.meridian h := (rfl)

/-- The generator of the presentation at a crossing-free component is its meridian. -/
@[simp] theorem of_inr_eq_circleMeridian (j : Fin D.crossinglessComponentCount) :
    (PresentedGroup.of (.inr j) : D.WirtingerGroup) = D.circleMeridian j := (rfl)

/-- The quotient homomorphism sends a free half-edge generator to its meridian. -/
@[simp] theorem mk_of_inl_eq_meridian (h : Fin (4 * n)) :
    PresentedGroup.mk D.wirtingerRels (FreeGroup.of (.inl h)) = D.meridian h := (rfl)

/-- The quotient homomorphism sends a free circle generator to its meridian. -/
@[simp] theorem mk_of_inr_eq_circleMeridian (j : Fin D.crossinglessComponentCount) :
    PresentedGroup.mk D.wirtingerRels (FreeGroup.of (.inr j)) = D.circleMeridian j := (rfl)

/-- The two half-edges of an arc have the same meridian. -/
@[simp] theorem meridian_edgePair (h : Fin (4 * n)) :
    D.meridian (D.edgePair.val h) = D.meridian h := by
  simpa only [mk_of_inl_eq_meridian] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := D.wirtingerRels)
      (Or.inl (Or.inl ⟨h, rfl⟩)))

/-- The over-strand continues through a crossing: its two slots have the same meridian. -/
theorem meridian_overSlot_add_two (i : Fin n) :
    D.meridian (D.crossing i (D.overSlot i + 2)) = D.meridian (D.crossing i (D.overSlot i)) := by
  simpa only [mk_of_inl_eq_meridian] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := D.wirtingerRels)
      (Or.inl (Or.inr ⟨i, rfl⟩)))

/-- **The Wirtinger relation of a crossing**: the outgoing under-strand is the incoming one
conjugated by the over-strand, to the power of the crossing sign. -/
theorem meridian_underOut (i : Fin n) :
    D.meridian (D.underOut i) =
      D.meridian (D.crossing i (D.overSlot i)) ^ D.crossingSign i * D.meridian (D.underIn i) *
        D.meridian (D.crossing i (D.overSlot i)) ^ (-D.crossingSign i) := by
  simpa only [map_mul, map_zpow, mk_of_inl_eq_meridian] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := D.wirtingerRels) (Or.inr ⟨i, rfl⟩))

variable {G : Type*} [Group G]

/-- **The universal property of the Wirtinger group**: an assignment of group elements to the
half-edges and the crossing-free components satisfying the three kinds of relations defines a
homomorphism out of the Wirtinger group. -/
noncomputable def wirtingerLift (f : Fin (4 * n) → G) (g : Fin D.crossinglessComponentCount → G)
    (hedge : ∀ h, f (D.edgePair.val h) = f h)
    (hover : ∀ i, f (D.crossing i (D.overSlot i + 2)) = f (D.crossing i (D.overSlot i)))
    (hunder : ∀ i, f (D.underOut i) =
      f (D.crossing i (D.overSlot i)) ^ D.crossingSign i * f (D.underIn i) *
        f (D.crossing i (D.overSlot i)) ^ (-D.crossingSign i)) :
    D.WirtingerGroup →* G :=
  PresentedGroup.toGroup (f := Sum.elim f g) (by
    rw [wirtingerRels_def]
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
@[ext] theorem WirtingerGroup.hom_ext {φ ψ : D.WirtingerGroup →* G}
    (h : ∀ x, φ (D.meridian x) = ψ (D.meridian x))
    (h' : ∀ j, φ (D.circleMeridian j) = ψ (D.circleMeridian j)) : φ = ψ :=
  PresentedGroup.ext fun
    | .inl x => h x
    | .inr j => h' j

/-- A crossing-free code has the free group on its circle meridians. -/
noncomputable def wirtingerGroupEquivOfZeroCrossings (D : OrientedPDCode 0) :
    D.WirtingerGroup ≃* FreeGroup (Fin D.crossinglessComponentCount) :=
  MonoidHom.toMulEquiv
    (D.wirtingerLift (fun h ↦ (Fin.cast (by decide) h).elim0) FreeGroup.of
      (fun h ↦ (Fin.cast (by decide) h).elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0))
    (FreeGroup.lift D.circleMeridian)
    (WirtingerGroup.hom_ext D (fun h ↦ (Fin.cast (by decide) h).elim0) (fun j ↦ by simp))
    (by apply FreeGroup.ext_hom; intro j; simp)

/-- The zero-crossing equivalence sends a circle meridian to its free generator. -/
@[simp] theorem wirtingerGroupEquivOfZeroCrossings_apply_circleMeridian
    (D : OrientedPDCode 0) (j : Fin D.crossinglessComponentCount) :
    D.wirtingerGroupEquivOfZeroCrossings (D.circleMeridian j) = FreeGroup.of j := by
  simp [wirtingerGroupEquivOfZeroCrossings]

/-- The inverse zero-crossing equivalence sends a free generator to its circle meridian. -/
@[simp] theorem wirtingerGroupEquivOfZeroCrossings_symm_apply_of
    (D : OrientedPDCode 0) (j : Fin D.crossinglessComponentCount) :
    D.wirtingerGroupEquivOfZeroCrossings.symm (FreeGroup.of j) = D.circleMeridian j := by
  simp [wirtingerGroupEquivOfZeroCrossings]

/-! ### The unknot -/

/-- The crossing-free unknot has a cyclic Wirtinger group. -/
instance isCyclic_wirtingerGroup_unknot (o : Bool) : IsCyclic (unknot o).WirtingerGroup := by
  have hcc : (unknot o).crossinglessComponentCount = 1 := by
    rw [← (unknot o).card_crossinglessComponents, crossinglessComponents_unknot,
      Multiset.card_singleton]
  have : Subsingleton (Fin (unknot o).crossinglessComponentCount) := by
    rw [hcc]
    infer_instance
  exact (unknot o).wirtingerGroupEquivOfZeroCrossings.isCyclic.mpr inferInstance

/-- The Wirtinger group of the crossing-free unknot is commutative because it is cyclic. -/
theorem wirtingerGroup_unknot_mul_comm (o : Bool) (a b : (unknot o).WirtingerGroup) :
    a * b = b * a := IsMulCommutative.is_comm.comm a b

end TauCeti.OrientedPDCode
