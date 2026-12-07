/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.Space
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.FieldTheory.RealClosure.Relative

/-! # Real closures at an ordering

Let `P` be an ordering of a field `F`. A *real closure of `F` at `P`* is a real closed field `R`,
algebraic over `F`, in which every element of the positive cone `P` becomes a square. Since the
squares of `R` form its unique ordering, this says exactly that the ordering of `R` restricts to
`P`, or equivalently that `F → R` is order preserving from the cone order of `P` to the order of
`R`. These are the fields over which the sign of an element, the signature of a quadratic form or
the local invariant of a Brauer class at the ordering `P` are read off.

A real closure at `P` is any field with these properties: nothing here uses or proves that two
real closures at `P` are isomorphic.

## Main definitions

* `TauCeti.OrderingSpace.IsRealClosure P R`: `R` is a real closure of `F` at the ordering `P`.

## Main results

* `TauCeti.OrderingSpace.isRealClosure_iff_comap_eq`: a real closed field algebraic over `F` is
  a real closure at `P` exactly when its ordering restricts to `P`, and
  `TauCeti.OrderingSpace.IsRealClosure.mem_cone_iff`: an element lies in `P` exactly when its
  image in a real closure at `P` is a square.
* `TauCeti.OrderingSpace.isRealClosure_iff_monotone` and
  `TauCeti.OrderingSpace.IsRealClosure.strictMono`: for an ordered real closed field algebraic
  over `F`, being a real closure at `P` means that `F → R` is monotone for the cone order of `P`,
  and then it is strictly monotone.
* `TauCeti.OrderingSpace.exists_isRealClosure`: every ordering has a real closure, in the
  universe of `F`.
* `TauCeti.OrderingSpace.isRealClosure_self`: a real closed field is a real closure of itself.
* `TauCeti.OrderingSpace.IsRealClosure.comap`: along an algebraic extension `L / F`, a real
  closure of `L` at `Q` is a real closure of `F` at the restriction of `Q`.
* `TauCeti.OrderingSpace.isRealClosure_algebraicClosure`: for a real closed field `S` over `F`,
  the elements of `S` algebraic over `F` form a real closure of `F` at the restriction of the
  ordering of `S`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), §1.3 and
  Example 7.1.4 a).
* O. Benoist, *The period-index problem for real surfaces*, Publ. Math. IHÉS 130 (2019), §6.4.
-/

public section

universe u v w

namespace TauCeti.OrderingSpace

variable {F : Type u} {L : Type v} {R : Type w} [Field F] [Field L] [Field R]

section Defs

variable [Algebra F R]

/-- `R` is a **real closure of `F` at the ordering `P`**: `R` is a real closed field, algebraic
over `F`, in which every element of the positive cone of `P` becomes a square. Equivalently, the
unique ordering of `R` (its squares) restricts to `P`
(`TauCeti.OrderingSpace.IsRealClosure.comap_eq`). -/
structure IsRealClosure (P : OrderingSpace F) (R : Type w) [Field R] [Algebra F R] : Prop where
  /-- A real closure is real closed. -/
  isRealClosed : IsRealClosed R
  /-- A real closure is algebraic over the base field. -/
  isAlgebraic : Algebra.IsAlgebraic F R
  /-- The elements of the positive cone become squares. -/
  isSquare_algebraMap {a : F} : a ∈ P.cone → IsSquare (algebraMap F R a)

variable {P P' : OrderingSpace F}

/-- Every ordering of a real closure of `F` at `P` restricts to `P`. -/
theorem IsRealClosure.comap_eq (h : P.IsRealClosure R) (Q : OrderingSpace R) :
    comap (algebraMap F R) Q = P :=
  (eq_of_cone_le fun _ ha ↦
    mem_comap_cone.mpr (Q.isPreordering.mem_of_isSquare (h.isSquare_algebraMap ha))).symm

/-- An element of `F` is nonnegative at `P` exactly when it becomes a square in a real closure
of `F` at `P`. -/
theorem IsRealClosure.mem_cone_iff (h : P.IsRealClosure R) {a : F} :
    a ∈ P.cone ↔ IsSquare (algebraMap F R a) := by
  have := h.isRealClosed
  rw [← h.comap_eq default, mem_comap_cone, mem_cone_iff_isSquare]

/-- A real closed field `R`, algebraic over `F`, is a real closure of `F` at `P` exactly when
its ordering restricts to `P`. -/
theorem isRealClosure_iff_comap_eq [IsRealClosed R] [Algebra.IsAlgebraic F R]
    (Q : OrderingSpace R) : P.IsRealClosure R ↔ comap (algebraMap F R) Q = P := by
  refine ⟨fun h ↦ h.comap_eq Q, fun hQ ↦ ⟨‹_›, ‹_›, fun {a} ha ↦ ?_⟩⟩
  rw [← hQ, mem_comap_cone] at ha
  exact (Q.mem_cone_iff_isSquare).mp ha

/-- A field is a real closure at no more than one ordering. -/
theorem IsRealClosure.eq (h : P.IsRealClosure R) (h' : P'.IsRealClosure R) : P = P' := by
  have := h.isRealClosed
  rw [← h.comap_eq default, h'.comap_eq]

section Order

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- An ordered real closed field `R`, algebraic over `F`, is a real closure of `F` at `P` exactly
when `F → R` is monotone from the cone order of `P` to the order of `R`. -/
theorem isRealClosure_iff_monotone [IsRealClosed R] [Algebra.IsAlgebraic F R] :
    P.IsRealClosure R ↔
      letI := P.linearOrder
      Monotone (algebraMap F R) := by
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  refine ⟨fun h a b hab ↦ ?_, fun hmono ↦ ⟨‹_›, ‹_›, fun {a} ha ↦ ?_⟩⟩
  · rw [← sub_nonneg, ← map_sub]
    exact (h.isSquare_algebraMap ((P.linearOrder_le_iff).mp hab)).nonneg
  · rw [← IsRealClosed.nonneg_iff_isSquare, ← map_zero (algebraMap F R)]
    exact hmono ((P.linearOrder_nonneg_iff).mpr ha)

/-- The embedding of `F` into an ordered real closure at `P` is strictly monotone for the cone
order of `P`. -/
theorem IsRealClosure.strictMono (h : P.IsRealClosure R) :
    letI := P.linearOrder
    StrictMono (algebraMap F R) := by
  let := P.linearOrder
  have := h.isRealClosed
  have := h.isAlgebraic
  exact (isRealClosure_iff_monotone.mp h).strictMono_of_injective (algebraMap F R).injective

end Order

end Defs

/-- **Existence of real closures**: every ordering `P` of `F` has a real closure, in the universe
of `F`. It is a real closure of the ordered field `F` with the cone order of `P`
(`TauCeti.RealClosure.exists_realClosure`). -/
theorem exists_isRealClosure (P : OrderingSpace F) :
    ∃ (R : Type u) (_ : Field R) (_ : Algebra F R), P.IsRealClosure R := by
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  obtain ⟨R, _, _, _, _, ι, hι, _⟩ := TauCeti.RealClosure.exists_realClosure F
  let := ι.toAlgebra
  exact ⟨R, _, _, isRealClosure_iff_monotone.mpr hι.monotone⟩

/-- A real closed field is a real closure of itself at its unique ordering. -/
theorem isRealClosure_self [IsRealClosed R] (P : OrderingSpace R) : P.IsRealClosure R where
  isRealClosed := ‹_›
  isAlgebraic := inferInstance
  isSquare_algebraMap ha := (P.mem_cone_iff_isSquare).mp ha

/-- **Real closures along an algebraic extension.** If `L / F` is algebraic, a real closure of `L`
at an ordering `Q` is a real closure of `F` at the restriction of `Q`. -/
theorem IsRealClosure.comap [Algebra F L] [Algebra L R] [Algebra F R] [IsScalarTower F L R]
    [Algebra.IsAlgebraic F L] {Q : OrderingSpace L} (h : Q.IsRealClosure R) :
    (comap (algebraMap F L) Q).IsRealClosure R where
  isRealClosed := h.isRealClosed
  isAlgebraic := by
    have := h.isAlgebraic
    exact Algebra.IsAlgebraic.trans F L R
  isSquare_algebraMap ha := by
    rw [IsScalarTower.algebraMap_apply F L R]
    exact h.isSquare_algebraMap (mem_comap_cone.mp ha)

/-- **The relative algebraic closure in a real closed field is a real closure.** For a real closed
field `S` over `F`, the elements of `S` algebraic over `F` form a real closure of `F` at the
restriction of the ordering of `S`. Every real closed field over `F` thus contains a real closure
of `F` at some ordering. -/
theorem isRealClosure_algebraicClosure (S : Type w) [Field S] [Algebra F S] [IsRealClosed S]
    (Q : OrderingSpace S) :
    (comap (algebraMap F S) Q).IsRealClosure (algebraicClosure F S) :=
  (isRealClosure_iff_comap_eq (comap (algebraMap (algebraicClosure F S) S) Q)).mpr <| by
    rw [← comap_comp_apply, ← IsScalarTower.algebraMap_eq]

end TauCeti.OrderingSpace
