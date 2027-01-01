/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Set
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Data.Fin.Parity
import Mathlib.Order.Atoms.Finite

/-!
# 1-trusses and their classification

A *1-truss* is the combinatorial shape of a finitely subdivided interval: a finite nonempty set
of points (*singular* elements, dimension `0`) and open intervals (*regular* elements,
dimension `1`), laid out from left to right. It carries two orders.

* The *face order* `⊴` is the `PartialOrder` instance of the carrier. A strict relation `a ◁ b`
  runs from an open interval `a` to a point `b` in its closure.
* The *frame order* `≼` is a second, bundled `LinearOrder`: the left-to-right order.

The axioms ask that strict face relations go from dimension `1` to dimension `0`, and that two
distinct elements are face-comparable exactly when they are adjacent in the frame order
(Dorn–Douglas, *Framed combinatorial topology*, Definition 2.9, with the dimension condition
strengthened from monotone to strict).

This file shows that a 1-truss is determined by its frame order and dimension map, and classifies
1-trusses. Frame-order statements are made through the type synonym `OneTruss.Frame`, which
carries the frame order as its `LinearOrder` instance, in the style of `OrderDual`.

* `OneTruss.dim_ne_of_covBy`: frame-adjacent elements have different dimensions, so the
  dimensions alternate (`OneTruss.val_dim_eq_add_framePos_mod_two`).
* `OneTruss.le_iff_covBy`: the face order is recovered from the frame order and the dimension:
  `a ◁ b` iff `a` and `b` are frame-adjacent and `a` is regular. Conversely
  `OneTruss.ofAlternating` builds a 1-truss from any linear order with a dimension map that
  alternates along it, and `OneTruss.faceOrder_eq` and `OneTruss.ofAlternating_frame`,
  `OneTruss.ofAlternating_dim` say that the two constructions are inverse.
* `OneTruss.sing` and `OneTruss.reg` are the sets of singular and regular elements. In a finite
  1-truss, any two distinct elements have a singular element between them
  (`OneTruss.exists_sing_between`) and a regular element between them
  (`OneTruss.exists_reg_between`).
* `OneTruss.coord n d` is the coordinate 1-truss `𝕋(n, d)` on `Fin n`, whose element `i` has
  dimension `d + i` mod `2`.
* `OneTruss.isoCoord`: every finite nonempty 1-truss `T` is isomorphic (preserving face order,
  frame order and dimension) to `𝕋(#T, dim (end₋ T))`, where `end₋ T` is the frame-minimum. The
  isomorphism is unique (`OneTruss.uniqueIsoCoord`), because isomorphisms out of a finite 1-truss
  are unique when they exist (`OneTruss.Iso.instSubsingleton`), and
  `OneTruss.nonempty_iso_coord_iff` says this is the only coordinate model `T` is isomorphic to.
  In particular `OneTruss.nonempty_iso_coord_coord_iff`: two coordinate 1-trusses with at least
  one element are isomorphic only if they are equal.

* `OneTruss.IsOpen`: both frame-endpoints are regular.
* `OneTruss.card_eq_two_mul_card_sing_add_one`: an open 1-truss with `k` singular elements has
  `2k + 1` elements.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Definition 2.9, Terminology 2.12, Remark 2.20, Definition 2.21 and Terminology 2.22.
-/

public section

namespace TauCeti

universe u v

/-- A **1-truss** structure on a type whose `PartialOrder` instance is the face order `⊴`: a
linear frame order `≼` and a dimension map to `Fin 2` (`0` for singular elements, `1` for regular
ones) such that strict faces go from dimension `1` to dimension `0`, and two elements are
face-comparable and distinct exactly when one covers the other in the frame order.

Finiteness and nonemptiness of the carrier are imposed as typeclass hypotheses where they are
used. -/
@[ext]
structure OneTruss (T : Type u) [PartialOrder T] where
  /-- The frame order, the left-to-right order of the subdivided interval. -/
  frame : LinearOrder T
  /-- The dimension: `0` for singular elements (points), `1` for regular ones (open
  intervals). -/
  dim : T → Fin 2
  /-- A strict face relation goes from a regular element to a singular one. -/
  dim_of_lt : ∀ ⦃a b : T⦄, a < b → dim a = 1 ∧ dim b = 0
  /-- Two elements are face-comparable and distinct exactly when they are frame-adjacent. -/
  lt_or_lt_iff : ∀ a b : T,
    (a < b ∨ b < a) ↔ (@CovBy T frame.toLT a b ∨ @CovBy T frame.toLT b a)

namespace OneTruss

/-! ### The face order of a linear order with an alternating dimension -/

section FaceOrder

variable {T : Type u}

/-- Frame-adjacent elements, in either order, have different alternating dimensions. -/
private lemma dim_ne_of_covBy_or {L : LinearOrder T} {dim : T → Fin 2}
    (h : ∀ a b, @CovBy T L.toLT a b → dim a ≠ dim b) {a b : T}
    (hab : @CovBy T L.toLT a b ∨ @CovBy T L.toLT b a) : dim a ≠ dim b :=
  hab.elim (h a b) fun h' => (h b a h').symm

/-- The **face order** determined by a linear frame order `L` and a dimension map that alternates
along it: `a ≤ b` iff `a = b`, or `a` and `b` are adjacent in `L` and `a` has dimension `1`. -/
@[instance_reducible]
def faceOrder (L : LinearOrder T) (dim : T → Fin 2)
    (h : ∀ a b, @CovBy T L.toLT a b → dim a ≠ dim b) : PartialOrder T where
  le a b := a = b ∨ ((@CovBy T L.toLT a b ∨ @CovBy T L.toLT b a) ∧ dim a = 1)
  lt a b := (@CovBy T L.toLT a b ∨ @CovBy T L.toLT b a) ∧ dim a = 1
  le_refl _ := Or.inl rfl
  le_trans a b c := by
    rintro (rfl | ⟨hab, ha⟩) (rfl | ⟨hbc, hb⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hbc, hb⟩
    · exact Or.inr ⟨hab, ha⟩
    · exact absurd (ha.trans hb.symm) (dim_ne_of_covBy_or h hab)
  lt_iff_le_not_ge a b := by
    refine ⟨fun hab => ⟨Or.inr hab, ?_⟩, fun ⟨hab, hba⟩ => hab.resolve_left fun he => hba ?_⟩
    · rintro (rfl | ⟨_, hb⟩)
      · exact hab.1.elim (fun h' => h'.lt.ne rfl) fun h' => h'.lt.ne rfl
      · exact dim_ne_of_covBy_or h hab.1 (hab.2.trans hb.symm)
    · exact Or.inl he.symm
  le_antisymm a b := by
    rintro (rfl | ⟨hab, ha⟩) (h' | ⟨_, hb⟩)
    · rfl
    · rfl
    · exact h'.symm
    · exact absurd (ha.trans hb.symm) (dim_ne_of_covBy_or h hab)

/-- The defining property of `OneTruss.faceOrder`. -/
lemma faceOrder_le_iff {L : LinearOrder T} {dim : T → Fin 2}
    {h : ∀ a b, @CovBy T L.toLT a b → dim a ≠ dim b} {a b : T} :
    (faceOrder L dim h).le a b ↔
      a = b ∨ ((@CovBy T L.toLT a b ∨ @CovBy T L.toLT b a) ∧ dim a = 1) :=
  Iff.rfl

/-- The strict relations of `OneTruss.faceOrder` join frame-adjacent elements, from the one of
dimension `1`. -/
lemma faceOrder_lt_iff {L : LinearOrder T} {dim : T → Fin 2}
    {h : ∀ a b, @CovBy T L.toLT a b → dim a ≠ dim b} {a b : T} :
    (faceOrder L dim h).lt a b ↔ (@CovBy T L.toLT a b ∨ @CovBy T L.toLT b a) ∧ dim a = 1 :=
  Iff.rfl

/-- A linear order with a dimension map alternating along it is a 1-truss for its
`OneTruss.faceOrder`. -/
def ofAlternating (L : LinearOrder T) (dim : T → Fin 2)
    (h : ∀ a b, @CovBy T L.toLT a b → dim a ≠ dim b) :
    @OneTruss T (faceOrder L dim h) :=
  -- The structure's `PartialOrder` parameter is given explicitly: the local instance `L` would
  -- otherwise be synthesized for it.
  @OneTruss.mk T (faceOrder L dim h) L dim
    (fun a b hab => by
      obtain ⟨hcov, ha⟩ := faceOrder_lt_iff.1 hab
      have := dim_ne_of_covBy_or h hcov
      omega)
    (fun a b => by
      refine ⟨fun hab => hab.elim (fun h' => (faceOrder_lt_iff.1 h').1)
        fun h' => (faceOrder_lt_iff.1 h').1.symm, fun hab => ?_⟩
      have := dim_ne_of_covBy_or h hab
      obtain ha | hb : dim a = 1 ∨ dim b = 1 := by omega
      · exact Or.inl (faceOrder_lt_iff.2 ⟨hab, ha⟩)
      · exact Or.inr (faceOrder_lt_iff.2 ⟨hab.symm, hb⟩))

@[simp]
lemma ofAlternating_frame (L : LinearOrder T) (dim : T → Fin 2)
    (h : ∀ a b, @CovBy T L.toLT a b → dim a ≠ dim b) :
    @OneTruss.frame T (faceOrder L dim h) (ofAlternating L dim h) = L :=
  (rfl)

@[simp]
lemma ofAlternating_dim (L : LinearOrder T) (dim : T → Fin 2)
    (h : ∀ a b, @CovBy T L.toLT a b → dim a ≠ dim b) :
    @OneTruss.dim T (faceOrder L dim h) (ofAlternating L dim h) = dim :=
  (rfl)

end FaceOrder

variable {T : Type u} {S : Type v} [PartialOrder T] [PartialOrder S]

/-! ### The frame order as a type -/

/-- The carrier of a 1-truss with its frame order as `LinearOrder` instance, a type synonym in
the style of `OrderDual`: the `PartialOrder` instance of `T` itself is the face order. The body
is not exposed: use `OneTruss.toFrame` to pass between the two types. -/
def Frame (_t : OneTruss T) : Type u :=
  T

@[no_expose]
noncomputable instance (t : OneTruss T) : LinearOrder t.Frame :=
  t.frame

@[no_expose]
noncomputable instance (t : OneTruss T) [Fintype T] : Fintype t.Frame :=
  inferInstanceAs (Fintype T)

instance (t : OneTruss T) [Finite T] : Finite t.Frame :=
  inferInstanceAs (Finite T)

instance (t : OneTruss T) [Nonempty T] : Nonempty t.Frame :=
  inferInstanceAs (Nonempty T)

/-- The identity map from the carrier of a 1-truss to the carrier with its frame order. -/
noncomputable def toFrame (t : OneTruss T) : T ≃ t.Frame :=
  Equiv.refl T

/-- The order of `OneTruss.Frame` on `OneTruss.toFrame` is the frame order `t.frame`. -/
lemma toFrame_le_toFrame_iff (t : OneTruss T) {a b : T} :
    t.toFrame a ≤ t.toFrame b ↔ @LE.le T t.frame.toLE a b :=
  Iff.rfl

/-- The strict order of `OneTruss.Frame` on `OneTruss.toFrame` is that of the frame order. -/
lemma toFrame_lt_toFrame_iff (t : OneTruss T) {a b : T} :
    t.toFrame a < t.toFrame b ↔ @LT.lt T t.frame.toLT a b :=
  Iff.rfl

/-- Covering in `OneTruss.Frame` on `OneTruss.toFrame` is covering in the frame order. -/
lemma toFrame_covBy_toFrame_iff (t : OneTruss T) {a b : T} :
    t.toFrame a ⋖ t.toFrame b ↔ @CovBy T t.frame.toLT a b :=
  Iff.rfl

/-- The second axiom of a 1-truss, through `OneTruss.toFrame`. -/
lemma lt_or_lt_iff_covBy (t : OneTruss T) {a b : T} :
    (a < b ∨ b < a) ↔ (t.toFrame a ⋖ t.toFrame b ∨ t.toFrame b ⋖ t.toFrame a) := by
  rw [toFrame_covBy_toFrame_iff, toFrame_covBy_toFrame_iff]
  exact t.lt_or_lt_iff a b

/-! ### Dimensions alternate, and the face order is recovered -/

/-- Frame-adjacent elements of a 1-truss have different dimensions. -/
lemma dim_ne_of_covBy (t : OneTruss T) {a b : T} (h : t.toFrame a ⋖ t.toFrame b) :
    t.dim a ≠ t.dim b := by
  rcases t.lt_or_lt_iff_covBy.2 (Or.inl h) with hab | hba
  · rw [(t.dim_of_lt hab).1, (t.dim_of_lt hab).2]
    decide
  · rw [(t.dim_of_lt hba).1, (t.dim_of_lt hba).2]
    decide

/-- The strict face order of a 1-truss is recovered from the frame order and the dimension:
`a ◁ b` iff `a` and `b` are frame-adjacent and `a` is regular. -/
lemma lt_iff_covBy (t : OneTruss T) {a b : T} :
    a < b ↔ (t.toFrame a ⋖ t.toFrame b ∨ t.toFrame b ⋖ t.toFrame a) ∧ t.dim a = 1 := by
  refine ⟨fun hab => ⟨t.lt_or_lt_iff_covBy.1 (Or.inl hab), (t.dim_of_lt hab).1⟩,
    fun ⟨hcov, ha⟩ => (t.lt_or_lt_iff_covBy.2 hcov).resolve_right fun hba => ?_⟩
  have := (t.dim_of_lt hba).2
  rw [ha] at this
  exact absurd this (by decide)

/-- The face order of a 1-truss is recovered from the frame order and the dimension. -/
lemma le_iff_covBy (t : OneTruss T) {a b : T} :
    a ≤ b ↔ a = b ∨ ((t.toFrame a ⋖ t.toFrame b ∨ t.toFrame b ⋖ t.toFrame a) ∧ t.dim a = 1) := by
  rw [le_iff_eq_or_lt, t.lt_iff_covBy]

/-- The face order of a 1-truss is the `OneTruss.faceOrder` of its frame order and dimension:
together with `OneTruss.ofAlternating_frame` and `OneTruss.ofAlternating_dim`, the constructions
`t ↦ (t.frame, t.dim)` and `OneTruss.ofAlternating` are inverse. -/
lemma faceOrder_eq (t : OneTruss T) :
    faceOrder t.frame t.dim (fun _ _ h => t.dim_ne_of_covBy (t.toFrame_covBy_toFrame_iff.2 h)) =
      ‹PartialOrder T› :=
  PartialOrder.ext fun _ _ => by
    rw [faceOrder_le_iff, t.le_iff_covBy, toFrame_covBy_toFrame_iff, toFrame_covBy_toFrame_iff]

/-! ### Singular and regular elements -/

/-- The **singular** elements of a 1-truss: those of dimension `0`, the points. -/
def sing (t : OneTruss T) : Set T :=
  {a | t.dim a = 0}

/-- The **regular** elements of a 1-truss: those of dimension `1`, the open intervals. -/
def reg (t : OneTruss T) : Set T :=
  {a | t.dim a = 1}

lemma mem_sing_iff {t : OneTruss T} {a : T} : a ∈ t.sing ↔ t.dim a = 0 :=
  Iff.rfl

lemma mem_reg_iff {t : OneTruss T} {a : T} : a ∈ t.reg ↔ t.dim a = 1 :=
  Iff.rfl

@[simp]
lemma compl_sing (t : OneTruss T) : t.singᶜ = t.reg := by
  ext a
  rw [Set.mem_compl_iff, mem_sing_iff, mem_reg_iff]
  omega

@[simp]
lemma compl_reg (t : OneTruss T) : t.regᶜ = t.sing := by
  rw [← compl_sing, compl_compl]

@[simp]
lemma notMem_sing_iff {t : OneTruss T} {a : T} : a ∉ t.sing ↔ a ∈ t.reg := by
  rw [← compl_sing, Set.mem_compl_iff]

@[simp]
lemma notMem_reg_iff {t : OneTruss T} {a : T} : a ∉ t.reg ↔ a ∈ t.sing := by
  rw [← compl_reg, Set.mem_compl_iff]

/-- The source of a strict face relation is regular. -/
lemma mem_reg_of_lt (t : OneTruss T) {a b : T} (h : a < b) : a ∈ t.reg :=
  mem_reg_iff.2 (t.dim_of_lt h).1

/-- The target of a strict face relation is singular. -/
lemma mem_sing_of_lt (t : OneTruss T) {a b : T} (h : a < b) : b ∈ t.sing :=
  mem_sing_iff.2 (t.dim_of_lt h).2

/-- Two elements of the same dimension that are comparable in the face order are equal. -/
lemma eq_of_le_of_dim_eq (t : OneTruss T) {a b : T} (hab : a ≤ b) (hd : t.dim a = t.dim b) :
    a = b :=
  hab.eq_or_lt.resolve_right fun hlt => by
    obtain ⟨h₁, h₀⟩ := t.dim_of_lt hlt
    rw [h₁, h₀] at hd
    exact absurd hd (by decide)

/-- A singular element and a regular element are distinct. -/
lemma ne_of_mem_sing_of_mem_reg (t : OneTruss T) {a b : T} (ha : a ∈ t.sing) (hb : b ∈ t.reg) :
    a ≠ b := by
  rintro rfl
  exact notMem_sing_iff.2 hb ha

/-- An element frame-adjacent to a singular one is regular. -/
lemma mem_reg_of_mem_sing_of_covBy (t : OneTruss T) {a b : T} (ha : a ∈ t.sing)
    (h : t.toFrame a ⋖ t.toFrame b ∨ t.toFrame b ⋖ t.toFrame a) : b ∈ t.reg :=
  (t.lt_or_lt_iff_covBy.2 h).elim (fun hab => absurd (t.mem_reg_of_lt hab) (notMem_reg_iff.2 ha))
    t.mem_reg_of_lt

/-- An element frame-adjacent to a regular one is singular. -/
lemma mem_sing_of_mem_reg_of_covBy (t : OneTruss T) {a b : T} (ha : a ∈ t.reg)
    (h : t.toFrame a ⋖ t.toFrame b ∨ t.toFrame b ⋖ t.toFrame a) : b ∈ t.sing :=
  (t.lt_or_lt_iff_covBy.2 h).elim t.mem_sing_of_lt
    fun hba => absurd (t.mem_sing_of_lt hba) (notMem_sing_iff.2 ha)

/-- If `a` and `b` are distinct and face-comparable, an element other than `a` that is to the left
of `a` is to the left of `b`. -/
lemma toFrame_le_toFrame_of_lt_or_lt (t : OneTruss T) {a b c : T} (h : a < b ∨ b < a)
    (hne : c ≠ a) (hc : t.toFrame c ≤ t.toFrame a) : t.toFrame c ≤ t.toFrame b := by
  have hc' := hc.lt_of_ne (t.toFrame.injective.ne hne)
  exact (t.lt_or_lt_iff_covBy.1 h).elim (fun h' => (hc'.trans h'.lt).le) fun h' => h'.le_of_lt hc'

/-- If `a` and `b` are distinct and face-comparable, an element other than `a` that is to the right
of `a` is to the right of `b`. -/
lemma toFrame_ge_toFrame_of_lt_or_lt (t : OneTruss T) {a b c : T} (h : a < b ∨ b < a)
    (hne : c ≠ a) (hc : t.toFrame a ≤ t.toFrame c) : t.toFrame b ≤ t.toFrame c := by
  have hc' := hc.lt_of_ne (t.toFrame.injective.ne hne.symm)
  exact (t.lt_or_lt_iff_covBy.1 h).elim (fun h' => h'.ge_of_gt hc') fun h' => (h'.lt.trans hc').le

/-- A singular element to the left of `a` is to the left of every `b` with `a ≤ b` in the face
order. -/
lemma toFrame_le_toFrame_of_le (t : OneTruss T) {a b c : T} (h : a ≤ b) (hc : c ∈ t.sing)
    (hca : t.toFrame c ≤ t.toFrame a) : t.toFrame c ≤ t.toFrame b := by
  rcases h.eq_or_lt with rfl | h
  · exact hca
  · exact t.toFrame_le_toFrame_of_lt_or_lt (Or.inl h)
      (t.ne_of_mem_sing_of_mem_reg hc (t.mem_reg_of_lt h)) hca

/-- A singular element to the right of `a` is to the right of every `b` with `a ≤ b` in the face
order. -/
lemma toFrame_ge_toFrame_of_le (t : OneTruss T) {a b c : T} (h : a ≤ b) (hc : c ∈ t.sing)
    (hac : t.toFrame a ≤ t.toFrame c) : t.toFrame b ≤ t.toFrame c := by
  rcases h.eq_or_lt with rfl | h
  · exact hac
  · exact t.toFrame_ge_toFrame_of_lt_or_lt (Or.inl h)
      (t.ne_of_mem_sing_of_mem_reg hc (t.mem_reg_of_lt h)) hac

/-- If a regular element `c` of the 1-truss `t` lies to the right of `b` in the frame order, or
equals `b`, and `a ≤ b` in the face order, then `c` lies to the right of `a` or equals `a`. This
expresses that the elements to the left of a regular element are downward closed for the face
order. -/
lemma toFrame_le_toFrame_of_le_of_mem_reg (t : OneTruss T) {a b c : T} (h : a ≤ b)
    (hc : c ∈ t.reg) (hbc : t.toFrame b ≤ t.toFrame c) : t.toFrame a ≤ t.toFrame c := by
  rcases h.eq_or_lt with rfl | h
  · exact hbc
  · exact t.toFrame_ge_toFrame_of_lt_or_lt (Or.inr h)
      (t.ne_of_mem_sing_of_mem_reg (t.mem_sing_of_lt h) hc).symm hbc

/-- If a regular element `c` of the 1-truss `t` lies to the left of `b` in the frame order, or
equals `b`, and `a ≤ b` in the face order, then `c` lies to the left of `a` or equals `a`. This
expresses that the elements to the right of a regular element are downward closed for the face
order. -/
lemma toFrame_ge_toFrame_of_le_of_mem_reg (t : OneTruss T) {a b c : T} (h : a ≤ b)
    (hc : c ∈ t.reg) (hcb : t.toFrame c ≤ t.toFrame b) : t.toFrame c ≤ t.toFrame a := by
  rcases h.eq_or_lt with rfl | h
  · exact hcb
  · exact t.toFrame_le_toFrame_of_lt_or_lt (Or.inr h)
      (t.ne_of_mem_sing_of_mem_reg (t.mem_sing_of_lt h) hc).symm hcb

section Finite

variable [Finite T]

/-- In a finite 1-truss every element that is not the only one has a face-comparable neighbour. -/
private lemma exists_lt_or_lt_of_ne (t : OneTruss T) {a a' : T} (h : a ≠ a') :
    ∃ b, a < b ∨ b < a := by
  rcases lt_or_gt_of_ne (t.toFrame.injective.ne h) with h | h
  · obtain ⟨b, hb, -⟩ := exists_covBy_le_of_lt h
    obtain ⟨b, rfl⟩ := t.toFrame.surjective b
    exact ⟨b, t.lt_or_lt_iff_covBy.2 (Or.inl hb)⟩
  · obtain ⟨b, -, hb⟩ := exists_le_covBy_of_lt h
    obtain ⟨b, rfl⟩ := t.toFrame.surjective b
    exact ⟨b, t.lt_or_lt_iff_covBy.2 (Or.inr hb)⟩

/-- In a finite 1-truss a singular element that is not the only element has a regular element
below it in the face order. -/
lemma exists_lt_of_mem_sing (t : OneTruss T) {a a' : T} (ha : a ∈ t.sing) (h : a ≠ a') :
    ∃ b, b < a := by
  obtain ⟨b, hb | hb⟩ := t.exists_lt_or_lt_of_ne h
  · exact absurd (t.mem_reg_of_lt hb) (notMem_reg_iff.2 ha)
  · exact ⟨b, hb⟩

/-- In a finite 1-truss a regular element that is not the only element has a singular element
above it in the face order. -/
lemma exists_gt_of_mem_reg (t : OneTruss T) {a a' : T} (ha : a ∈ t.reg) (h : a ≠ a') :
    ∃ b, a < b := by
  obtain ⟨b, hb | hb⟩ := t.exists_lt_or_lt_of_ne h
  · exact ⟨b, hb⟩
  · exact absurd (t.mem_sing_of_lt hb) (notMem_sing_iff.2 ha)

/-- In a finite 1-truss, any two distinct elements have a singular element between them, possibly
one of the two. -/
lemma exists_sing_between (t : OneTruss T) {a b : T} (h : t.toFrame a < t.toFrame b) :
    ∃ c : t.sing, t.toFrame a ≤ t.toFrame c ∧ t.toFrame c ≤ t.toFrame b := by
  by_cases ha : a ∈ t.sing
  · exact ⟨⟨a, ha⟩, le_rfl, h.le⟩
  obtain ⟨c, hac, hcb⟩ := exists_covBy_le_of_lt h
  obtain ⟨c, rfl⟩ := t.toFrame.surjective c
  exact ⟨⟨c, t.mem_sing_of_mem_reg_of_covBy (notMem_sing_iff.1 ha) (Or.inl hac)⟩, hac.le, hcb⟩

/-- In a finite 1-truss `t`, if `a` precedes `b` in the frame order, then there is a regular element
between `a` and `b`, possibly `a` or `b` itself, because singular and regular elements alternate
along the frame order. -/
lemma exists_reg_between (t : OneTruss T) {a b : T} (h : t.toFrame a < t.toFrame b) :
    ∃ c : t.reg, t.toFrame a ≤ t.toFrame c ∧ t.toFrame c ≤ t.toFrame b := by
  by_cases ha : a ∈ t.reg
  · exact ⟨⟨a, ha⟩, le_rfl, h.le⟩
  obtain ⟨c, hac, hcb⟩ := exists_covBy_le_of_lt h
  obtain ⟨c, rfl⟩ := t.toFrame.surjective c
  exact ⟨⟨c, t.mem_reg_of_mem_sing_of_covBy (notMem_reg_iff.1 ha) (Or.inl hac)⟩,
    hac.le, hcb⟩

end Finite

/-! ### Frame positions and endpoints -/

section Frame

variable [Fintype T]

/-- The frame position of an element of a finite 1-truss: the unique frame-order isomorphism onto
`Fin (Fintype.card T)`. -/
noncomputable def framePos (t : OneTruss T) : t.Frame ≃o Fin (Fintype.card T) :=
  (Fintype.orderIsoFinOfCardEq t.Frame rfl).symm

variable [Nonempty T]

/-- The frame-minimum `end₋ T` of a finite nonempty 1-truss. -/
noncomputable def endMin (t : OneTruss T) : T :=
  t.toFrame.symm (t.framePos.symm ⟨0, Fintype.card_pos⟩)

/-- The frame-maximum `end₊ T` of a finite nonempty 1-truss. -/
noncomputable def endMax (t : OneTruss T) : T :=
  t.toFrame.symm (t.framePos.symm ⟨Fintype.card T - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)

@[simp]
lemma framePos_endMin (t : OneTruss T) :
    t.framePos (t.toFrame t.endMin) = ⟨0, Fintype.card_pos⟩ := by
  simp [endMin]

@[simp]
lemma framePos_endMax (t : OneTruss T) :
    t.framePos (t.toFrame t.endMax) =
      ⟨Fintype.card T - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  simp [endMax]

/-- The frame-minimum is below every element in the frame order. -/
@[simp]
lemma toFrame_endMin_le (t : OneTruss T) (a : T) : t.toFrame t.endMin ≤ t.toFrame a := by
  rw [← t.framePos.le_iff_le, framePos_endMin]
  exact Fin.mk_le_mk.2 (Nat.zero_le _)

/-- The frame-maximum is above every element in the frame order. -/
@[simp]
lemma le_toFrame_endMax (t : OneTruss T) (a : T) : t.toFrame a ≤ t.toFrame t.endMax := by
  rw [← t.framePos.le_iff_le, framePos_endMax]
  exact Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt (t.framePos (t.toFrame a)).isLt)

/-- An element below every element in the frame order is the frame-minimum. -/
lemma eq_endMin_of_forall_ge (t : OneTruss T) {a : T}
    (h : ∀ b, t.toFrame a ≤ t.toFrame b) : a = t.endMin :=
  t.toFrame.injective ((h _).antisymm (t.toFrame_endMin_le a))

/-- An element above every element in the frame order is the frame-maximum. -/
lemma eq_endMax_of_forall_le (t : OneTruss T) {a : T}
    (h : ∀ b, t.toFrame b ≤ t.toFrame a) : a = t.endMax :=
  t.toFrame.injective ((t.le_toFrame_endMax a).antisymm (h _))

/-- The frame-minimum is the only minimal element of the frame order. -/
@[simp]
lemma isMin_toFrame_iff (t : OneTruss T) {a : T} : IsMin (t.toFrame a) ↔ a = t.endMin := by
  have h : IsBot (t.toFrame t.endMin) := t.toFrame.surjective.forall.2 t.toFrame_endMin_le
  exact h.isMin_iff.trans t.toFrame.injective.eq_iff

/-- The frame-maximum is the only maximal element of the frame order. -/
@[simp]
lemma isMax_toFrame_iff (t : OneTruss T) {a : T} : IsMax (t.toFrame a) ↔ a = t.endMax := by
  have h : IsTop (t.toFrame t.endMax) := t.toFrame.surjective.forall.2 t.le_toFrame_endMax
  exact h.isMax_iff.trans t.toFrame.injective.eq_iff

/-- The dimensions of a finite nonempty 1-truss alternate along the frame order, starting from
the dimension of the frame-minimum. -/
lemma val_dim_eq_add_framePos_mod_two (t : OneTruss T) (a : T) :
    (t.dim a : ℕ) = (t.dim t.endMin + t.framePos (t.toFrame a)) % 2 := by
  suffices key : ∀ k (hk : k < Fintype.card T),
      (t.dim (t.toFrame.symm (t.framePos.symm ⟨k, hk⟩)) : ℕ) = (t.dim t.endMin + k) % 2 by
    simpa using key _ (t.framePos (t.toFrame a)).isLt
  intro k
  induction k with
  | zero =>
    intro hk
    rw [Nat.add_zero, Nat.mod_eq_of_lt (Fin.isLt _), endMin]
  | succ k ih =>
    intro hk
    have hcov : t.toFrame (t.toFrame.symm (t.framePos.symm ⟨k, by omega⟩)) ⋖
        t.toFrame (t.toFrame.symm (t.framePos.symm ⟨k + 1, hk⟩)) := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (apply_covBy_apply_iff t.framePos.symm).2 (by simp)
    have hne := Fin.val_ne_of_ne (t.dim_ne_of_covBy hcov)
    have h2 := (t.dim (t.toFrame.symm (t.framePos.symm ⟨k + 1, hk⟩))).isLt
    have h1 := (t.dim (t.toFrame.symm (t.framePos.symm ⟨k, by omega⟩))).isLt
    have := ih (by omega)
    omega

/-- The dimension of the frame-maximum of a finite nonempty 1-truss, from the dimension of the
frame-minimum and the number of elements. -/
lemma val_dim_endMax (t : OneTruss T) :
    (t.dim t.endMax : ℕ) = (t.dim t.endMin + (Fintype.card T - 1)) % 2 := by
  rw [val_dim_eq_add_framePos_mod_two, framePos_endMax]

end Frame

/-! ### Isomorphisms -/

/-- An **isomorphism of 1-trusses**: an isomorphism of face orders that also preserves the frame
order and the dimension. -/
structure Iso (t : OneTruss T) (s : OneTruss S) where
  /-- The underlying isomorphism of face orders. -/
  toOrderIso : T ≃o S
  /-- An isomorphism preserves and reflects the frame order. -/
  toFrame_le_toFrame_iff' : ∀ a b,
    t.toFrame a ≤ t.toFrame b ↔ s.toFrame (toOrderIso a) ≤ s.toFrame (toOrderIso b)
  /-- An isomorphism preserves the dimension. -/
  dim_apply' : ∀ a, s.dim (toOrderIso a) = t.dim a

namespace Iso

variable {U : Type*} [PartialOrder U] {t : OneTruss T} {s : OneTruss S} {r : OneTruss U}

instance : EquivLike (t.Iso s) T S where
  coe f := f.toOrderIso
  inv f := f.toOrderIso.symm
  left_inv f := f.toOrderIso.left_inv
  right_inv f := f.toOrderIso.right_inv
  coe_injective' f g h _ := by
    cases f
    cases g
    congr
    exact OrderIso.ext h

instance : OrderIsoClass (t.Iso s) T S where
  map_le_map_iff f := f.toOrderIso.le_iff_le

@[simp]
lemma coe_toOrderIso (f : t.Iso s) : ⇑f.toOrderIso = f :=
  rfl

@[ext]
lemma ext {f g : t.Iso s} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext _ _ h

/-- An isomorphism of 1-trusses preserves and reflects the frame order. -/
@[simp]
lemma toFrame_apply_le_toFrame_apply_iff (f : t.Iso s) {a b : T} :
    s.toFrame (f a) ≤ s.toFrame (f b) ↔ t.toFrame a ≤ t.toFrame b :=
  (f.toFrame_le_toFrame_iff' a b).symm

/-- An isomorphism of 1-trusses preserves the dimension. -/
@[simp]
lemma dim_apply (f : t.Iso s) (a : T) : s.dim (f a) = t.dim a :=
  f.dim_apply' a

/-- An isomorphism of 1-trusses preserves and reflects singular elements. -/
@[simp]
lemma apply_mem_sing_iff (f : t.Iso s) {a : T} : f a ∈ s.sing ↔ a ∈ t.sing := by
  rw [mem_sing_iff, mem_sing_iff, dim_apply]

/-- An isomorphism of 1-trusses preserves and reflects regular elements. -/
@[simp]
lemma apply_mem_reg_iff (f : t.Iso s) {a : T} : f a ∈ s.reg ↔ a ∈ t.reg := by
  rw [mem_reg_iff, mem_reg_iff, dim_apply]

/-- The identity isomorphism of a 1-truss. -/
def refl (t : OneTruss T) : t.Iso t where
  toOrderIso := OrderIso.refl T
  toFrame_le_toFrame_iff' _ _ := Iff.rfl
  dim_apply' _ := rfl

/-- The inverse of an isomorphism of 1-trusses. -/
def symm (f : t.Iso s) : s.Iso t where
  toOrderIso := f.toOrderIso.symm
  toFrame_le_toFrame_iff' a b := by
    rw [f.toFrame_le_toFrame_iff', OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  dim_apply' a := by rw [← f.dim_apply', OrderIso.apply_symm_apply]

/-- The composite of two isomorphisms of 1-trusses. -/
def trans (f : t.Iso s) (g : s.Iso r) : t.Iso r where
  toOrderIso := f.toOrderIso.trans g.toOrderIso
  toFrame_le_toFrame_iff' a b :=
    (f.toFrame_le_toFrame_iff' a b).trans (g.toFrame_le_toFrame_iff' _ _)
  dim_apply' a := (g.dim_apply' _).trans (f.dim_apply' a)

@[simp]
lemma refl_apply (a : T) : Iso.refl t a = a :=
  (rfl)

@[simp]
lemma symm_apply_apply (f : t.Iso s) (a : T) : f.symm (f a) = a :=
  f.toOrderIso.symm_apply_apply a

@[simp]
lemma apply_symm_apply (f : t.Iso s) (b : S) : f (f.symm b) = b :=
  f.toOrderIso.apply_symm_apply b

@[simp]
lemma trans_apply (f : t.Iso s) (g : s.Iso r) (a : T) : f.trans g a = g (f a) :=
  (rfl)

/-- The inverse of the `EquivLike` structure on isomorphisms of 1-trusses is
`OneTruss.Iso.symm`. -/
@[simp]
lemma equivLike_inv_eq_symm (f : t.Iso s) : EquivLike.inv f = f.symm :=
  (rfl)

@[simp]
lemma symm_symm (f : t.Iso s) : f.symm.symm = f :=
  (rfl)

@[simp]
lemma refl_symm : (Iso.refl t).symm = Iso.refl t :=
  (rfl)

@[simp]
lemma refl_trans (f : t.Iso s) : (Iso.refl t).trans f = f := by
  ext
  simp

@[simp]
lemma trans_refl (f : t.Iso s) : f.trans (Iso.refl s) = f := by
  ext
  simp

@[simp]
lemma self_trans_symm (f : t.Iso s) : f.trans f.symm = Iso.refl t := by
  ext
  simp

@[simp]
lemma symm_trans_self (f : t.Iso s) : f.symm.trans f = Iso.refl s := by
  ext
  simp

lemma symm_trans (f : t.Iso s) (g : s.Iso r) : (f.trans g).symm = g.symm.trans f.symm :=
  (rfl)

lemma trans_assoc {V : Type*} [PartialOrder V] {q : OneTruss V} (f : t.Iso s) (g : s.Iso r)
    (h : r.Iso q) : (f.trans g).trans h = f.trans (g.trans h) :=
  (rfl)

/-- The isomorphism of frame orders induced by an equivalence preserving and reflecting the
frame order. -/
private noncomputable def frameIsoOfEquiv (e : T ≃ S)
    (he : ∀ a b, t.toFrame a ≤ t.toFrame b ↔ s.toFrame (e a) ≤ s.toFrame (e b)) :
    t.Frame ≃o s.Frame where
  toEquiv := t.toFrame.symm.trans (e.trans s.toFrame)
  map_rel_iff' {a b} := by
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, ← he,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma frameIsoOfEquiv_apply (e : T ≃ S)
    (he : ∀ a b, t.toFrame a ≤ t.toFrame b ↔ s.toFrame (e a) ≤ s.toFrame (e b)) (a : T) :
    frameIsoOfEquiv e he (t.toFrame a) = s.toFrame (e a) := by
  rw [frameIsoOfEquiv, RelIso.coe_fn_mk, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.trans_apply]

/-- The isomorphism of frame orders underlying an isomorphism of 1-trusses. -/
noncomputable def toFrameIso (f : t.Iso s) : t.Frame ≃o s.Frame :=
  frameIsoOfEquiv f fun _ _ => by
    rw [EquivLike.coe_coe, toFrame_apply_le_toFrame_apply_iff]

@[simp]
lemma toFrameIso_apply (f : t.Iso s) (a : T) : f.toFrameIso (t.toFrame a) = s.toFrame (f a) := by
  rw [toFrameIso, frameIsoOfEquiv_apply, EquivLike.coe_coe]

@[simp]
lemma toFrameIso_refl : (Iso.refl t).toFrameIso = OrderIso.refl t.Frame := by
  ext a
  obtain ⟨a, rfl⟩ := t.toFrame.surjective a
  simp

@[simp]
lemma toFrameIso_symm (f : t.Iso s) : f.symm.toFrameIso = f.toFrameIso.symm := by
  ext b
  obtain ⟨b, rfl⟩ := s.toFrame.surjective b
  rw [OrderIso.eq_symm_apply]
  simp

@[simp]
lemma toFrameIso_trans (f : t.Iso s) (g : s.Iso r) :
    (f.trans g).toFrameIso = f.toFrameIso.trans g.toFrameIso := by
  ext a
  obtain ⟨a, rfl⟩ := t.toFrame.surjective a
  simp

/-- An equivalence preserving and reflecting the frame order and preserving the dimension is an
isomorphism of 1-trusses: the face order is preserved automatically, since it is determined by
the frame order and the dimension. -/
def ofFrame (e : T ≃ S) (he : ∀ a b, t.toFrame a ≤ t.toFrame b ↔ s.toFrame (e a) ≤ s.toFrame (e b))
    (hd : ∀ a, s.dim (e a) = t.dim a) : t.Iso s where
  toOrderIso :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by
        have hcov : ∀ x y, s.toFrame (e x) ⋖ s.toFrame (e y) ↔ t.toFrame x ⋖ t.toFrame y :=
          fun x y => by
            rw [← frameIsoOfEquiv_apply e he, ← frameIsoOfEquiv_apply e he]
            exact apply_covBy_apply_iff _
        simp only [s.le_iff_covBy, t.le_iff_covBy, hcov, hd,
          e.apply_eq_iff_eq] }
  toFrame_le_toFrame_iff' := he
  dim_apply' := hd

@[simp]
lemma ofFrame_apply (e : T ≃ S)
    (he : ∀ a b, t.toFrame a ≤ t.toFrame b ↔ s.toFrame (e a) ≤ s.toFrame (e b))
    (hd : ∀ a, s.dim (e a) = t.dim a) (a : T) : ofFrame e he hd a = e a :=
  (rfl)

/-- Isomorphisms out of a finite 1-truss are unique when they exist: they are in particular
isomorphisms of finite frame orders. -/
instance instSubsingleton [Finite T] : Subsingleton (t.Iso s) :=
  ⟨fun f g => ext fun a => s.toFrame.injective <| by
    rw [← toFrameIso_apply, ← toFrameIso_apply, Subsingleton.elim f.toFrameIso g.toFrameIso]⟩

variable [Fintype T] [Fintype S] [Nonempty T] [Nonempty S]

/-- An isomorphism of finite nonempty 1-trusses sends the frame-minimum to the frame-minimum. -/
@[simp]
lemma map_endMin (f : t.Iso s) : f t.endMin = s.endMin :=
  s.eq_endMin_of_forall_ge fun b => by
    rw [← f.apply_symm_apply b, toFrame_apply_le_toFrame_apply_iff]
    exact t.toFrame_endMin_le _

/-- An isomorphism of finite nonempty 1-trusses sends the frame-maximum to the frame-maximum. -/
@[simp]
lemma map_endMax (f : t.Iso s) : f t.endMax = s.endMax :=
  s.eq_endMax_of_forall_le fun b => by
    rw [← f.apply_symm_apply b, toFrame_apply_le_toFrame_apply_iff]
    exact t.le_toFrame_endMax _

end Iso

/-! ### The coordinate 1-trusses -/

/-- The carrier of the coordinate 1-truss `𝕋(n, d)`: a copy of `Fin n` whose `PartialOrder`
instance is the face order of `OneTruss.coord n d`. The body is not exposed: use
`OneTruss.Coord.toFin` to pass between the two types. -/
def Coord (n : ℕ) (_d : Fin 2) : Type :=
  Fin n

namespace Coord

variable {n : ℕ} {d : Fin 2}

/-- The identification of the carrier of `𝕋(n, d)` with `Fin n`. -/
noncomputable def toFin : Coord n d ≃ Fin n :=
  Equiv.refl _

/-- The frame order of `𝕋(n, d)`: the order of `Fin n`. It is not an instance: the
`PartialOrder` instance of `OneTruss.Coord n d` is the face order. -/
@[instance_reducible]
private noncomputable def frameOrder : LinearOrder (Coord n d) :=
  inferInstanceAs (LinearOrder (Fin n))

/-- The dimension of element `i` of `𝕋(n, d)`: `(d + i) mod 2`. -/
private noncomputable def dim (x : Coord n d) : Fin 2 :=
  ⟨((d : ℕ) + toFin x) % 2, Nat.mod_lt _ (by omega)⟩

/-- Covering in the frame order of `𝕋(n, d)` is covering in `Fin n`. -/
private lemma frameOrder_covBy_iff {x y : Coord n d} :
    @CovBy (Coord n d) frameOrder.toLT x y ↔ (toFin x : ℕ) + 1 = toFin y :=
  (Fin.covBy_iff (a := toFin x) (b := toFin y)).trans Nat.covBy_iff_add_one_eq

/-- The dimension of `𝕋(n, d)` alternates along its frame order. -/
private lemma dim_ne_of_covBy (x y : Coord n d) (h : @CovBy (Coord n d) frameOrder.toLT x y) :
    dim x ≠ dim y := by
  have := frameOrder_covBy_iff.1 h
  simp only [dim, ne_eq, Fin.mk.injEq]
  omega

@[no_expose]
noncomputable instance : PartialOrder (Coord n d) :=
  faceOrder frameOrder dim dim_ne_of_covBy

@[no_expose]
noncomputable instance : Fintype (Coord n d) :=
  inferInstanceAs (Fintype (Fin n))

@[no_expose]
noncomputable instance : DecidableEq (Coord n d) :=
  inferInstanceAs (DecidableEq (Fin n))

instance [NeZero n] : Nonempty (Coord n d) :=
  inferInstanceAs (Nonempty (Fin n))

instance : Subsingleton (Coord 1 d) :=
  toFin.subsingleton

@[simp]
lemma card : Fintype.card (Coord n d) = n :=
  Fintype.card_fin n

end Coord

/-- The **coordinate 1-truss** `𝕋(n, d)`: carrier `Fin n` (as `OneTruss.Coord n d`) with its
order as frame order, element `i` of dimension `(d + i) mod 2`, and face order generated by
`i ◁ i ± 1` for `i` regular. It is a 1-truss in the sense of Dorn–Douglas when `n ≥ 1`. -/
noncomputable def coord (n : ℕ) (d : Fin 2) : OneTruss (Coord n d) :=
  ofAlternating Coord.frameOrder Coord.dim Coord.dim_ne_of_covBy

variable {n : ℕ} {d : Fin 2}

/-- Element `i` of `𝕋(n, d)` has dimension `(d + i) mod 2`. -/
@[simp]
lemma val_coord_dim (x : Coord n d) : ((coord n d).dim x : ℕ) = ((d : ℕ) + Coord.toFin x) % 2 :=
  (rfl)

/-- The frame order of `𝕋(n, d)` is the order of `Fin n`. -/
@[simp]
lemma coord_toFrame_le_iff {x y : Coord n d} :
    (coord n d).toFrame x ≤ (coord n d).toFrame y ↔ Coord.toFin x ≤ Coord.toFin y :=
  Iff.rfl

/-- The strict frame order of `𝕋(n, d)` is the strict order of `Fin n`. -/
@[simp]
lemma coord_toFrame_lt_iff {x y : Coord n d} :
    (coord n d).toFrame x < (coord n d).toFrame y ↔ Coord.toFin x < Coord.toFin y :=
  Iff.rfl

/-- Frame-adjacent elements of `𝕋(n, d)` are consecutive in `Fin n`. -/
@[simp]
lemma coord_toFrame_covBy_iff {x y : Coord n d} :
    (coord n d).toFrame x ⋖ (coord n d).toFrame y ↔ (Coord.toFin x : ℕ) + 1 = Coord.toFin y :=
  Coord.frameOrder_covBy_iff

/-- The frame position of element `i` of `𝕋(n, d)` is `i`. -/
@[simp]
lemma coord_framePos (x : Coord n d) :
    (coord n d).framePos ((coord n d).toFrame x) = Fin.cast Coord.card.symm (Coord.toFin x) := by
  let F : (coord n d).Frame ≃o Fin (Fintype.card (Coord n d)) :=
    { toEquiv := ((coord n d).toFrame.symm.trans Coord.toFin).trans (finCongr Coord.card.symm)
      map_rel_iff' := fun {a b} => by
        obtain ⟨a, rfl⟩ := (coord n d).toFrame.surjective a
        obtain ⟨b, rfl⟩ := (coord n d).toFrame.surjective b
        simp }
  rw [Subsingleton.elim (coord n d).framePos F]
  simp [F]

/-- The strict face order of `𝕋(n, d)` in coordinates: `i < j` iff `i` is regular and
`j = i ± 1`. -/
lemma coord_lt_iff {x y : Coord n d} :
    x < y ↔ ((d : ℕ) + Coord.toFin x) % 2 = 1 ∧
      ((Coord.toFin x : ℕ) + 1 = Coord.toFin y ∨ (Coord.toFin y : ℕ) + 1 = Coord.toFin x) := by
  have hdim : (coord n d).dim x = 1 ↔ ((d : ℕ) + Coord.toFin x) % 2 = 1 := by
    rw [Fin.ext_iff, val_coord_dim, Fin.val_one]
  simp only [(coord n d).lt_iff_covBy, coord_toFrame_covBy_iff, hdim]
  tauto

/-- The face order of `𝕋(n, d)` in coordinates: `i ≤ j` iff `i = j`, or `i` is regular and
`j = i ± 1`. -/
lemma coord_le_iff {x y : Coord n d} :
    x ≤ y ↔ x = y ∨ (((d : ℕ) + Coord.toFin x) % 2 = 1 ∧
      ((Coord.toFin x : ℕ) + 1 = Coord.toFin y ∨ (Coord.toFin y : ℕ) + 1 = Coord.toFin x)) := by
  rw [le_iff_eq_or_lt, coord_lt_iff]

@[simp]
lemma coord_endMin [NeZero n] :
    (coord n d).endMin = Coord.toFin.symm ⟨0, Nat.pos_of_neZero n⟩ :=
  ((coord n d).eq_endMin_of_forall_ge fun b => by
    rw [coord_toFrame_le_iff, Equiv.apply_symm_apply, Fin.le_def]
    exact Nat.zero_le _).symm

@[simp]
lemma coord_endMax [NeZero n] :
    (coord n d).endMax = Coord.toFin.symm ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ :=
  ((coord n d).eq_endMax_of_forall_le fun b => by
    rw [coord_toFrame_le_iff, Equiv.apply_symm_apply, Fin.le_def]
    exact Nat.le_sub_one_of_lt (Coord.toFin b).isLt).symm

lemma coord_dim_endMin [NeZero n] : (coord n d).dim (coord n d).endMin = d := by
  ext
  simp [Nat.mod_eq_of_lt d.isLt]

/-- The only element of `𝕋(1, d)` has dimension `d`. -/
@[simp]
lemma coord_one_dim (x : Coord 1 d) : (coord 1 d).dim x = d := by
  rw [Subsingleton.elim x (coord 1 d).endMin, coord_dim_endMin]

/-! ### Classification -/

variable [Fintype T] [Nonempty T]

/-- **Classification of 1-trusses.** Every finite nonempty 1-truss `T` is isomorphic to the
coordinate 1-truss `𝕋(#T, dim (end₋ T))` through its frame positions. The isomorphism is unique
(`OneTruss.uniqueIsoCoord`), and this is the only coordinate 1-truss isomorphic to `T`
(`OneTruss.nonempty_iso_coord_iff`). -/
noncomputable def isoCoord (t : OneTruss T) :
    t.Iso (coord (Fintype.card T) (t.dim t.endMin)) :=
  Iso.ofFrame ((t.toFrame.trans t.framePos.toEquiv).trans Coord.toFin.symm)
    (fun _ _ => by simp)
    (fun a => Fin.ext (by simp [t.val_dim_eq_add_framePos_mod_two a]))

@[simp]
lemma toFin_isoCoord (t : OneTruss T) (a : T) :
    Coord.toFin (t.isoCoord a) = t.framePos (t.toFrame a) :=
  (rfl)

/-- **Classification of 1-trusses, uniqueness.** `OneTruss.isoCoord` is the only isomorphism of a
finite nonempty 1-truss `T` onto the coordinate 1-truss `𝕋(#T, dim (end₋ T))`. -/
noncomputable instance uniqueIsoCoord (t : OneTruss T) :
    Unique (t.Iso (coord (Fintype.card T) (t.dim t.endMin))) :=
  uniqueOfSubsingleton t.isoCoord

/-- A finite nonempty 1-truss `T` is isomorphic to the coordinate 1-truss `𝕋(n, d)` exactly when
`n = #T` and `d = dim (end₋ T)`. -/
theorem nonempty_iso_coord_iff (t : OneTruss T) :
    Nonempty (t.Iso (coord n d)) ↔ n = Fintype.card T ∧ d = t.dim t.endMin := by
  refine ⟨fun ⟨f⟩ => ?_, fun ⟨hn, hd⟩ => hn ▸ hd ▸ ⟨t.isoCoord⟩⟩
  have hn : n = Fintype.card T := by
    rw [Fintype.card_congr (f : T ≃ Coord n d), Coord.card]
  subst hn
  refine ⟨rfl, ?_⟩
  rw [← f.dim_apply, f.map_endMin, coord_dim_endMin]

/-- Two coordinate 1-trusses with at least one element are isomorphic only if they are equal. -/
theorem nonempty_iso_coord_coord_iff [NeZero n] {m : ℕ} {e : Fin 2} :
    Nonempty ((coord n d).Iso (coord m e)) ↔ n = m ∧ d = e := by
  rw [nonempty_iso_coord_iff, Coord.card, coord_dim_endMin, eq_comm (a := m), eq_comm (a := e)]

/-- The trivial closed 1-truss and the trivial open 1-truss are not isomorphic. -/
lemma not_nonempty_iso_coord_one_zero_one :
    ¬ Nonempty ((coord 1 0).Iso (coord 1 1)) := by
  rw [nonempty_iso_coord_coord_iff]
  simp

end OneTruss

namespace OneTruss

variable {T : Type u} [PartialOrder T] {t : OneTruss T}

/-! ### Open 1-trusses -/

/-- A 1-truss is **open** when both of its frame-endpoints are regular. -/
def IsOpen [Fintype T] [Nonempty T] (t : OneTruss T) : Prop :=
  t.endMin ∈ t.reg ∧ t.endMax ∈ t.reg

/-- A 1-truss is open if and only if both of its frame-endpoints are regular. -/
lemma isOpen_iff [Fintype T] [Nonempty T] :
    t.IsOpen ↔ t.endMin ∈ t.reg ∧ t.endMax ∈ t.reg :=
  -- Unfold the definition of openness.
  Iff.rfl

/-- An open 1-truss has no singular frame-minimum. -/
lemma endMin_notMem_sing_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen) :
    t.endMin ∉ t.sing :=
  notMem_sing_iff.2 h.1

/-- An open 1-truss has no singular frame-maximum. -/
lemma endMax_notMem_sing_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen) :
    t.endMax ∉ t.sing :=
  notMem_sing_iff.2 h.2

/-- No singular element of an open 1-truss is the frame-minimum. -/
lemma not_isMin_toFrame_of_mem_sing_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen)
    {a : t.sing} : ¬ IsMin (t.toFrame (a : T)) := fun ha =>
  endMin_notMem_sing_of_isOpen h <| (t.isMin_toFrame_iff.1 ha) ▸ a.property

/-- No singular element of an open 1-truss is the frame-maximum. -/
lemma not_isMax_toFrame_of_mem_sing_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen)
    {a : t.sing} : ¬ IsMax (t.toFrame (a : T)) := fun ha =>
  endMax_notMem_sing_of_isOpen h <| (t.isMax_toFrame_iff.1 ha) ▸ a.property

/-- A 1-truss is open if and only if its frame-minimum is regular and it has an odd number of
elements. -/
lemma isOpen_iff_dim_eq_one_and_odd_card [Fintype T] [Nonempty T] :
    t.IsOpen ↔ t.dim t.endMin = 1 ∧ Odd (Fintype.card T) := by
  have hdim := t.val_dim_endMax
  have hpos : 0 < Fintype.card T := Fintype.card_pos
  constructor
  · intro h
    have hmax : (t.dim t.endMax : ℕ) = 1 := by
      rw [← Fin.val_one, mem_reg_iff.1 h.2]
    have hmin : (t.dim t.endMin : ℕ) = 1 := by
      rw [← Fin.val_one, mem_reg_iff.1 h.1]
    rw [hmax, hmin] at hdim
    exact ⟨mem_reg_iff.1 h.1, Nat.odd_iff.2 (by omega)⟩
  · rintro ⟨hmin, hodd⟩
    rw [hmin, Fin.val_one] at hdim
    have hodd' := Nat.odd_iff.1 hodd
    refine ⟨mem_reg_iff.2 hmin, mem_reg_iff.2 (Fin.ext ?_)⟩
    rw [Fin.val_one]
    omega

/-- An open coordinate 1-truss is `𝕋(n, 1)` with `n` odd. -/
@[simp]
lemma isOpen_coord_iff {n : ℕ} {d : Fin 2} [NeZero n] :
    (coord n d).IsOpen ↔ d = 1 ∧ Odd n := by
  rw [isOpen_iff_dim_eq_one_and_odd_card, coord_dim_endMin, Coord.card]

/-! ### Singular elements of an open 1-truss -/

/-- In a 1-truss whose frame-minimum is regular, an element is singular exactly when its frame
position is odd. -/
lemma mem_sing_iff_odd_framePos [Fintype T] [Nonempty T] (h : t.endMin ∈ t.reg) {a : T} :
    a ∈ t.sing ↔ Odd (t.framePos (t.toFrame a) : ℕ) := by
  have hdim : t.dim t.endMin = 1 := mem_reg_iff.1 h
  rw [mem_sing_iff, ← Fin.val_eq_zero_iff, t.val_dim_eq_add_framePos_mod_two, hdim]
  simp only [Nat.odd_iff, Fin.val_one]
  omega

/-- In a 1-truss whose frame-minimum is regular, an element is regular exactly when its frame
position is even. -/
lemma mem_reg_iff_even_framePos [Fintype T] [Nonempty T] (h : t.endMin ∈ t.reg) {a : T} :
    a ∈ t.reg ↔ Even (t.framePos (t.toFrame a) : ℕ) := by
  rw [← notMem_sing_iff, t.mem_sing_iff_odd_framePos h, Nat.odd_iff, Nat.even_iff]
  omega

/-- Numbering of the singular elements of an open 1-truss with `2k + 1` elements. -/
noncomputable def openSingEquivFin [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) : t.sing ≃ Fin k :=
  Equiv.trans
    ((((t.toFrame.trans t.framePos.toEquiv).trans (finCongr hk)).subtypeEquiv
        fun _ => t.mem_sing_iff_odd_framePos h.1) :
      t.sing ≃ {i : Fin (2 * k + 1) // Odd (i : ℕ)})
    ((Fin.oddFinEquiv (2 * k + 1)).trans
      (finCongr (by omega : (2 * k + 1) / 2 = k)))

/-- An open 1-truss with `2k + 1` elements has `k` singular elements. -/
lemma card_sing_of_card_eq [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) : Nat.card t.sing = k := by
  rw [Nat.card_congr (t.openSingEquivFin h hk), Nat.card_fin]

/-- An open 1-truss has odd cardinality. -/
lemma odd_card_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen) : Odd (Fintype.card T) :=
  (isOpen_iff_dim_eq_one_and_odd_card.1 h).2

/-- An open 1-truss with `k` singular elements has `2k + 1` elements. -/
lemma card_eq_two_mul_card_sing_add_one [Fintype T] [Nonempty T] (h : t.IsOpen) :
    Fintype.card T = 2 * Nat.card t.sing + 1 := by
  obtain ⟨k, hk⟩ := t.odd_card_of_isOpen h
  have hcard : Fintype.card T = 2 * k + 1 := by omega
  rw [hcard, t.card_sing_of_card_eq h hcard]

/-- The numbering of a singular element of an open 1-truss is half its frame position. -/
@[simp]
lemma val_openSingEquivFin [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) (a : t.sing) :
    (t.openSingEquivFin h hk a : ℕ) = (t.framePos (t.toFrame a.val) : ℕ) / 2 := by
  simp only [openSingEquivFin, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    Fin.oddFinEquiv_apply]
  -- The restricted equivalence applies the composed frame equivalences by definition.
  rfl

/-- The `i`-th singular element of an open 1-truss has frame position `2i + 1`. -/
@[simp]
lemma framePos_openSingEquivFin_symm [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) (i : Fin k) :
    (t.framePos (t.toFrame ((t.openSingEquivFin h hk).symm i).val) : ℕ) = 2 * i + 1 := by
  have hodd := (t.mem_sing_iff_odd_framePos h.1).1 ((t.openSingEquivFin h hk).symm i).property
  have hval := t.val_openSingEquivFin h hk ((t.openSingEquivFin h hk).symm i)
  rw [Equiv.apply_symm_apply] at hval
  rw [Nat.odd_iff] at hodd
  omega

/-- The numbering of singular elements of an open 1-truss is monotone for the frame order. -/
lemma openSingEquivFin_le_iff [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) {a b : t.sing} :
    t.openSingEquivFin h hk a ≤ t.openSingEquivFin h hk b ↔
      t.toFrame a.val ≤ t.toFrame b.val := by
  have ha := (t.mem_sing_iff_odd_framePos h.1).1 a.property
  have hb := (t.mem_sing_iff_odd_framePos h.1).1 b.property
  rw [Fin.le_iff_val_le_val, val_openSingEquivFin, val_openSingEquivFin, ← t.framePos.le_iff_le,
    Fin.le_iff_val_le_val]
  rw [Nat.odd_iff] at ha hb
  omega

end OneTruss

end TauCeti
