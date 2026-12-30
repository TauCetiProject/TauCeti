/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
public import Mathlib.Order.Cover
public import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Set.OrderIso
import TauCeti.Order.Interval.Set.Card
import TauCeti.Order.WithBotTop

/-!
# Thin posets

A partial order is *thin* when every interval `[x, z]` with `x ⋖ y ⋖ z` for some `y` has exactly
four elements, that is, when there are exactly two elements strictly between `x` and `z`. In a
graded poset these are the intervals of rank two. Face lattices of polytopes are thin, and so are
the face posets of regular cell decompositions of spheres after a least and a greatest element are
adjoined.

Whether the added elements are included matters. `TauCeti.isThin_withBot_withTop_iff` says what
thinness of `WithBot (WithTop P)` means for `P`: besides thinness of `P` itself there is a condition
at the bottom, a condition at the top, and one for the elements that are both minimal and maximal.
The two-element chain is thin, but it is not thin after the two elements are adjoined.

## Main definitions

* `TauCeti.IsThin`: thinness of a partial order.

## Main results

* `TauCeti.isThin_iff_ncard_Ioo`: thinness in terms of the open intervals.
* `TauCeti.isThin_orderDual_iff`: a partial order is thin if and only if its dual is.
* `TauCeti.isThin_withBot_withTop_iff`: thinness after adjoining a least and a greatest element.
* `TauCeti.isThin_withBot_withTop_iff_of_isAntichain`: the case of an antichain.
* `TauCeti.isThin_finset`: the finite subsets of a type form a thin partial order.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984),
  7--16, Section 4.
-/

public section

open Set

namespace TauCeti

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- A partial order is **thin** when every interval `[x, z]` that contains a chain `x ⋖ y ⋖ z` of
covers has exactly four elements. -/
def IsThin (Q : Type*) [PartialOrder Q] : Prop :=
  ∀ ⦃x y z : Q⦄, x ⋖ y → y ⋖ z → (Icc x z).ncard = 4

/-- Thinness unfolds to the count of the intervals `[x, z]` with `x ⋖ y ⋖ z`. -/
theorem isThin_iff :
    IsThin Q ↔ ∀ ⦃x y z : Q⦄, x ⋖ y → y ⋖ z → (Icc x z).ncard = 4 :=
  Iff.rfl

/-- A partial order is thin if and only if there are exactly two elements strictly between `x` and
`z` whenever `x ⋖ y ⋖ z` for some `y`. -/
theorem isThin_iff_ncard_Ioo :
    IsThin Q ↔ ∀ ⦃x y z : Q⦄, x ⋖ y → y ⋖ z → (Ioo x z).ncard = 2 :=
  forall₅_congr fun x y z hxy hyz => by
    by_cases hfin : (Ioo x z).Finite
    · rw [ncard_Icc_eq_ncard_Ioo_add_two (hxy.lt.trans hyz.lt) hfin]
      omega
    · have hinf : (Icc x z).Infinite := fun h => hfin (h.subset Ioo_subset_Icc_self)
      rw [hinf.ncard, Set.Infinite.ncard hfin]
      omega

private theorem IsThin.dual (h : IsThin Q) : IsThin Qᵒᵈ := fun x y z hxy hyz => by
  rw [← OrderDual.toDual_ofDual x, ← OrderDual.toDual_ofDual z, Icc_toDual,
    ncard_preimage_of_injective_subset_range OrderDual.ofDual.injective (by simp)]
  exact h hyz.ofDual hxy.ofDual

/-- A partial order is thin if and only if its order dual is. -/
@[simp]
theorem isThin_orderDual_iff : IsThin Qᵒᵈ ↔ IsThin Q :=
  ⟨fun h => h.dual, IsThin.dual⟩

private theorem IsThin.of_orderIso (h : IsThin Q) (e : P ≃o Q) : IsThin P :=
  fun x y z hxy hyz => by
    rw [← ncard_image_of_injective _ e.injective, OrderIso.image_Icc]
    exact h ((apply_covBy_apply_iff e).mpr hxy) ((apply_covBy_apply_iff e).mpr hyz)

/-- Order isomorphisms preserve thinness. -/
theorem _root_.OrderIso.isThin_iff (e : P ≃o Q) : IsThin P ↔ IsThin Q :=
  ⟨fun h => h.of_orderIso e.symm, fun h => h.of_orderIso e⟩

/-- **Thinness after adjoining a least and a greatest element.** `WithBot (WithTop P)` is thin if
and only if `P` is thin, every element that covers a minimal element is above exactly two elements,
every element covered by a maximal element is below exactly two elements, and `P` has exactly two
elements if some element is both minimal and maximal. -/
theorem isThin_withBot_withTop_iff :
    IsThin (WithBot (WithTop P)) ↔ IsThin P ∧
      (∀ ⦃x y : P⦄, IsMin x → x ⋖ y → (Iio y).ncard = 2) ∧
      (∀ ⦃x y : P⦄, x ⋖ y → IsMax y → (Ioi x).ncard = 2) ∧
      ∀ ⦃x : P⦄, IsMin x → IsMax x → Nat.card P = 2 := by
  have hmin {a : P} : ⊥ ⋖ ((a : WithTop P) : WithBot (WithTop P)) ↔ IsMin a := by
    rw [WithBot.bot_covBy_coe, WithTop.isMin_coe_iff]
  have hmax {a : P} : ((a : WithTop P) : WithBot (WithTop P)) ⋖ ⊤ ↔ IsMax a := by
    rw [← WithBot.coe_top, WithBot.coe_covBy_coe, WithTop.coe_covBy_top]
  have hcov {a b : P} : ((a : WithTop P) : WithBot (WithTop P)) ⋖ ((b : WithTop P) :) ↔ a ⋖ b := by
    rw [WithBot.coe_covBy_coe, WithTop.coe_covBy_coe]
  have hcoe (a b : P) : (Ioo ((a : WithTop P) : WithBot (WithTop P)) ((b : WithTop P) :)).ncard =
      (Ioo a b).ncard := by
    simp
  have hbot (b : P) : (Ioo ⊥ ((b : WithTop P) : WithBot (WithTop P))).ncard = (Iio b).ncard := by
    simp
  have htop (a : P) : (Ioo ((a : WithTop P) : WithBot (WithTop P)) ⊤).ncard = (Ioi a).ncard := by
    rw [← WithBot.coe_top, WithBot.ncard_Ioo_coe_coe, WithTop.ncard_Ioo_coe_top]
  rw [isThin_iff_ncard_Ioo, isThin_iff_ncard_Ioo]
  refine ⟨fun h => ⟨fun x y z hxy hyz => ?_, fun x y hx hxy => ?_, fun x y hxy hy => ?_,
    fun x hx hx' => ?_⟩, fun ⟨hP, hb, ht, hbt⟩ x y z hxy hyz => ?_⟩
  · exact (hcoe x z).symm.trans (h (hcov.mpr hxy) (hcov.mpr hyz))
  · exact (hbot y).symm.trans (h (hmin.mpr hx) (hcov.mpr hxy))
  · exact (htop x).symm.trans (h (hcov.mpr hxy) (hmax.mpr hy))
  · exact WithBotTop.ncard_Ioo_bot_top.symm.trans (h (hmin.mpr hx) (hmax.mpr hx'))
  · obtain ⟨p, rfl⟩ : ∃ p : P, y = ((p : WithTop P) : WithBot (WithTop P)) := by
      obtain ⟨p, rfl⟩ := WithBotTop.range_coe.symm.subset
        ⟨bot_le.trans_lt hxy.lt, hyz.lt.trans_le le_top⟩
      exact ⟨p, rfl⟩
    induction x with
    | bot =>
      induction z with
      | bot => exact absurd hyz.lt not_lt_bot
      | coe z =>
        induction z with
        | top => exact WithBotTop.ncard_Ioo_bot_top.trans (hbt (hmin.mp hxy) (hmax.mp hyz))
        | coe z => exact (hbot z).trans (hb (hmin.mp hxy) (hcov.mp hyz))
    | coe x =>
      induction x with
      | top => exact absurd hxy.lt (by simp)
      | coe x =>
        induction z with
        | bot => exact absurd hyz.lt not_lt_bot
        | coe z =>
          induction z with
          | top => exact (htop x).trans (ht (hcov.mp hxy) (hmax.mp hyz))
          | coe z => exact (hcoe x z).trans (hP (hcov.mp hxy) (hcov.mp hyz))

/-- Adjoining a least and a greatest element to a nonempty antichain gives a thin partial order if
and only if the antichain has exactly two elements. -/
theorem isThin_withBot_withTop_iff_of_isAntichain [Nonempty P]
    (hP : IsAntichain (· ≤ ·) (univ : Set P)) :
    IsThin (WithBot (WithTop P)) ↔ Nat.card P = 2 := by
  have hlt (x y : P) : ¬ x < y := fun h => hP trivial trivial h.ne h.le
  have hmin (x : P) : IsMin x := isMin_iff_forall_not_lt.mpr fun y => hlt y x
  have hmax (x : P) : IsMax x := isMax_iff_forall_not_lt.mpr fun y => hlt x y
  rw [isThin_withBot_withTop_iff]
  exact ⟨fun h => h.2.2.2 (hmin (Classical.arbitrary P)) (hmax _),
    fun h => ⟨fun x y _ hxy => (hlt x y hxy.lt).elim, fun x y _ hxy => (hlt x y hxy.lt).elim,
      fun x y hxy => (hlt x y hxy.lt).elim, fun _ _ _ => h⟩⟩

/-- The finite subsets of a type form a thin partial order: if `u` is `s` with two elements added,
there are two sets strictly between `s` and `u`. -/
theorem isThin_finset (α : Type*) : IsThin (Finset α) := by
  classical
  intro s t u hst htu
  rw [← Finset.coe_Icc, ncard_coe_finset, Finset.card_Icc_finset (hst.le.trans htu.le)]
  have hs := Nat.covBy_iff_add_one_eq.mp hst.card_finset
  have ht := Nat.covBy_iff_add_one_eq.mp htu.card_finset
  rw [show u.card - s.card = 2 by omega]
  rfl

end TauCeti
