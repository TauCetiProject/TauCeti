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
import Mathlib.Order.Interval.Set.WithBotTop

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

private theorem ncard_Icc_eq_four_iff {x z : Q} (h : x < z) :
    (Icc x z).ncard = 4 ↔ (Ioo x z).ncard = 2 := by
  rw [← insert_right_Ico h.le, ← insert_left_Ioo h]
  by_cases hfin : (Ioo x z).Finite
  · rw [ncard_insert_of_notMem (by simp [h.ne']) (hfin.insert x),
      ncard_insert_of_notMem (by simp) hfin]
    omega
  · have hinf : (insert z (insert x (Ioo x z))).Infinite :=
      fun hf => hfin (hf.subset ((subset_insert _ _).trans (subset_insert _ _)))
    rw [hinf.ncard, Set.Infinite.ncard hfin]
    omega

/-- A partial order is thin if and only if there are exactly two elements strictly between `x` and
`z` whenever `x ⋖ y ⋖ z` for some `y`. -/
theorem isThin_iff_ncard_Ioo :
    IsThin Q ↔ ∀ ⦃x y z : Q⦄, x ⋖ y → y ⋖ z → (Ioo x z).ncard = 2 :=
  forall₅_congr fun _ _ _ hxy hyz => ncard_Icc_eq_four_iff (hxy.lt.trans hyz.lt)

private theorem IsThin.dual (h : IsThin Q) : IsThin Qᵒᵈ := fun x y z hxy hyz => by
  have hIcc : Icc x z = OrderDual.toDual '' Icc (OrderDual.ofDual z) (OrderDual.ofDual x) := by
    rw [OrderDual.toDual.image_eq_preimage_symm]
    ext
    simp
  rw [hIcc, ncard_image_of_injective _ OrderDual.toDual.injective]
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

omit [PartialOrder P] in
private theorem injective_coe_coe :
    Function.Injective fun p : P => ((p : WithTop P) : WithBot (WithTop P)) :=
  WithBot.coe_injective.comp WithTop.coe_injective

private theorem ncard_Ioo_coe_coe (a b : P) :
    (Ioo ((a : WithTop P) : WithBot (WithTop P)) ((b : WithTop P) : WithBot (WithTop P))).ncard =
      (Ioo a b).ncard := by
  rw [← ncard_image_of_injective _ (injective_coe_coe (P := P)), ← WithBot.image_coe_Ioo,
    ← WithTop.image_coe_Ioo, image_image]

private theorem ncard_Ioo_bot_coe (b : P) :
    (Ioo ⊥ ((b : WithTop P) : WithBot (WithTop P))).ncard = (Iio b).ncard := by
  rw [← ncard_image_of_injective _ (injective_coe_coe (P := P)), ← WithBot.image_coe_Iio,
    ← WithTop.image_coe_Iio, image_image]

private theorem ncard_Ioo_coe_top (a : P) :
    (Ioo ((a : WithTop P) : WithBot (WithTop P)) ⊤).ncard = (Ioi a).ncard := by
  rw [← ncard_image_of_injective _ (injective_coe_coe (P := P)), ← WithBot.coe_top,
    ← WithBot.image_coe_Ioo, ← WithTop.image_coe_Ioi, image_image]

private theorem ncard_Ioo_bot_top : (Ioo ⊥ (⊤ : WithBot (WithTop P))).ncard = Nat.card P := by
  rw [← ncard_univ, ← ncard_image_of_injective _ (injective_coe_coe (P := P)), ← WithBot.coe_top,
    ← WithBot.image_coe_Iio, ← WithTop.range_coe, ← image_univ, image_image]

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
  rw [isThin_iff_ncard_Ioo, isThin_iff_ncard_Ioo]
  refine ⟨fun h => ⟨fun x y z hxy hyz => ?_, fun x y hx hxy => ?_, fun x y hxy hy => ?_,
    fun x hx hx' => ?_⟩, fun ⟨hP, hb, ht, hbt⟩ x y z hxy hyz => ?_⟩
  · exact (ncard_Ioo_coe_coe x z).symm.trans (h (hcov.mpr hxy) (hcov.mpr hyz))
  · exact (ncard_Ioo_bot_coe y).symm.trans (h (hmin.mpr hx) (hcov.mpr hxy))
  · exact (ncard_Ioo_coe_top x).symm.trans (h (hcov.mpr hxy) (hmax.mpr hy))
  · exact ncard_Ioo_bot_top.symm.trans (h (hmin.mpr hx) (hmax.mpr hx'))
  · obtain ⟨p, rfl⟩ : ∃ p : P, y = ((p : WithTop P) : WithBot (WithTop P)) := by
      obtain ⟨y', rfl⟩ := WithBot.ne_bot_iff_exists.mp (bot_le.trans_lt hxy.lt).ne'
      obtain ⟨p, rfl⟩ := WithTop.ne_top_iff_exists.mp
        (WithBot.coe_lt_coe.mp (hyz.lt.trans_le le_top)).ne
      exact ⟨p, rfl⟩
    induction x with
    | bot =>
      induction z with
      | bot => exact absurd hyz.lt not_lt_bot
      | coe z =>
        induction z with
        | top => exact ncard_Ioo_bot_top.trans (hbt (hmin.mp hxy) (hmax.mp hyz))
        | coe z => exact (ncard_Ioo_bot_coe z).trans (hb (hmin.mp hxy) (hcov.mp hyz))
    | coe x =>
      induction x with
      | top => exact absurd hxy.lt (by simp)
      | coe x =>
        induction z with
        | bot => exact absurd hyz.lt not_lt_bot
        | coe z =>
          induction z with
          | top => exact (ncard_Ioo_coe_top x).trans (ht (hcov.mp hxy) (hmax.mp hyz))
          | coe z => exact (ncard_Ioo_coe_coe x z).trans (hP (hcov.mp hxy) (hcov.mp hyz))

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
  have hs := (Finset.covBy_iff_card_sdiff_eq_one.mp hst)
  have ht := (Finset.covBy_iff_card_sdiff_eq_one.mp htu)
  have hsu := hs.1.trans ht.1
  rw [← Finset.coe_Icc, ncard_coe_finset, Finset.card_Icc_finset hsu]
  have h₁ := Finset.card_sdiff_add_card_eq_card hs.1
  have h₂ := Finset.card_sdiff_add_card_eq_card ht.1
  rw [show u.card - s.card = 2 by omega]
  rfl

end TauCeti
