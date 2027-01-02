/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.UnitInterval
public import TauCeti.Order.Completion
import Mathlib.Data.Fintype.Order
import TauCeti.Topology.UnitInterval.OrderIso

/-!
# Examples of Dedekind completions inside the unit interval

These examples exercise the results of `TauCeti.Order.Completion` on subsets `D` of the unit
interval, a densely ordered complete linear order. The map
`DedekindCut.factorEmbedding (OrderEmbedding.subtype (· ∈ D))` sends a cut of `D` to the supremum
of its left side.

* `ratIoo` is the set of rational points of the open interval `(0, 1)`. It is order-dense, so the
  unit interval is its Dedekind completion. It has no least and no greatest element, and the
  completion adds both ends: `0` corresponds to the cut with empty left side and `1` to the cut
  with empty right side.
* If a subset `D` of a complete linear order contains the least element, no cut of `D` has an
  empty left side, and the least element corresponds to the principal cut there. An order
  isomorphism between order-dense subsets carries the least element of the one order, if it
  belongs to the subset, to the least element of the other.
* The two-element set `{0, 1}` is not order-dense. It has only two cuts, so the unit interval is
  not its Dedekind completion, and its identity map has more than one extension to an order
  isomorphism of the unit interval.
-/

public section

open Set Function DedekindCut unitInterval

namespace TauCeti.Examples.Completion

/-! ### The rational points of the open unit interval -/

/-- The rational points of the open interval `(0, 1)`, as a subset of the unit interval. -/
def ratIoo : Set I := {x | x ∈ Ioo 0 1 ∧ (x : ℝ) ∈ range ((↑) : ℚ → ℝ)}

theorem mem_ratIoo {x : I} : x ∈ ratIoo ↔ x ∈ Ioo 0 1 ∧ (x : ℝ) ∈ range ((↑) : ℚ → ℝ) :=
  Iff.rfl

/-- The rational points of `(0, 1)` are order-dense in the unit interval. -/
theorem exists_mem_ratIoo {a b : I} (hab : a < b) : ∃ d ∈ ratIoo, a < d ∧ d < b := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (Subtype.coe_lt_coe.2 hab)
  have h0 : (0 : ℝ) < q := a.property.1.trans_lt haq
  have h1 : (q : ℝ) < 1 := hqb.trans_le b.property.2
  exact ⟨⟨q, h0.le, h1.le⟩, ⟨⟨h0, h1⟩, q, rfl⟩, haq, hqb⟩

/-- There is no least rational point of `(0, 1)`. -/
instance : NoBotOrder ratIoo where
  exists_not_ge a :=
    let ⟨d, hd, _, hda⟩ := exists_mem_ratIoo a.property.1.1
    ⟨⟨d, hd⟩, hda.not_ge⟩

/-- There is no greatest rational point of `(0, 1)`. -/
instance : NoTopOrder ratIoo where
  exists_not_le a :=
    let ⟨d, hd, had, _⟩ := exists_mem_ratIoo a.property.1.2
    ⟨⟨d, hd⟩, had.not_ge⟩

/-- The unit interval is the Dedekind completion of the rational points of `(0, 1)`. -/
theorem surjective_factorEmbedding_ratIoo :
    Surjective (factorEmbedding (OrderEmbedding.subtype (· ∈ ratIoo))) :=
  surjective_factorEmbedding_of_forall_lt _ fun _ _ hab ↦
    let ⟨d, hd, had⟩ := exists_mem_ratIoo hab
    ⟨⟨d, hd⟩, had⟩

/-- The cut of the rational points of `(0, 1)` with empty left side corresponds to `0`. -/
theorem left_eq_empty_iff_factorEmbedding_eq_zero {A : DedekindCut ratIoo} :
    A.left = ∅ ↔ factorEmbedding (OrderEmbedding.subtype (· ∈ ratIoo)) A = 0 := by
  let e := RelIso.ofSurjective _ surjective_factorEmbedding_ratIoo
  have h : NoBotOrder ratIoo := inferInstance
  exact left_eq_empty_iff.trans <| (and_iff_left h).trans (map_eq_bot_iff e).symm

/-- The cut of the rational points of `(0, 1)` with empty right side corresponds to `1`. -/
theorem right_eq_empty_iff_factorEmbedding_eq_one {A : DedekindCut ratIoo} :
    A.right = ∅ ↔ factorEmbedding (OrderEmbedding.subtype (· ∈ ratIoo)) A = 1 := by
  let e := RelIso.ofSurjective _ surjective_factorEmbedding_ratIoo
  have h : NoTopOrder ratIoo := inferInstance
  exact right_eq_empty_iff.trans <| (and_iff_left h).trans (map_eq_top_iff e).symm

/-! ### Subsets that contain the least element -/

section Bot

variable {α β : Type*} [CompleteLinearOrder α] [CompleteLinearOrder β] {D : Set α} {E : Set β}

/-- If a subset contains the least element, no cut of it has an empty left side. -/
theorem left_nonempty_of_bot_mem (h : ⊥ ∈ D) (A : DedekindCut D) : A.left.Nonempty := by
  rw [← ne_empty_iff_nonempty, Ne, left_eq_empty_iff, noBotOrder_iff]
  exact fun hA ↦ hA.2 ⟨⊥, h⟩ fun _ ↦ bot_le (α := α)

/-- If a subset contains the least element, the cut whose left side consists of the least element
only corresponds to the least element. -/
theorem factorEmbedding_eq_bot_of_left_eq (h : ⊥ ∈ D) {A : DedekindCut D}
    (hA : A.left = {⟨⊥, h⟩}) : factorEmbedding (OrderEmbedding.subtype (· ∈ D)) A = ⊥ := by
  simp [factorEmbedding_apply, hA]

/-- An order isomorphism between subsets of two complete linear orders, the second of them
order-dense, carries the least element of the first order, if it belongs to the subset, to the
least element of the second. -/
theorem coe_orderIso_bot (hE : ∀ a b, a < b → ∃ e ∈ E, a < e ∧ e < b) (ι : D ≃o E)
    (h : ⊥ ∈ D) : (ι ⟨⊥, h⟩ : β) = ⊥ := by
  have hι : IsBot (ι ⟨⊥, h⟩) := fun e ↦ ι.le_symm_apply.1 (bot_le (α := α))
  have hE' : ∀ a b, a < b → ∃ e, a < OrderEmbedding.subtype (· ∈ E) e ∧
      OrderEmbedding.subtype (· ∈ E) e < b := fun a b hab ↦
    let ⟨e, he, hae⟩ := hE a b hab; ⟨⟨e, he⟩, hae⟩
  exact isBot_iff_eq_bot.1 ((OrderEmbedding.isBot_apply_iff_of_forall_lt _ hE').2 hι)

end Bot

/-! ### The two ends of the unit interval -/

/-- The set `{0, 1}` has exactly two Dedekind cuts. -/
theorem natCard_dedekindCut_pair : Nat.card (DedekindCut ({0, 1} : Set I)) = 2 := by
  let := Fintype.toCompleteLinearOrderOfNonempty ({0, 1} : Set I)
  rw [← Nat.card_congr (principalIso (α := ({0, 1} : Set I))).toEquiv, Nat.card_coe_set_eq,
    ncard_pair zero_ne_one]

/-- The unit interval is not the Dedekind completion of `{0, 1}`. -/
theorem not_surjective_factorEmbedding_pair :
    ¬ Surjective (factorEmbedding (OrderEmbedding.subtype (· ∈ ({0, 1} : Set I)))) := by
  rw [surjective_factorEmbedding_iff_forall_lt]
  intro h
  obtain ⟨⟨d, rfl | rfl⟩, h0, h1⟩ := h 0 1 zero_lt_one
  · exact lt_irrefl _ h0
  · exact lt_irrefl _ h1

/-- The identity map of `{0, 1}` extends to more than one order isomorphism of the unit interval:
in `TauCeti.existsUnique_orderIso_extending` the subsets have to be order-dense. -/
theorem not_existsUnique_orderIso_extending_pair :
    ¬ ∃! F : I ≃o I, ∀ d : ({0, 1} : Set I), F d = OrderIso.refl ({0, 1} : Set I) d := by
  intro h
  obtain ⟨u, hu0, hu1⟩ := exists_between (zero_lt_one (α := I))
  obtain ⟨v, huv, hv1⟩ := exists_between hu1
  obtain ⟨r, hr, hfix⟩ := unitInterval.exists_orderIso_apply_eq_of_lt hu0 (hu0.trans huv) hu1 hv1
  have hr' : r = OrderIso.refl I := by
    refine h.unique ?_ fun _ ↦ rfl
    rintro ⟨d, rfl | rfl⟩
    exacts [hfix 0 (.inl le_rfl), hfix 1 (.inr le_rfl)]
  exact huv.ne (by simpa [hr'] using hr)

end TauCeti.Examples.Completion
