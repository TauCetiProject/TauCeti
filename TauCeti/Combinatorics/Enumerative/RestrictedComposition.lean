/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Restricted composition counts

Using Mathlib’s `Composition`, `TauCeti.restrictedCompositionCount` counts the compositions
of an integer weight whose parts are strictly below a given bound.
Splitting off the first part gives the recurrence
`TauCeti.restrictedCompositionCount_eq_sum_of_ne_zero`.

## References

* T. Ngo Dac, *On Zagier-Hoffman’s conjectures in positive characteristic*, Ann. of Math.
  194 (2021), 361–392, HAL hal-03298790v1, Conjecture 1.5 and the remark after it, p. 3.
-/

public section

namespace TauCeti

/-- The number of compositions of `w` with every part less than `q`, extended by zero to
negative weights. This is the sequence `c(w)` from the cited remark after Conjecture 1.5. -/
noncomputable def restrictedCompositionCount (q : ℕ) (w : ℤ) : ℕ :=
  Nat.card {c : Composition w.toNat // 0 ≤ w ∧ ∀ i ∈ c.blocks, i < q}

/-- At a natural weight `n`, the count is the cardinality of the compositions of `n`
whose parts are strictly below `q`. -/
@[simp] theorem restrictedCompositionCount_natCast (q n : ℕ) :
    restrictedCompositionCount q (n : ℤ) =
      Nat.card {c : Composition n // ∀ i ∈ c.blocks, i < q} := by
  rw [restrictedCompositionCount]
  simp only [Int.toNat_natCast, Int.natCast_nonneg, true_and]

/-- At a natural weight `n`, the count is the size of the finite enumeration filtered
to compositions whose parts are strictly below `q`. -/
theorem restrictedCompositionCount_natCast_eq_card_filter (q n : ℕ) :
    restrictedCompositionCount q (n : ℤ) =
      (Finset.univ.filter fun c : Composition n => ∀ i ∈ c.blocks, i < q).card := by
  rw [restrictedCompositionCount_natCast, Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ (fun c => by simp)

/-- The empty composition is the unique composition of weight zero for every bound `q`. -/
@[simp] theorem restrictedCompositionCount_zero (q : ℕ) : restrictedCompositionCount q 0 = 1 := by
  rw [restrictedCompositionCount, Nat.card_eq_one_iff_exists]
  refine ⟨⟨Composition.ones 0, le_rfl, ?_⟩, ?_⟩
  · simp
  · intro c
    apply Subtype.ext
    apply Composition.ext
    exact (c.val.blocks_eq_nil.mpr rfl).trans
      ((Composition.ones 0).blocks_eq_nil.mpr rfl).symm

/-- There are no compositions of a negative weight `w`. -/
@[simp] theorem restrictedCompositionCount_of_neg (q : ℕ) {w : ℤ} (hw : w < 0) :
    restrictedCompositionCount q w = 0 := by
  rw [restrictedCompositionCount]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun c => (not_le_of_gt hw) c.property.1⟩)

/-- For `w ≠ 0`, prepend a part `i` with `0 < i < q` to an allowed tail of weight `w - i`
to obtain a restricted composition of weight `w`. -/
private noncomputable def restrictedCompositionSigmaEquiv (q : ℕ) {w : ℤ} (hw : w ≠ 0) :
    (Σ i : ↥(Finset.Ioo 0 q),
      {c : Composition (w - (i : ℤ)).toNat // 0 ≤ w - (i : ℤ) ∧ ∀ j ∈ c.blocks, j < q}) ≃
      {c : Composition w.toNat // 0 ≤ w ∧ ∀ j ∈ c.blocks, j < q} :=
  Equiv.ofBijective
    (fun x =>
      have hi : 0 < x.1.val ∧ x.1.val < q := Finset.mem_Ioo.mp x.1.property
      have htail : 0 ≤ w - (x.1 : ℤ) := x.2.property.1
      have hw₀ : 0 ≤ w := by omega
      ⟨⟨x.1.val :: x.2.val.blocks,
        List.forall_mem_cons.mpr ⟨hi.1, fun _ => x.2.val.blocks_pos⟩ _,
        by
          rw [List.sum_cons, x.2.val.blocks_sum]
          omega⟩,
        hw₀, List.forall_mem_cons.mpr ⟨hi.2, x.2.property.2⟩⟩)
    ⟨by
      rintro ⟨⟨i, hi⟩, c⟩ ⟨⟨j, hj⟩, d⟩ h
      have hblocks : i :: c.val.blocks = j :: d.val.blocks := congrArg (fun x => x.val.blocks) h
      obtain ⟨rfl, htail⟩ := List.cons.inj hblocks
      have hcd : c = d := Subtype.ext (Composition.ext htail)
      subst d
      rfl,
    by
      intro c
      have : 0 ≤ w := c.property.1
      cases hblocks : c.val.blocks with
      | nil =>
        have hz : w.toNat = 0 := c.val.blocks_eq_nil.mp hblocks
        exact (hw (by omega)).elim
      | cons i bs =>
        have hsum : i + bs.sum = w.toNat := by
          simpa only [hblocks, List.sum_cons] using c.val.blocks_sum
        have hpos : ∀ j ∈ i :: bs, 0 < j := hblocks ▸ (fun _ => c.val.blocks_pos)
        have hlt : ∀ j ∈ i :: bs, j < q := hblocks ▸ c.property.2
        obtain ⟨hi, hbs⟩ := List.forall_mem_cons.mp hpos
        obtain ⟨hiq, hbsq⟩ := List.forall_mem_cons.mp hlt
        have htail : 0 ≤ w - (i : ℤ) := by omega
        have hsumTail : bs.sum = (w - (i : ℤ)).toNat := by omega
        refine ⟨⟨⟨i, Finset.mem_Ioo.mpr ⟨hi, hiq⟩⟩, ⟨⟨bs, hbs _, hsumTail⟩, htail, hbsq⟩⟩, ?_⟩
        exact Subtype.ext (Composition.ext hblocks.symm)⟩

/-- For a nonzero weight `w`, sum the counts of tails over all first parts `i` with `0 < i < q`.
First parts larger than `w` contribute zero. -/
theorem restrictedCompositionCount_eq_sum_of_ne_zero (q : ℕ) {w : ℤ} (hw : w ≠ 0) :
    restrictedCompositionCount q w =
      ∑ i ∈ Finset.Ioo 0 q, restrictedCompositionCount q (w - (i : ℤ)) := by
  calc
    restrictedCompositionCount q w = _ :=
      (Nat.card_congr (restrictedCompositionSigmaEquiv q hw)).symm
    _ = ∑ i : ↥(Finset.Ioo 0 q), restrictedCompositionCount q (w - (i : ℤ)) :=
      Nat.card_sigma
    _ = _ := Finset.sum_coe_sort (Finset.Ioo 0 q) fun i =>
      restrictedCompositionCount q (w - (i : ℤ))

end TauCeti
