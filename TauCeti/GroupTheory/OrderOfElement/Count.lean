/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic

/-!
# Counting elements of a given order

For a left cancellative monoid, the number of elements of order `n` is divisible by `n.totient`.
The finite-order elements are units, and their fibres under taking the generated cyclic subgroup
are counted by the generators of that subgroup. An order-zero fibre is empty or infinite, so
its natural cardinality is zero.
-/

public section

namespace Nat

/-- In a left cancellative monoid the order-zero fibre has natural cardinality zero. -/
theorem card_setOf_orderOf_eq_zero (G : Type*) [LeftCancelMonoid G] :
    Nat.card {g : G // orderOf g = 0} = 0 := by
  classical
  by_cases h : Nonempty {g : G // orderOf g = 0}
  · obtain ⟨⟨g, hg⟩⟩ := h
    have hnot : ¬IsOfFinOrder g := orderOf_eq_zero_iff.mp hg
    let f : ℕ → {g : G // orderOf g = 0} := fun k =>
      ⟨g ^ (k + 1), orderOf_eq_zero_iff.mpr
        (fun hk => hnot (hk.of_pow (Nat.succ_ne_zero k)))⟩
    have hinj : Function.Injective (fun k : ℕ => g ^ k) :=
      injective_pow_iff_not_isOfFinOrder.mpr hnot
    have : Infinite {g : G // orderOf g = 0} := Infinite.of_injective f (by
      intro i j hij
      exact Nat.succ_injective (hinj (congrArg Subtype.val hij)))
    exact Nat.card_eq_zero_of_infinite
  · have : IsEmpty {g : G // orderOf g = 0} := not_nonempty_iff.mp h
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Elements of positive finite order are counted equally in a monoid and its group of units. -/
theorem card_setOf_orderOf_eq_units (G : Type*) [Monoid G] {n : ℕ} (hn : 0 < n) :
    Nat.card {g : G // orderOf g = n} = Nat.card {u : Gˣ // orderOf u = n} := by
  classical
  let e : {g : G // orderOf g = n} ≃ {u : Gˣ // orderOf u = n} :=
    { toFun := fun g =>
        let h : IsOfFinOrder g.val := orderOf_pos_iff.mp (by simpa only [g.property] using hn)
        ⟨h.unit, by rw [← orderOf_units]; exact g.property⟩
      invFun := fun u => ⟨u.val.val, by rw [orderOf_units]; exact u.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  exact Nat.card_congr e

end Nat

/-- In a finite cyclic subgroup, the fibre of the generated-subgroup map has totient cardinality. -/
theorem Subgroup.card_orderOf_zpowers_fiber {G : Type*} [Group G] (H : Subgroup G)
    [Finite H] [IsCyclic H] {n : ℕ} (hcard : Nat.card H = n) :
    Nat.card {g : {g : G // orderOf g = n} // Subgroup.zpowers g.val = H} = Nat.totient n := by
  classical
  let e : {g : {g : G // orderOf g = n} // Subgroup.zpowers g.val = H} ≃
      {h : H // orderOf h = n} :=
    { toFun := fun g =>
        ⟨⟨g.val.val, by simpa only [g.property] using Subgroup.mem_zpowers g.val.val⟩,
          by rw [← Subgroup.orderOf_coe]; exact g.val.property⟩
      invFun := fun h =>
        ⟨⟨h.val.val, by simpa only [Subgroup.orderOf_coe] using h.property⟩,
          Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h.val.property)
            (by simpa only [Nat.card_zpowers, Subgroup.orderOf_coe, h.property, hcard] using
              (le_rfl : n ≤ n))⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  let : Fintype H := Fintype.ofFinite H
  calc
    _ = Nat.card {h : H // orderOf h = n} := Nat.card_congr e
    _ = Nat.totient n := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
        (IsCyclic.card_orderOf_eq_totient (α := H) (d := n)
          (by simpa only [← hcard, Nat.card_eq_fintype_card] using
            (dvd_rfl : Fintype.card H ∣ Fintype.card H)))

namespace Nat

/-- The number of elements of each order in a left cancellative monoid is a multiple of its
totient. For infinite fibres, the natural cardinality is zero. -/
theorem totient_dvd_card_setOf_orderOf_eq (G : Type*) [LeftCancelMonoid G] (n : ℕ) :
    Nat.totient n ∣ Nat.card {g : G // orderOf g = n} := by
  classical
  by_cases hn : n = 0
  · subst n
    rw [card_setOf_orderOf_eq_zero G]
    exact dvd_zero _
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  rw [card_setOf_orderOf_eq_units G hn']
  let A := {g : Gˣ // orderOf g = n}
  change Nat.totient n ∣ Nat.card A
  by_cases hA : Finite A
  · let : Finite A := hA
    let : Fintype A := Fintype.ofFinite A
    let f : A → Subgroup Gˣ := fun g => Subgroup.zpowers g.val
    let B := Set.range f
    let : Fintype B := (Set.finite_range f).fintype
    let f' : A → B := fun g => ⟨f g, ⟨g, rfl⟩⟩
    have hcard (H : B) : Fintype.card {g : A // f' g = H} = Nat.totient n := by
      obtain ⟨g, hg⟩ := H.property
      change Subgroup.zpowers g.val = H.val at hg
      have hHN : Nat.card H.val = n := by rw [← hg, Nat.card_zpowers, g.property]
      have : Finite H.val := Nat.finite_of_card_ne_zero (by rw [hHN]; exact hn'.ne')
      have : IsCyclic H.val := by rw [← hg]; infer_instance
      let e : {g : A // f' g = H} ≃ {g : A // Subgroup.zpowers g.val = H.val} :=
        Equiv.subtypeEquivRight fun _ => Subtype.ext_iff
      rw [Fintype.card_congr e]
      simpa only [Nat.card_eq_fintype_card] using H.val.card_orderOf_zpowers_fiber hHN
    have hsum : Fintype.card A = Fintype.card B * Nat.totient n := by
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f'), Fintype.card_sigma]
      simp only [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Nat.card_eq_fintype_card, hsum]
    exact dvd_mul_left _ _
  · have : Infinite A := not_finite_iff_infinite.mp hA
    rw [Nat.card_eq_zero_of_infinite]
    exact dvd_zero _

end Nat
