/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.HereditarilyLT
public import TauCeti.ModelTheory.SetTheory.VonNeumann

/-!
# Examples: natural models `V_ λ` and `H_ κ`

Witnesses and boundary checks for the axiom characterizations in `V_ λ` and `H_ κ`:

* Closure of `V_ α` under ranges of arbitrary functions from members of `V_ α` holds at `V_ ω` and
  at `V_ 1`, and fails at `V_ 2` (so `ω < α` is needed to characterize inaccessible cardinals).
* `H_ ℵ₁` fails Power Set, while every member of `H_ ℵ₁` is in bijection inside `H_ ℵ₁` with a
  countable ordinal.
* `H_ (ℵ_ ω)` fails Collection for `u = ω` and `R n y ↔ y = (ℵ_ n).ord`, since `ℵ_ ω` is singular.
-/

public section

universe u

open FirstOrder Language Cardinal Ordinal ZFSet

namespace TauCeti.Examples.NaturalModels

/-- `V_ ω` is closed under ranges of arbitrary functions from its members into itself. -/
theorem range_mem_vonNeumann_omega0 :
    ∀ x ∈ V_ ω, ∀ f : x → ZFSet.{u}, (∀ a, f a ∈ V_ ω) → range f ∈ V_ ω :=
  (range_mem_vonNeumann_iff_of_omega0_le le_rfl).2
    ⟨ℵ₀, isRegular_aleph0, isStrongLimit_aleph0, ord_aleph0.symm⟩

/-- `V_ 1` is closed under ranges of arbitrary functions from its members into itself: its only
member is `∅`. -/
theorem range_mem_vonNeumann_one :
    ∀ x ∈ V_ (1 : Ordinal.{u}), ∀ f : x → ZFSet.{u},
      (∀ a, f a ∈ V_ (1 : Ordinal.{u})) → range f ∈ V_ (1 : Ordinal.{u}) := by
  intro x hx f _
  have hx0 : x = ∅ := by
    rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, vonNeumann_add_one,
      vonNeumann_zero, mem_powerset] at hx
    exact (eq_empty x).2 fun y hy ↦ notMem_empty y (hx hy)
  have hrange : range f = ∅ := (eq_empty _).2 fun z hz ↦ by
    obtain ⟨a, -⟩ := mem_range.1 hz
    exact notMem_empty a.val (hx0 ▸ a.property)
  rw [hrange, mem_vonNeumann, rank_empty]
  exact zero_lt_one

/-- `V_ 2` is not closed under ranges of arbitrary functions from its members into itself: for
`x = {∅} ∈ V_ 2` and the constant function `f _ = {∅}`, `range f = {{∅}} ∉ V_ 2`. -/
theorem not_forall_range_mem_vonNeumann_two :
    ¬∀ x ∈ V_ (2 : Ordinal.{u}), ∀ f : x → ZFSet.{u},
      (∀ a, f a ∈ V_ (2 : Ordinal.{u})) → range f ∈ V_ (2 : Ordinal.{u}) := by
  intro h
  have hs : ({∅} : ZFSet.{u}) ∈ V_ (2 : Ordinal.{u}) := by
    rw [mem_vonNeumann, rank_singleton, rank_empty, Order.succ_eq_add_one, zero_add]
    exact one_lt_two
  have hrange : range (fun _ : ({∅} : ZFSet.{u}) ↦ ({∅} : ZFSet.{u})) = {{∅}} := by
    ext z
    simp only [mem_range, mem_singleton, Subtype.exists, exists_prop, exists_eq_left, eq_comm]
  have hmem := mem_vonNeumann.1 (hrange ▸ h {∅} hs (fun _ ↦ {∅}) (fun _ ↦ hs))
  rw [rank_singleton, rank_singleton, rank_empty] at hmem
  exact lt_irrefl (2 : Ordinal.{u}) (by
    have h2 : Order.succ (Order.succ (0 : Ordinal.{u})) = 2 := by
      rw [Order.succ_eq_add_one, Order.succ_eq_add_one, zero_add, one_add_one_eq_two]
    exact h2 ▸ hmem)

/-- `H_ ℵ₁` fails the Power Set Axiom, because `2 ^ ℵ₀ ≥ ℵ₁`. -/
theorem not_hereditarilyLT_aleph_one_realize_powerSet :
    ¬(H_ (ℵ₁ : Cardinal.{u}) ⊨ set.powerSet) := by
  rw [hereditarilyLT_realize_powerSet_iff]
  intro h
  have hlt := h aleph0_lt_aleph_one
  have hge : ℵ₁ ≤ 2 ^ (ℵ₀ : Cardinal.{u}) := by
    rw [← succ_aleph0]
    exact Order.succ_le_of_lt (cantor ℵ₀)
  exact hlt.not_ge hge

/-- Every member of `H_ ℵ₁` is in bijection inside `H_ ℵ₁` with a countable ordinal. -/
theorem exists_countable_bijection_of_mem_hereditarilyLT_aleph_one {x : ZFSet.{u}}
    (hx : x ∈ H_ (ℵ₁ : Cardinal.{u})) :
    ∃ α < (ℵ₁ : Cardinal.{u}).ord, ∃ f ∈ H_ (ℵ₁ : Cardinal.{u}),
      IsInjFunc α.toZFSet x f ∧ IsSurjFunc α.toZFSet x f :=
  exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc aleph0_lt_aleph_one.le hx

/-- At the singular cardinal `ℵ_ ω`, every member of `ω` is related to a member of `H_ (ℵ_ ω)` by
`R x y ↔ ∃ n : ℕ, x = n ∧ y = (ℵ_ n).ord`, yet no single member of `H_ (ℵ_ ω)` contains a witness
for every `x ∈ ω`. Thus Collection fails in `H_ (ℵ_ ω)`. -/
theorem exists_mem_hereditarilyLT_aleph_omega0_rel :
    ∀ x ∈ ZFSet.omega.{u}, ∃ y ∈ H_ (ℵ_ ω : Cardinal.{u}),
      ∃ n : ℕ, x = (n : Ordinal.{u}).toZFSet ∧ y = (ℵ_ (n : Ordinal.{u})).ord.toZFSet := by
  intro x hx
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hx
  refine ⟨(ℵ_ (n : Ordinal.{u})).ord.toZFSet, ?_, n, rfl, rfl⟩
  rw [toZFSet_mem_hereditarilyLT_iff]
  exact ord_lt_ord.2 (aleph_lt_aleph.2 (natCast_lt_omega0 n))

/-- No member `v` of `H_ (ℵ_ ω)` contains `(ℵ_ n).ord` for every natural number `n`, so Collection
fails in `H_ (ℵ_ ω)`. -/
theorem not_exists_mem_hereditarilyLT_aleph_omega0_forall_mem :
    ¬∃ v ∈ H_ (ℵ_ ω : Cardinal.{u}), ∀ x ∈ ZFSet.omega.{u},
      ∃ y ∈ v, ∃ n : ℕ, x = (n : Ordinal.{u}).toZFSet ∧ y = (ℵ_ (n : Ordinal.{u})).ord.toZFSet := by
  rintro ⟨v, hv, h⟩
  have hle (n : ℕ) : ℵ_ (n : Ordinal.{u}) ≤ (rank v).card := by
    obtain ⟨y, hyv, k, hk, hy⟩ := h (n : Ordinal.{u}).toZFSet (mem_omega_iff.2 ⟨n, rfl⟩)
    have hnk : n = k := Nat.cast_injective (Ordinal.toZFSet_injective hk)
    have hlt : (ℵ_ (n : Ordinal.{u})).ord < rank v := by
      simpa only [hy, hnk, rank_toZFSet] using rank_lt_of_mem hyv
    simpa [card_ord] using Ordinal.card_le_card hlt.le
  have hsup : ℵ_ ω ≤ (rank v).card := by
    have : ℵ_ ω = ⨆ n : ℕ, ℵ_ (n : Ordinal.{u}) := by
      rw [← Ordinal.iSup_natCast,
        Cardinal.isNormal_aleph.leftOrdContinuous.map_ciSup bddAbove_of_small]
    rw [this]
    exact ciSup_le hle
  have hrv : rank v < (ℵ_ ω : Cardinal.{u}).ord :=
    mem_vonNeumann.1 (hereditarilyLT_subset_vonNeumann _ hv)
  exact (lt_ord.1 hrv).not_ge hsup

end TauCeti.Examples.NaturalModels
