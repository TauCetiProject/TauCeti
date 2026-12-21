/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Powerset

/-!
# Order bounds for multiset sums and products

For a multiset in a lattice-ordered additive commutative group, bounding each element in absolute
value by `B` bounds the absolute value of the sum by `s.card • B`. These are the `Multiset`
counterparts of `Finset.abs_sum_le_card_nsmul`
(`TauCeti/Algebra/Order/BigOperators/Group/Finset.lean`).

For a multiset `D` of elements at most `n` (with `1 ≤ n`) in a linearly ordered commutative monoid
whose product exceeds `n`, maximizing cardinality among submultisets with product at most `n`
yields a nonempty submultiset `S` and an element `q` with `q ::ₘ S ≤ D`, `S.prod ≤ n`, and
`n < q * S.prod` (`Multiset.exists_cons_le_prod_le_and_lt_mul_prod`, and its additive counterpart
`Multiset.exists_cons_le_sum_le_and_lt_add_sum`).

## Main results

* `Multiset.abs_sum_le_card_nsmul`: `|s.sum| ≤ s.card • B` when `∀ x ∈ s, |x| ≤ B`.
* `Multiset.abs_sum_map_le_card_nsmul`: mapped variant `|(s.map f).sum| ≤ s.card • B`.
* `Multiset.exists_cons_le_prod_le_and_lt_mul_prod`,
  `Multiset.exists_cons_le_sum_le_and_lt_add_sum`: maximal submultiset product/sum below a
  threshold `n`.
* `Multiset.prod_map_eq_iff_of_le`, `Multiset.sum_map_eq_iff_of_le`: if `f ≤ g` pointwise on `s`,
  then `(s.map f).prod = (s.map g).prod` (resp. `(s.map f).sum = (s.map g).sum`) if and only if
  `f = g` on `s`.
* `Multiset.prod_map_eq_one_iff_of_nonneg_of_le_one`: if `0 ≤ f x ≤ 1` for all `x ∈ s`, then
  `(s.map f).prod = 1` if and only if `f x = 1` for all `x ∈ s`.
-/

public section

namespace Multiset

variable {ι R : Type*} [AddCommGroup R] [Lattice R] [IsOrderedAddMonoid R]

/-- If every element of `s` has absolute value at most `B`, then `|s.sum| ≤ s.card • B`. -/
theorem abs_sum_le_card_nsmul (s : Multiset R) {B : R} (h : ∀ x ∈ s, |x| ≤ B) :
    |s.sum| ≤ s.card • B :=
  -- the triangle inequality `|s.sum| ≤ (s.map abs).sum`, valid in any lattice-ordered group
  (le_sum_of_subadditive abs abs_zero.le abs_add_le s).trans <| by
    simpa using sum_le_card_nsmul (s.map abs) B (by simpa using h)

/-- Mapped form of `Multiset.abs_sum_le_card_nsmul`: if `|f x| ≤ B` for every `x ∈ s`, then
`|(s.map f).sum| ≤ s.card • B`. -/
theorem abs_sum_map_le_card_nsmul (s : Multiset ι) (f : ι → R) {B : R}
    (h : ∀ x ∈ s, |f x| ≤ B) : |(s.map f).sum| ≤ s.card • B := by
  simpa using abs_sum_le_card_nsmul (s.map f) (by simpa using h)

/-- If a multiset `D` of elements at most `n` (with `1 ≤ n`) in a linearly ordered commutative
monoid has product exceeding `n`, then `D` has a nonempty submultiset `S` with `S.prod ≤ n` and an
element `q` with `q ::ₘ S ≤ D` and `n < q * S.prod`. -/
@[to_additive
/-- If a multiset `D` of elements at most `n` (with `0 ≤ n`) in a linearly ordered additive
commutative monoid has sum exceeding `n`, then `D` has a nonempty submultiset `S` with `S.sum ≤ n`
and an element `q` with `q ::ₘ S ≤ D` and `n < q + S.sum`. -/]
theorem exists_cons_le_prod_le_and_lt_mul_prod {M : Type*} [CommMonoid M] [LinearOrder M]
    {D : Multiset M} {n : M} (hn : 1 ≤ n) (hD : n < D.prod) (hD_le : ∀ q ∈ D, q ≤ n) :
    ∃ S : Multiset M, ∃ q : M, q ::ₘ S ≤ D ∧ S ≠ 0 ∧ S.prod ≤ n ∧ n < q * S.prod := by
  classical
  let C : Finset (Multiset M) := D.powerset.toFinset.filter fun S ↦ S.prod ≤ n
  have hC0 : (0 : Multiset M) ∈ C := by simp [C, Multiset.mem_powerset, Multiset.zero_le, hn]
  obtain ⟨S, hSC, hSmax⟩ := Finset.exists_max_image C Multiset.card ⟨0, hC0⟩
  have hS_le : S ≤ D :=
    Multiset.mem_powerset.1 (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hSC).1)
  have hS_prod : S.prod ≤ n := (Finset.mem_filter.1 hSC).2
  have hS_ne_D : S ≠ D := by rintro rfl; exact hD.not_ge hS_prod
  obtain ⟨T, hT⟩ := Multiset.le_iff_exists_add.1 hS_le
  have hT_ne : T ≠ 0 := by rintro rfl; exact hS_ne_D (by simpa using hT.symm)
  obtain ⟨q, hqT⟩ := Multiset.exists_mem_of_ne_zero hT_ne
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hqT
  have hqS_le : q ::ₘ S ≤ D :=
    Multiset.le_iff_exists_add.2 ⟨T', by rw [hT, Multiset.cons_add, Multiset.add_cons]⟩
  have hqD : q ∈ D := Multiset.mem_of_le hqS_le (Multiset.mem_cons_self q S)
  have hqS_prod : n < (q ::ₘ S).prod := by
    by_contra! hle'
    have := hSmax (q ::ₘ S) (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
      (Multiset.mem_powerset.2 hqS_le), hle'⟩)
    exact Nat.not_succ_le_self S.card (by simpa using this)
  have hS_ne : S ≠ 0 := by
    rintro rfl
    rw [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hqS_prod
    exact absurd hqS_prod (hD_le q hqD).not_gt
  exact ⟨S, q, hqS_le, hS_ne, hS_prod, by simpa [Multiset.prod_cons] using hqS_prod⟩

/-- If `f ≤ g` pointwise on a multiset `s`, then `(s.map f).prod = (s.map g).prod` if and only if
`f x = g x` for every `x ∈ s`. -/
@[to_additive /-- If `f ≤ g` pointwise on a multiset `s`, then `(s.map f).sum = (s.map g).sum`
if and only if `f x = g x` for every `x ∈ s`. -/]
theorem prod_map_eq_iff_of_le {α M : Type*} [CommMonoid M] [PartialOrder M]
    [IsOrderedCancelMonoid M] {s : Multiset α} {f g : α → M} (hle : ∀ x ∈ s, f x ≤ g x) :
    (s.map f).prod = (s.map g).prod ↔ ∀ x ∈ s, f x = g x := by
  refine ⟨fun heq x hx ↦ ?_, fun h ↦ congrArg Multiset.prod (Multiset.map_congr rfl h)⟩
  by_contra hne
  exact (Multiset.prod_lt_prod hle ⟨x, hx, lt_of_le_of_ne (hle x hx) hne⟩).ne heq

/-- If every value `f x` on a multiset `s` satisfies `0 ≤ f x ≤ 1`, then `(s.map f).prod = 1` if
and only if `f x = 1` for every `x ∈ s`. -/
theorem prod_map_eq_one_iff_of_nonneg_of_le_one {α M : Type*} [CommMonoidWithZero M]
    [PartialOrder M] [PosMulMono M] [ZeroLEOneClass M] {s : Multiset α} {f : α → M}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) :
    (s.map f).prod = 1 ↔ ∀ x ∈ s, f x = 1 := by
  classical
  refine ⟨fun hprod x hx ↦ ?_, fun hall ↦ Multiset.prod_eq_one fun r hr ↦ ?_⟩
  · have hpm := congrArg (fun t : Multiset α ↦ (t.map f).prod) (Multiset.cons_erase hx)
    rw [hprod, Multiset.map_cons, Multiset.prod_cons] at hpm
    have hrest_le : ((s.erase x).map f).prod ≤ 1 := by
      simpa using Multiset.prod_map_le_prod_map₀ (s := s.erase x) (f := f) (g := fun _ ↦ (1 : M))
        (fun w hw ↦ h0 w (Multiset.mem_of_mem_erase hw))
        (fun w hw ↦ h1 w (Multiset.mem_of_mem_erase hw))
    have hmul : f x * ((s.erase x).map f).prod ≤ f x * 1 :=
      mul_le_mul_of_nonneg_left hrest_le (h0 x hx)
    exact le_antisymm (h1 x hx) (by rw [← hpm]; simpa using hmul)
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hr
    exact hall x hx

end Multiset
