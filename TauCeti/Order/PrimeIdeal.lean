/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PrimeIdeal

/-!
# Prime filters

Mathlib's `Order.PFilter.IsPrime` says that the complement of a filter is an ideal. This file
records its elementary consequences: a prime filter is proper, it contains a binary join exactly
when it contains one of the two elements, and in a Boolean algebra it contains exactly one of an
element and its complement, so that it is an ultrafilter. In a Boolean algebra it therefore
interprets the Boolean connectives classically: it contains the Heyting implication `x ⇨ y`
exactly when membership of `x` implies membership of `y`.

## Main results

* `Order.PFilter.IsPrime.bot_notMem`: a prime filter does not contain `⊥`.
* `Order.PFilter.IsPrime.sup_mem_iff`: a prime filter contains `x ⊔ y` exactly when it contains
  `x` or `y`.
* `Order.PFilter.IsPrime.compl_mem_iff_notMem`: in a Boolean algebra, a prime filter contains
  `xᶜ` exactly when it does not contain `x`.
* `Order.PFilter.IsPrime.himp_mem_iff`: in a Boolean algebra, a prime filter contains `x ⇨ y`
  exactly when membership of `x` implies membership of `y`.
-/

public section

namespace Order

namespace PFilter

variable {P : Type*}

namespace IsPrime

/-- A prime filter is proper: it does not contain the bottom element. -/
theorem bot_notMem [Preorder P] [OrderBot P] {F : PFilter P} (hF : F.IsPrime) : ⊥ ∉ F := by
  intro h
  obtain ⟨x, hx⟩ := hF.compl_ideal.Nonempty
  exact hx (F.mem_of_le bot_le h)

/-- A prime filter contains a binary join exactly when it contains one of the two elements. -/
theorem sup_mem_iff [SemilatticeSup P] {F : PFilter P} (hF : F.IsPrime) {x y : P} :
    x ⊔ y ∈ F ↔ x ∈ F ∨ y ∈ F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (F.mem_of_le le_sup_left) (F.mem_of_le le_sup_right)⟩
  by_contra! hxy
  obtain ⟨z, hz, hxz, hyz⟩ := hF.compl_ideal.Directed x hxy.1 y hxy.2
  exact hz (F.mem_of_le (sup_le hxz hyz) h)

variable [BooleanAlgebra P] {F : PFilter P}

/-- In a Boolean algebra, a prime filter contains the complement of an element exactly when it
does not contain the element: it is an ultrafilter. -/
theorem compl_mem_iff_notMem (hF : F.IsPrime) {x : P} : xᶜ ∈ F ↔ x ∉ F := by
  refine ⟨fun hc hx ↦ hF.bot_notMem ?_, fun hx ↦ ?_⟩
  · simpa using F.inf_mem hx hc
  · have h : x ⊔ xᶜ ∈ F := by simp
    exact (hF.sup_mem_iff.1 h).resolve_left hx

/-- In a Boolean algebra, a prime filter contains `x ⇨ y` exactly when membership of `x` implies
membership of `y`. -/
theorem himp_mem_iff (hF : F.IsPrime) {x y : P} : x ⇨ y ∈ F ↔ (x ∈ F → y ∈ F) := by
  rw [himp_eq, hF.sup_mem_iff, hF.compl_mem_iff_notMem, or_iff_not_imp_right, not_not]

end IsPrime

end PFilter

end Order
