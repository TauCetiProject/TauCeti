/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PrimeIdeal
public import TauCeti.Order.PFilter

/-!
# Prime filters

Mathlib's `Order.PFilter.IsPrime` says that the complement of a filter is an ideal. This file
records its elementary consequences: a prime filter is proper, it contains a binary join exactly
when it contains one of the two elements, and in a Boolean algebra it contains exactly one of an
element and its complement, so that it is an ultrafilter. Conversely, a filter of a Boolean
algebra not containing `⊥` is prime as soon as it contains an element or its complement, for every
element. In a Boolean algebra a prime filter therefore interprets the Boolean connectives
classically: it contains the Heyting implication `x ⇨ y` exactly when membership of `x` implies
membership of `y`.
The basic example is the principal filter of `True` (the top element `⊤`) in `Prop`, which
consists of the true propositions.

## Main results

* `Order.PFilter.IsPrime.bot_notMem`: a prime filter does not contain `⊥`.
* `Order.PFilter.IsPrime.sup_mem_iff`: a prime filter contains `x ⊔ y` exactly when it contains
  `x` or `y`.
* `Order.PFilter.IsPrime.compl_mem_iff_notMem`: in a Boolean algebra, a prime filter contains
  `xᶜ` exactly when it does not contain `x`.
* `Order.PFilter.IsPrime.himp_mem_iff`: in a Boolean algebra, a prime filter contains `x ⇨ y`
  exactly when membership of `x` implies membership of `y`.
* `Order.PFilter.isPrime_iff_mem_or_compl_mem`: in a Boolean algebra, a filter not containing `⊥`
  is prime exactly when it contains each element or its complement.
* `Order.PFilter.isPrime_principal_true`: the principal filter of `True` in `Prop`, whose members
  are the true propositions (`Order.PFilter.mem_principal_true`), is prime.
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
  refine ⟨fun hc hx ↦ compl_notMem hF.bot_notMem hx hc, fun hx ↦ ?_⟩
  have h : x ⊔ xᶜ ∈ F := by simp
  exact (hF.sup_mem_iff.1 h).resolve_left hx

/-- In a Boolean algebra, a prime filter contains `x ⇨ y` exactly when membership of `x` implies
membership of `y`. -/
theorem himp_mem_iff (hF : F.IsPrime) {x y : P} : x ⇨ y ∈ F ↔ (x ∈ F → y ∈ F) := by
  rw [himp_eq, hF.sup_mem_iff, hF.compl_mem_iff_notMem, or_iff_not_imp_right, not_not]

end IsPrime

variable [BooleanAlgebra P] {F : PFilter P}

/-- In a Boolean algebra, a filter not containing `⊥` that contains each element or its
complement is prime. -/
theorem isPrime_of_mem_or_compl_mem (hF : ⊥ ∉ F) (h : ∀ x, x ∈ F ∨ xᶜ ∈ F) : F.IsPrime := by
  refine ⟨⟨fun x y hxy hy hx ↦ hy (F.mem_of_le hxy hx), ⟨⊥, hF⟩, fun x hx y hy ↦
    ⟨x ⊔ y, fun hxy ↦ hF ?_, le_sup_left, le_sup_right⟩⟩⟩
  have hc : (x ⊔ y)ᶜ ∈ F := by
    rw [compl_sup]
    exact F.inf_mem ((h x).resolve_left hx) ((h y).resolve_left hy)
  rw [← inf_compl_self (x ⊔ y)]
  exact F.inf_mem hxy hc

/-- In a Boolean algebra, a filter not containing `⊥` is prime exactly when it contains each
element or its complement. -/
theorem isPrime_iff_mem_or_compl_mem (hF : ⊥ ∉ F) : F.IsPrime ↔ ∀ x, x ∈ F ∨ xᶜ ∈ F :=
  ⟨fun hF' _ ↦ or_iff_not_imp_left.2 hF'.compl_mem_iff_notMem.2, isPrime_of_mem_or_compl_mem hF⟩

/-! ### The principal filter of `True` in `Prop`

The top element of `Prop` is `True`. The statements below are written with `True`, the simp
normal form of `(⊤ : Prop)`, so that they apply to filters written either way without unfolding.
-/

/-- A proposition lies in the principal filter of `True` exactly when it holds. -/
theorem mem_principal_true {p : Prop} : p ∈ principal True ↔ p := by
  simp [mem_principal]

/-- The principal filter of `True` in `Prop` is prime: a proposition or its negation holds. -/
theorem isPrime_principal_true : (principal True).IsPrime :=
  isPrime_of_mem_or_compl_mem (by simp) fun p ↦ by simpa using em p

end PFilter

end Order
