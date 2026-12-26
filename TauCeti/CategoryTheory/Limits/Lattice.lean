/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import TauCeti.Data.Finset.Image

/-!
# Finite products and wide pullbacks in a lattice

In a `SemilatticeInf` with `OrderTop`, Mathlib identifies the finite product of a family with the
infimum of its members (`CategoryTheory.Limits.CompleteLattice.finite_product_eq_finset_inf`),
provided the index type lies in the same universe as the lattice. This file gives the
universe-polymorphic form `finite_product_eq_finset_univ_inf`, where the finite index type `J` may
live in any universe (as for products indexed by `Fin (n + 1)` in Čech complexes).

As consequences:
* `finite_product_of_forall_finset_inf`: a property of the nonempty finite infima of a family `f`
  holds for the nonempty finite products of its members `f (a j)`.
* `ofDual_finite_product`: in `αᵒᵈ` for a `SemilatticeSup` with `OrderBot`, a finite product
  corresponds to `Finset.univ.sup`.
* `ofDual_finite_product_toDual_singleton` and `ofDual_finite_product_toDual_singleton_eq_univ_iff`:
  in `(Finset ι)ᵒᵈ` (ordered by reverse inclusion), the finite product of singletons
  `OrderDual.toDual {a j}` corresponds to `Finset.univ.image a`, which equals `Finset.univ` if and
  only if `a` is surjective.

In a complete lattice, `widePullback_eq_iInf` identifies the wide pullback of a nonempty family with
the infimum of its members.
-/

public section

universe u v w

namespace CategoryTheory.Limits.CompleteLattice

section SemilatticeInf

variable {α : Type u} [SemilatticeInf α] [OrderTop α]

/-- The finite product of a family `f : J → α` in a `SemilatticeInf` with `OrderTop` is the infimum
of its values. Unlike `finite_product_eq_finset_inf`, the index type `J` may live in any universe,
as for the products `U (a 0) × ⋯ × U (a n)` indexed by `Fin (n + 1)` in Čech complexes. -/
theorem finite_product_eq_finset_univ_inf {J : Type v} [Fintype J] (f : J → α) :
    ∏ᶜ f = Finset.univ.inf f :=
  le_antisymm
    (Finset.le_inf fun j _ ↦ leOfHom (Pi.π f j))
    (leOfHom (Pi.lift fun j ↦ homOfLE (Finset.inf_le (Finset.mem_univ j))))

/-- A property of the nonempty finite infima of a family `f` holds for the nonempty finite products
of its members `f (a j)`, such as the products `f (a 0) × ⋯ × f (a n)` in the terms of Čech
complexes: such a product is the infimum of `f` over the image of `a`. -/
theorem finite_product_of_forall_finset_inf {ι : Type v} {p : α → Prop} (f : ι → α)
    (h : ∀ s : Finset ι, s.Nonempty → p (s.inf f)) {J : Type w} [Finite J] [Nonempty J]
    (a : J → ι) : p (∏ᶜ fun j ↦ f (a j)) := by
  classical
  have := Fintype.ofFinite J
  rw [finite_product_eq_finset_univ_inf]
  exact Finset.inf_image Finset.univ a f ▸ h _ (Finset.univ_nonempty.image a)

end SemilatticeInf

section CompleteLattice

/-- In a complete lattice, the wide pullback of a nonempty family of elements below `U` is the
infimum of the family. -/
theorem widePullback_eq_iInf {α : Type u} [CompleteLattice α] {J : Type v} [Nonempty J] {U : α}
    (V : J → α) (f : ∀ j, V j ⟶ U) [HasWidePullback U V f] : widePullback U V f = ⨅ j, V j :=
  le_antisymm (le_iInf fun j ↦ leOfHom (WidePullback.π f j))
    (leOfHom (WidePullback.lift
      (homOfLE ((iInf_le V (Classical.arbitrary J)).trans (leOfHom (f _))))
      (fun j ↦ homOfLE (iInf_le V j)) fun _ ↦ Subsingleton.elim _ _))

end CompleteLattice

section OrderDual

/-- In `αᵒᵈ` for a `SemilatticeSup` with `OrderBot`, the finite product of a family `f : J → αᵒᵈ`
corresponds to the supremum of `OrderDual.ofDual (f j)`. -/
theorem ofDual_finite_product {α : Type u} [SemilatticeSup α] [OrderBot α] {J : Type v}
    [Fintype J] (f : J → αᵒᵈ) :
    OrderDual.ofDual (∏ᶜ f) = Finset.univ.sup fun j ↦ OrderDual.ofDual (f j) := by
  rw [finite_product_eq_finset_univ_inf, Finset.ofDual_inf, Function.comp_def]

/-- In `(Finset ι)ᵒᵈ` (ordered by reverse inclusion), the finite product of the singletons
`OrderDual.toDual {a j}` is the image of `a`. -/
theorem ofDual_finite_product_toDual_singleton {ι : Type u} [DecidableEq ι] {J : Type v}
    [Fintype J] (a : J → ι) :
    OrderDual.ofDual (∏ᶜ fun j ↦ (OrderDual.toDual ({a j} : Finset ι))) =
      Finset.univ.image a := by
  simp [ofDual_finite_product]

open scoped Classical in
/-- In `(Finset ι)ᵒᵈ` (ordered by reverse inclusion), the finite product of the singletons
`OrderDual.toDual {a j}` equals `Finset.univ` if and only if `a` is surjective. -/
theorem ofDual_finite_product_toDual_singleton_eq_univ_iff {ι : Type u} [Fintype ι] {J : Type v}
    [Finite J] (a : J → ι) :
    OrderDual.ofDual (∏ᶜ fun j ↦ (OrderDual.toDual ({a j} : Finset ι))) = Finset.univ ↔
      Function.Surjective a := by
  have := Fintype.ofFinite J
  rw [ofDual_finite_product_toDual_singleton, Finset.image_univ_eq_univ_iff]

end OrderDual

end CategoryTheory.Limits.CompleteLattice
