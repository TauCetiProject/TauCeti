/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Hom.Set
public import Mathlib.Order.Interval.Set.Disjoint

/-!
# Products with intervals

A sequence tending to `atTop` exhausts each upper ray by bounded half-open intervals.
Taking products with a fixed set preserves this union.

A product `Ioi c ×ˢ s` of an upper ray with a set is stable under translation by `(a, 0)` with
`0 ≤ a` (`Set.add_mk_zero_mem_Ioi_prod`).

In a product of preorders, the strict lower ray of a point is the union of the products of a
strict lower ray in one coordinate with the closed lower ray in the other (`Set.Iio_prod_eq`),
the strict counterpart of Mathlib's `Set.Iic_prod_eq`.

The principal ideal and the principal filter of a point `x` of a binary product are order isomorphic
to the products of those of its coordinates (`Prod.iicOrderIso`, `Prod.iciOrderIso`), the binary
counterparts of `Pi.iicOrderIso` and `Pi.iciOrderIso`. Likewise a closed interval of a binary
product is order isomorphic to the product of the closed intervals between the coordinates of its
endpoints (`Prod.iccOrderIso`), the binary counterpart of `Pi.iccOrderIso`.
-/

public section

open Filter

namespace Set

/-- Rectangles with a fixed left endpoint and right endpoints tending to `atTop`
exhaust the product of the upper ray with the same spatial set. -/
theorem iUnion_Ioc_prod_eq_Ioi_prod {ι Ω : Type*} [LinearOrder ι] {u : ℕ → ι}
    (hu : Tendsto u atTop atTop) (s : ι) (A : Set Ω) :
    (⋃ n, Ioc s (u n) ×ˢ A) = Ioi s ×ˢ A := by
  rw [← iUnion_prod_const, iUnion_Ioc_eq_Ioi_self_iff.mpr
    (fun x _ => (hu.eventually (eventually_ge_atTop x)).exists)]

/-- Translating a point of `Ioi c ×ˢ s` by `(a, 0)` with `0 ≤ a` stays in `Ioi c ×ˢ s`. -/
theorem add_mk_zero_mem_Ioi_prod {α β : Type*} [AddZeroClass α] [Preorder α] [AddLeftMono α]
    [AddZeroClass β] {c a : α} {s : Set β} {z : α × β} (hz : z ∈ Ioi c ×ˢ s) (ha : 0 ≤ a) :
    z + (a, 0) ∈ Ioi c ×ˢ s := by
  simpa using And.intro (lt_add_of_lt_of_nonneg (mem_Ioi.1 hz.1) ha) hz.2

/-- In a product of preorders, `x < a` exactly when `x` lies strictly below `a` in one coordinate
and weakly below it in the other: `Iio a = Iio a.1 ×ˢ Iic a.2 ∪ Iic a.1 ×ˢ Iio a.2`. -/
theorem Iio_prod_eq {α β : Type*} [Preorder α] [Preorder β] (a : α × β) :
    Iio a = Iio a.1 ×ˢ Iic a.2 ∪ Iic a.1 ×ˢ Iio a.2 := by
  ext x
  simp [Prod.lt_iff]

end Set

namespace Prod

variable {α β : Type*} [Preorder α] [Preorder β] (x : α × β)

/-- The principal ideal of `x` in a binary product is order isomorphic to the product of the
principal ideals of the two coordinates of `x`. -/
def iicOrderIso : Set.Iic x ≃o Set.Iic x.1 × Set.Iic x.2 where
  toFun z := (⟨(z : α × β).1, z.property.1⟩, ⟨(z : α × β).2, z.property.2⟩)
  invFun z := ⟨(z.1, z.2), z.1.property, z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The first component of the image of `z ≤ x` under `Prod.iicOrderIso` is the first component
of `z`. -/
@[simp]
theorem coe_iicOrderIso_fst (z : Set.Iic x) : ((iicOrderIso x z).1 : α) = (z : α × β).1 := (rfl)

/-- The second component of the image of `z ≤ x` under `Prod.iicOrderIso` is the second component
of `z`. -/
@[simp]
theorem coe_iicOrderIso_snd (z : Set.Iic x) : ((iicOrderIso x z).2 : β) = (z : α × β).2 := (rfl)

/-- The inverse of `Prod.iicOrderIso` pairs the two components into a point below `x`. -/
@[simp]
theorem coe_iicOrderIso_symm_apply (z : Set.Iic x.1 × Set.Iic x.2) :
    ((iicOrderIso x).symm z : α × β) = (↑z.1, ↑z.2) := (rfl)

/-- The principal filter of `x` in a binary product is order isomorphic to the product of the
principal filters of the two coordinates of `x`. -/
def iciOrderIso : Set.Ici x ≃o Set.Ici x.1 × Set.Ici x.2 where
  toFun z := (⟨(z : α × β).1, z.property.1⟩, ⟨(z : α × β).2, z.property.2⟩)
  invFun z := ⟨(z.1, z.2), z.1.property, z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The first component of the image of `z ≥ x` under `Prod.iciOrderIso` is the first component
of `z`. -/
@[simp]
theorem coe_iciOrderIso_fst (z : Set.Ici x) : ((iciOrderIso x z).1 : α) = (z : α × β).1 := (rfl)

/-- The second component of the image of `z ≥ x` under `Prod.iciOrderIso` is the second component
of `z`. -/
@[simp]
theorem coe_iciOrderIso_snd (z : Set.Ici x) : ((iciOrderIso x z).2 : β) = (z : α × β).2 := (rfl)

/-- The inverse of `Prod.iciOrderIso` pairs the two components into a point above `x`. -/
@[simp]
theorem coe_iciOrderIso_symm_apply (z : Set.Ici x.1 × Set.Ici x.2) :
    ((iciOrderIso x).symm z : α × β) = (↑z.1, ↑z.2) := (rfl)

variable (y : α × β)

/-- The closed interval from `x` to `y` in a binary product is order isomorphic to the product of
the closed intervals between the coordinates of `x` and `y`. -/
def iccOrderIso : Set.Icc x y ≃o Set.Icc x.1 y.1 × Set.Icc x.2 y.2 where
  toFun z := (⟨(z : α × β).1, z.property.1.1, z.property.2.1⟩,
    ⟨(z : α × β).2, z.property.1.2, z.property.2.2⟩)
  invFun z := ⟨(z.1, z.2), ⟨z.1.property.1, z.2.property.1⟩, z.1.property.2, z.2.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The first component of the image of `z ∈ [x, y]` under `Prod.iccOrderIso` is the first component
of `z`. -/
@[simp]
theorem coe_iccOrderIso_fst (z : Set.Icc x y) :
    ((iccOrderIso x y z).1 : α) = (z : α × β).1 := (rfl)

/-- The second component of the image of `z ∈ [x, y]` under `Prod.iccOrderIso` is the second
component of `z`. -/
@[simp]
theorem coe_iccOrderIso_snd (z : Set.Icc x y) :
    ((iccOrderIso x y z).2 : β) = (z : α × β).2 := (rfl)

/-- The inverse of `Prod.iccOrderIso` pairs the two components into a point of `[x, y]`. -/
@[simp]
theorem coe_iccOrderIso_symm_apply (z : Set.Icc x.1 y.1 × Set.Icc x.2 y.2) :
    ((iccOrderIso x y).symm z : α × β) = (↑z.1, ↑z.2) := (rfl)

end Prod
