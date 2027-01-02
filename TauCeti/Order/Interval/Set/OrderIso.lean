/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Inclusion
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Principal ideals, principal filters and subintervals of a closed interval

For `u ∈ [a, b]`, the elements of the order `[a, b]` below `u` form the interval `[a, u]`, and those
above `u` form the interval `[u, b]`. For `u` and `v` in `[a, b]`, the interval from `u` to `v` in
the order `[a, b]` is the interval `[u, v]`. If `[a, b]` and `[c, d]` are isomorphic orders, then
`a ≤ b` if and only if `c ≤ d`, since these are the conditions for the intervals to be nonempty
(`OrderIso.le_iff_le_of_Icc`).

The elements of `Iic b` strictly below its top element form the interval `Iio b`, and for `a < b`
the interval `Iic a` embeds into `Iio b`.

## Main definitions

* `Set.Icc.iicOrderIso u : Iic u ≃o Icc a u` and `Set.Icc.iciOrderIso u : Ici u ≃o Icc u b`,
  for `u : Icc a b`;
* `Set.Icc.iccOrderIso u v : Icc u v ≃o Icc (u : α) v`, for `u v : Icc a b`.
* `Set.iicTopIioEquiv b : Iio b ≃o Iio (⟨b, le_rfl⟩ : Iic b)`.
* `Set.iicToIio h : Iic a ↪o Iio b`, for `h : a < b`.
-/

public section

/-- Isomorphic closed intervals are both nonempty or both empty, so their endpoints are comparable
in one order if and only if they are in the other. -/
theorem OrderIso.le_iff_le_of_Icc {α β : Type*} [Preorder α] [Preorder β] {a b : α} {c d : β}
    (e : Set.Icc a b ≃o Set.Icc c d) : a ≤ b ↔ c ≤ d := by
  simpa only [Set.nonempty_coe_sort, Set.nonempty_Icc] using e.toEquiv.nonempty_congr

namespace Set

variable {α : Type*} [Preorder α]

/-- The interval `Iio b` is the interval of the elements of `Iic b` strictly below its top. -/
-- Constructions that are indexed by one of the two intervals compute through this isomorphism.
@[expose]
def iicTopIioEquiv (b : α) : Iio b ≃o Iio (⟨b, le_rfl⟩ : Iic b) where
  toFun x := ⟨⟨x, x.property.le⟩, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  map_rel_iff' := Iff.rfl

@[simp]
theorem iicTopIioEquiv_apply (b : α) (x : Iio b) :
    iicTopIioEquiv b x = ⟨⟨x, x.property.le⟩, x.property⟩ := rfl

@[simp]
theorem iicTopIioEquiv_symm_apply (b : α) (x : Iio (⟨b, le_rfl⟩ : Iic b)) :
    (iicTopIioEquiv b).symm x = ⟨x.val, x.property⟩ := rfl

/-- For `a < b`, the inclusion of the interval `Iic a` into the interval `Iio b`. -/
-- Restrictions along this embedding compute on objects.
@[expose]
def iicToIio {a b : α} (h : a < b) : Iic a ↪o Iio b :=
  Subtype.orderEmbedding fun _ hx ↦ hx.trans_lt h

@[simp]
theorem iicToIio_apply {a b : α} (h : a < b) (x : Iic a) :
    iicToIio h x = ⟨x, x.property.trans_lt h⟩ := rfl

/-- The image in `Iio b` of an element of `Iic a` is at most the image `⟨a, h⟩` of the top element
`a`. -/
theorem iicToIio_le {a b : α} (h : a < b) (x : Iic a) : iicToIio h x ≤ ⟨a, h⟩ := x.property

end Set

namespace Set.Icc

variable {α : Type*} [Preorder α] {a b : α}

/-- The elements of `[a, b]` below `u` form the interval `[a, u]`. -/
def iicOrderIso (u : Icc a b) : Iic u ≃o Icc a (u : α) where
  toFun x := ⟨x, x.val.property.1, x.property⟩
  invFun x := ⟨⟨x, x.property.1, x.property.2.trans u.property.2⟩, x.property.2⟩
  map_rel_iff' := Iff.rfl

@[simp]
theorem iicOrderIso_apply (u : Icc a b) (x : Iic u) :
    iicOrderIso u x = ⟨x, x.val.property.1, x.property⟩ := (rfl)

@[simp]
theorem coe_iicOrderIso_symm_apply (u : Icc a b) (x : Icc a (u : α)) :
    ((iicOrderIso u).symm x : Icc a b) = inclusion (Icc_subset_Icc_right u.property.2) x := (rfl)

/-- The elements of `[a, b]` above `u` form the interval `[u, b]`. -/
def iciOrderIso (u : Icc a b) : Ici u ≃o Icc (u : α) b where
  toFun x := ⟨x, x.property, x.val.property.2⟩
  invFun x := ⟨⟨x, u.property.1.trans x.property.1, x.property.2⟩, x.property.1⟩
  map_rel_iff' := Iff.rfl

@[simp]
theorem iciOrderIso_apply (u : Icc a b) (x : Ici u) :
    iciOrderIso u x = ⟨x, x.property, x.val.property.2⟩ := (rfl)

@[simp]
theorem coe_iciOrderIso_symm_apply (u : Icc a b) (x : Icc (u : α) b) :
    ((iciOrderIso u).symm x : Icc a b) = inclusion (Icc_subset_Icc_left u.property.1) x := (rfl)

/-- The interval from `u` to `v` in the order `[a, b]` is the interval `[u, v]`. -/
def iccOrderIso (u v : Icc a b) : Icc u v ≃o Icc (u : α) v where
  toFun x := ⟨x, x.property⟩
  invFun x := ⟨⟨x, u.property.1.trans x.property.1, x.property.2.trans v.property.2⟩, x.property⟩
  map_rel_iff' := Iff.rfl

@[simp]
theorem coe_iccOrderIso_apply (u v : Icc a b) (x : Icc u v) :
    (iccOrderIso u v x : α) = (x : Icc a b) := (rfl)

@[simp]
theorem coe_iccOrderIso_symm_apply (u v : Icc a b) (x : Icc (u : α) v) :
    ((iccOrderIso u v).symm x : Icc a b) =
      inclusion (Icc_subset_Icc u.property.1 v.property.2) x := (rfl)

end Set.Icc
