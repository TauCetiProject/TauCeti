/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Order.UpperLower

import TauCeti.Order.UpperLower

/-!
# The pointwise monoid of lower sets of an ordered group

For an ordered commutative group `α`, Mathlib makes `LowerSet α` a commutative monoid under the
pointwise product `s * t = {a * b | a ∈ s, b ∈ t}`, with unit `Set.Iic 1`. A lower set of `α` is
the initial segment of a cut of `α`, and this product is the left sum of cuts. For a set `M`, the
cut `M⁺` has the initial segment `lowerClosure M` and the cut `M⁻` has the initial segment
`(upperClosure M).compl`, the largest lower set disjoint from `M`.

This file shows that the product is monotone, gives the idempotent lower sets that come from a
submonoid, and extends lower sets along a monotone monoid homomorphism `f : α →*o β` by
`s ↦ lowerClosure (f '' s)`. That extension preserves products, and for an injective `f` on a
linearly ordered `α` it also preserves and reflects the order.

## Main definitions

* `OrderMonoidHom.mapLowerSet f`: the monoid homomorphism `LowerSet α →* LowerSet β`,
  `s ↦ lowerClosure (f '' s)`.

## Main statements

* `LowerSet.instIsOrderedMonoid`: the pointwise product of lower sets is monotone.
* `LowerSet.isIdempotentElem_lowerClosure`: the lower closure of a submonoid is idempotent.
* `LowerSet.isIdempotentElem_compl_upperClosure`: if `α` is linearly ordered and each element
  of `α` is a square, the largest lower set disjoint from a submonoid is idempotent.
* `LowerSet.mul_notMem_of_isIdempotentElem`: in a linearly ordered group, the complement of an
  idempotent lower set is closed under products.
* `OrderMonoidHom.mapLowerSet_lowerClosure`, `OrderMonoidHom.mapLowerSet_Iic`: the extension
  sends the cut `M⁺` to `(f '' M)⁺` and the principal cut `a⁺` to `(f a)⁺`.
* `OrderMonoidHom.mapLowerSet_le_mapLowerSet_iff`: for an injective `f` on a linearly ordered
  `α`, the extension of lower sets preserves and reflects the order.

## References

* F.-V. Kuhlmann, *A classification of Artin-Schreier defect extensions and a characterization
  of defectless fields*, Illinois J. Math. 54 (2010), 397-448; arXiv:1003.5639v1, §2.3 and
  Lemmas 2.13, 2.14.
-/

public section

open scoped Pointwise

namespace LowerSet

section OrderedCommGroup

variable {α : Type*} [CommGroup α] [Preorder α] [IsOrderedMonoid α] {s t : LowerSet α} {a b : α}

/-- The pointwise product of lower sets of an ordered commutative group is monotone. -/
@[to_additive /-- The pointwise sum of lower sets of an ordered additive commutative group is
monotone. -/]
instance instIsOrderedMonoid : IsOrderedMonoid (LowerSet α) where
  mul_le_mul_left s t h u := by
    rw [← coe_subset_coe, coe_mul, coe_mul]
    exact Set.mul_subset_mul (coe_subset_coe.2 h) subset_rfl

/-- A product of elements of two lower sets lies in their pointwise product. -/
@[to_additive /-- A sum of elements of two lower sets lies in their pointwise sum. -/]
theorem mul_mem_mul (ha : a ∈ s) (hb : b ∈ t) : a * b ∈ s * t := by
  rw [← SetLike.mem_coe, coe_mul]
  exact Set.mul_mem_mul ha hb

/-- The lower closure of a submonoid is an idempotent lower set. -/
theorem isIdempotentElem_lowerClosure {S : Type*} [SetLike S α] [SubmonoidClass S α] (H : S) :
    IsIdempotentElem (lowerClosure (H : Set α)) := by
  have hH : (H : Set α) * H = H := by
    refine (Set.mul_subset_iff.2 fun x hx y hy ↦ mul_mem hx hy).antisymm fun x hx ↦ ?_
    exact ⟨x, hx, 1, one_mem H, mul_one x⟩
  rw [IsIdempotentElem, ← lowerClosure_mul_distrib, hH]

end OrderedCommGroup

section LinearOrderedCommGroup

variable {α : Type*} [CommGroup α] [LinearOrder α] [IsOrderedMonoid α] {s : LowerSet α} {a b : α}

/-- If every element of a linearly ordered commutative group is a square, then the largest lower
set disjoint from a submonoid `H`, which consists of the elements below every element of `H`, is
idempotent. -/
theorem isIdempotentElem_compl_upperClosure (hα : ∀ x : α, IsSquare x) {S : Type*} [SetLike S α]
    [SubmonoidClass S α] (H : S) : IsIdempotentElem (upperClosure (H : Set α)).compl := by
  refine le_antisymm (coe_subset_coe.1 fun x hx ↦ ?_) (coe_subset_coe.1 fun x hx ↦ ?_)
  · rw [coe_mul] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    rw [SetLike.mem_coe, TauCeti.mem_compl_upperClosure_iff_forall_lt] at hy hz ⊢
    exact fun h hh ↦ mul_lt_of_lt_of_lt_one' (hy h hh) (hz 1 (one_mem H))
  · obtain ⟨r, rfl⟩ := hα x
    have hr : r ∈ (upperClosure (H : Set α)).compl := by
      rw [SetLike.mem_coe, TauCeti.mem_compl_upperClosure_iff_forall_lt] at hx
      rw [TauCeti.mem_compl_upperClosure_iff_forall_lt]
      exact fun h hh ↦ lt_of_not_ge fun hhr ↦
        (hx (h * h) (mul_mem hh hh)).not_ge (mul_le_mul' hhr hhr)
    exact mul_mem_mul hr hr

/-- An idempotent lower set of a linearly ordered commutative group contains each element whose
square it contains. -/
theorem mem_of_mul_self_mem_of_isIdempotentElem (hs : IsIdempotentElem s) (ha : a * a ∈ s) :
    a ∈ s := by
  rw [← hs.eq, ← SetLike.mem_coe, coe_mul] at ha
  obtain ⟨b, hb, c, hc, hbc⟩ := ha
  have hle : a * a ≤ max b c * max b c := by
    rw [← hbc]
    exact mul_le_mul' (le_max_left b c) (le_max_right b c)
  have ha : a ≤ max b c := le_of_not_gt fun h ↦ hle.not_gt (mul_lt_mul_of_lt_of_lt h h)
  rcases max_choice b c with h | h
  · exact s.lower (ha.trans_eq h) hb
  · exact s.lower (ha.trans_eq h) hc

/-- In a linearly ordered commutative group, the complement of an idempotent lower set is closed
under products. -/
theorem mul_notMem_of_isIdempotentElem (hs : IsIdempotentElem s) (ha : a ∉ s) (hb : b ∉ s) :
    a * b ∉ s := fun hab ↦ by
  have hmin : min a b ∈ s := mem_of_mul_self_mem_of_isIdempotentElem hs <|
    s.lower (mul_le_mul' (min_le_left a b) (min_le_right a b)) hab
  rcases min_choice a b with h | h
  · rw [h] at hmin
    exact ha hmin
  · rw [h] at hmin
    exact hb hmin

end LinearOrderedCommGroup

end LowerSet

namespace OrderMonoidHom

section Preorder

variable {α β : Type*} [CommGroup α] [Preorder α] [IsOrderedMonoid α] [CommGroup β] [Preorder β]
  [IsOrderedMonoid β]

/-- A monotone monoid homomorphism `f : α →*o β` extends lower sets of `α` to lower sets of `β`
by `s ↦ lowerClosure (f '' s)`, and this extension preserves products. -/
@[to_additive /-- A monotone additive monoid homomorphism `f : α →+o β` extends
lower sets of `α` to lower sets of `β` by `s ↦ lowerClosure (f '' s)`, and this extension
preserves sums. -/]
def mapLowerSet (f : α →*o β) : LowerSet α →* LowerSet β where
  toFun s := lowerClosure (f '' s)
  map_one' := by
    rw [← LowerSet.Iic_one, ← LowerSet.Iic_one]
    refine le_antisymm (lowerClosure_le.2 ?_) (LowerSet.Iic_le.2 ?_)
    · rintro _ ⟨a, ha, rfl⟩
      simp only [SetLike.mem_coe, LowerSet.mem_Iic_iff] at ha ⊢
      exact (f.monotone' ha).trans_eq (map_one f)
    · exact subset_lowerClosure ⟨1, LowerSet.mem_Iic_iff.2 le_rfl, map_one f⟩
  map_mul' s t := by
    rw [LowerSet.coe_mul, Set.image_mul, lowerClosure_mul_distrib]

/-- The extension of a lower set `s` along `f` is the lower closure of `f '' s`. -/
@[to_additive /-- The extension of a lower set `s` along `f` is the lower closure of `f '' s`. -/]
theorem mapLowerSet_apply (f : α →*o β) (s : LowerSet α) :
    f.mapLowerSet s = lowerClosure (f '' s) :=
  (rfl)

/-- An element `b` is in the extension of `s` along `f` if and only if `b ≤ f a` for an `a ∈ s`. -/
@[to_additive (attr := simp) /-- An element `b` is in the extension of `s` along `f` if and only
if `b ≤ f a` for an `a ∈ s`. -/]
theorem mem_mapLowerSet {f : α →*o β} {s : LowerSet α} {b : β} :
    b ∈ f.mapLowerSet s ↔ ∃ a ∈ s, b ≤ f a := by
  simp only [mapLowerSet_apply, mem_lowerClosure, Set.exists_mem_image, SetLike.mem_coe]

/-- The extension of the cut `M⁺ = lowerClosure M` along `f` is the cut `(f '' M)⁺`. -/
@[to_additive (attr := simp) /-- The extension of the cut `M⁺ = lowerClosure M` along `f` is the
cut `(f '' M)⁺`. -/]
theorem mapLowerSet_lowerClosure (f : α →*o β) (M : Set α) :
    f.mapLowerSet (lowerClosure M) = lowerClosure (f '' M) := by
  rw [mapLowerSet_apply]
  refine le_antisymm (lowerClosure_le.2 ?_)
    (lowerClosure_mono (Set.image_mono subset_lowerClosure))
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨m, hm, ham⟩ := mem_lowerClosure.1 ha
  exact mem_lowerClosure.2 ⟨f m, ⟨m, hm, rfl⟩, f.monotone' ham⟩

/-- The extension of the principal cut `a⁺ = Iic a` along `f` is the principal cut `(f a)⁺`. -/
@[to_additive (attr := simp) /-- The extension of the principal cut `a⁺ = Iic a` along `f` is
the principal cut `(f a)⁺`. -/]
theorem mapLowerSet_Iic (f : α →*o β) (a : α) :
    f.mapLowerSet (LowerSet.Iic a) = LowerSet.Iic (f a) := by
  rw [← lowerClosure_singleton, mapLowerSet_lowerClosure, Set.image_singleton,
    lowerClosure_singleton]

end Preorder

section LinearOrder

variable {α β : Type*} [CommGroup α] [LinearOrder α] [IsOrderedMonoid α] [CommGroup β]
  [PartialOrder β] [IsOrderedMonoid β] {f : α →*o β} {s t : LowerSet α}

/-- For an injective monotone monoid homomorphism `f` on a linearly ordered group, the extension
of lower sets along `f` preserves and reflects the order. -/
@[to_additive /-- For an injective monotone additive monoid homomorphism `f` on a linearly
ordered group, the extension of lower sets along `f` preserves and reflects the order. -/]
theorem mapLowerSet_le_mapLowerSet_iff (hf : Function.Injective f) :
    f.mapLowerSet s ≤ f.mapLowerSet t ↔ s ≤ t := by
  rw [mapLowerSet_apply, mapLowerSet_apply]
  refine ⟨fun h ↦ LowerSet.coe_subset_coe.1 fun a ha ↦ ?_,
    fun h ↦ lowerClosure_mono (Set.image_mono (LowerSet.coe_subset_coe.2 h))⟩
  obtain ⟨_, ⟨b, hb, rfl⟩, hab⟩ :=
    mem_lowerClosure.1 <| LowerSet.coe_subset_coe.2 h <| subset_lowerClosure ⟨a, ha, rfl⟩
  exact t.lower ((f.monotone'.strictMono_of_injective hf).le_iff_le.1 hab) hb

/-- For an injective monotone monoid homomorphism `f` on a linearly ordered group, the extension
of lower sets along `f` is injective. -/
@[to_additive /-- For an injective monotone additive monoid homomorphism `f` on a linearly
ordered group, the extension of lower sets along `f` is injective. -/]
theorem mapLowerSet_injective (hf : Function.Injective f) : Function.Injective f.mapLowerSet :=
  fun _ _ h ↦ le_antisymm ((mapLowerSet_le_mapLowerSet_iff hf).1 h.le)
    ((mapLowerSet_le_mapLowerSet_iff hf).1 h.ge)

end LinearOrder

end OrderMonoidHom
