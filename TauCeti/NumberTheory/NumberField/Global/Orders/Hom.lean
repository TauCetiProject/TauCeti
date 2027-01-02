/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.Basic
public import TauCeti.NumberTheory.NumberField.TotallyPositive

/-!
# Morphisms of number-field orders

A morphism of orders includes a map of their ambient number fields. This lets it act on
denominators of fractional ideals. Its restriction to the orders is a ring homomorphism, and
it carries totally positive generators to totally positive generators. These are the two
ingredients needed for maps on wide and narrow Picard groups.

## References

* G. S. Kopp and J. C. Lagarias, *Class Field Theory for Orders of Number Fields*, §2.
-/

public section
noncomputable section

open NumberField

namespace TauCeti.GlobalNumberFields

namespace NumberFieldOrder

universe u v w z

/-- A morphism of number-field orders: a homomorphism of their ambient fields that maps the
source order into the target order. The ambient map is part of the data so that it can also map
elements with denominators. -/
structure Hom {K : Type u} [Field K] [NumberField K]
    {L : Type v} [Field L] [NumberField L]
    (O : NumberFieldOrder K) (O' : NumberFieldOrder L) where
  /-- The map on ambient number fields. -/
  fieldHom : K →+* L
  /-- The ambient map carries the source order into the target order. -/
  map_mem' : ∀ ⦃x : K⦄, x ∈ O.toSubalgebra → fieldHom x ∈ O'.toSubalgebra

namespace Hom

variable {K : Type u} [Field K] [NumberField K]
variable {L : Type v} [Field L] [NumberField L]
variable {M : Type w} [Field M] [NumberField M]
variable {N : Type z} [Field N] [NumberField N]
variable {O : NumberFieldOrder K} {O' : NumberFieldOrder L}
variable {O'' : NumberFieldOrder M}
variable {O''' : NumberFieldOrder N}

/-- An order morphism acts on ambient field elements through its field homomorphism. -/
instance : FunLike (Hom O O') K L where
  coe f := f.fieldHom
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

instance : RingHomClass (Hom O O') K L where
  map_add f := f.fieldHom.map_add
  map_zero f := f.fieldHom.map_zero
  map_mul f := f.fieldHom.map_mul
  map_one f := f.fieldHom.map_one

@[simp]
theorem coe_mk (φ : K →+* L) (h : ∀ ⦃x : K⦄, x ∈ O.toSubalgebra → φ x ∈ O'.toSubalgebra) :
    ⇑(Hom.mk φ h : Hom O O') = φ :=
  rfl

@[simp]
theorem coe_fieldHom (f : Hom O O') : ⇑f.fieldHom = f :=
  rfl

/-- An order morphism maps elements of the source order into the target order. -/
theorem map_mem (f : Hom O O') {x : K} (hx : x ∈ O.toSubalgebra) :
    f x ∈ O'.toSubalgebra :=
  f.map_mem' hx

/-- Restrict an order morphism to a ring homomorphism of its two orders. -/
def toOrderHom (f : Hom O O') : O.toSubalgebra →+* O'.toSubalgebra :=
  f.fieldHom.restrict O.toSubalgebra O'.toSubalgebra (fun _ hx => f.map_mem hx)

@[simp]
theorem toOrderHom_apply (f : Hom O O') (x : O.toSubalgebra) :
    ((f.toOrderHom x : O'.toSubalgebra) : L) = f (x : K) :=
  by simp [toOrderHom]

/-- The restriction of an order morphism to the orders is injective, since the ambient map is a
homomorphism of fields. -/
theorem toOrderHom_injective (f : Hom O O') : Function.Injective f.toOrderHom := fun x y h =>
  Subtype.ext <| f.fieldHom.injective <| by
    simpa using congrArg (fun z : O'.toSubalgebra => (z : L)) h

/-- An order morphism carries nonzero divisors of the source order to nonzero divisors of the
target order. -/
theorem nonZeroDivisors_le_comap (f : Hom O O') :
    nonZeroDivisors O.toSubalgebra ≤
      (nonZeroDivisors O'.toSubalgebra).comap f.toOrderHom :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ f.toOrderHom_injective

/-- On fraction fields, the localization of `f.toOrderHom` is the ambient field map of `f`. -/
@[simp]
theorem isLocalization_map_toOrderHom (f : Hom O O') :
    IsLocalization.map L f.toOrderHom f.nonZeroDivisors_le_comap = f.fieldHom :=
  IsFractionRing.ringHom_ext (A := O.toSubalgebra) fun x => by
    rw [IsLocalization.map_eq]
    exact f.toOrderHom_apply x

/-- Two order morphisms agreeing on the ambient field are equal. -/
@[ext]
theorem ext {f g : Hom O O'} (h : ∀ x : K, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The identity morphism of an order. -/
def id (O : NumberFieldOrder K) : Hom O O where
  fieldHom := RingHom.id K
  map_mem' := fun {_x} hx => hx

/-- Composition of order morphisms, including their maps on ambient fields. -/
def comp (g : Hom O' O'') (f : Hom O O') : Hom O O'' where
  fieldHom := g.fieldHom.comp f.fieldHom
  map_mem' := fun {x} hx => g.map_mem' (f.map_mem' (x := x) hx)

@[simp]
theorem id_apply (O : NumberFieldOrder K) (x : K) : (Hom.id O) x = x := by
  simp [id]

@[simp]
theorem comp_apply (g : Hom O' O'') (f : Hom O O') (x : K) :
    (g.comp f) x = g (f x) := by
  simp [comp]

/-- Restriction to the orders respects composition. -/
@[simp]
theorem toOrderHom_comp (g : Hom O' O'') (f : Hom O O') :
    (g.comp f).toOrderHom = g.toOrderHom.comp f.toOrderHom := by
  ext x
  rfl

/-- Restricting the identity morphism gives the identity on the order. -/
@[simp]
theorem toOrderHom_id (O : NumberFieldOrder K) :
    (Hom.id O).toOrderHom = RingHom.id O.toSubalgebra := by
  ext x
  rfl

@[simp]
theorem id_comp (f : Hom O O') : (Hom.id O').comp f = f := by ext x; rfl

@[simp]
theorem comp_id (f : Hom O O') : f.comp (Hom.id O) = f := by ext x; rfl

/-- Composition of order morphisms is associative. -/
theorem comp_assoc (h : Hom O'' O''') (g : Hom O' O'') (f : Hom O O') :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x
  rfl

/-- Restricting a real place of the target field along an order morphism gives a real place
of the source field. -/
theorem isReal_comap (f : Hom O O') {w : InfinitePlace L} (hw : w.IsReal) :
    (w.comap f.fieldHom).IsReal :=
  hw.comap f.fieldHom

/-- A morphism of orders preserves total positivity in the ambient number fields. In
particular it takes generators of narrowly principal fractional ideals to positive generators. -/
theorem isTotallyPositive_map (f : Hom O O') {x : K} (hx : IsTotallyPositive x) :
    IsTotallyPositive (f x) :=
  hx.map f.fieldHom

/-- Inclusion between orders of the same field is an order morphism. -/
def ofLE {O O' : NumberFieldOrder K} (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    Hom O O' where
  fieldHom := RingHom.id K
  map_mem' := fun {_x} hx => h hx

@[simp]
theorem ofLE_apply {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) (x : K) :
    ofLE h x = x := by simp [ofLE]

/-- Inclusions between orders of the same field compose: for `O ⊆ O' ⊆ O''`, the inclusion
`O' → O''` after `O → O'` is the inclusion `O → O''`. -/
@[simp]
theorem ofLE_comp_ofLE {O O' O'' : NumberFieldOrder K} (h : O.toSubalgebra ≤ O'.toSubalgebra)
    (h' : O'.toSubalgebra ≤ O''.toSubalgebra) :
    (ofLE h').comp (ofLE h) = ofLE (h.trans h') :=
  ext fun _ ↦ rfl

end Hom

end NumberFieldOrder

end TauCeti.GlobalNumberFields
