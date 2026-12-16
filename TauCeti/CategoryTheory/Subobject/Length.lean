/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.Order.KrullDimension
import Mathlib.Order.OrderIsoNat

/-!
# The length of an object

The **length** of an object `X` of a category is the Krull dimension of its lattice of subobjects,
the supremum of the lengths `n` of strict chains `X₀ < X₁ < ⋯ < Xₙ` of subobjects, in `ℕ∞`. This
mirrors Mathlib's `Module.length`, defined through the lattice of submodules, and agrees with it on
modules (`ModuleCat.length_eq`).

This file records the facts that hold in any category: the length is invariant under isomorphism
and monotone along monomorphisms, and in a category with zero morphisms and a zero object it
vanishes exactly on the zero objects. Additivity on short exact sequences, which needs an abelian
category, is in `TauCeti.CategoryTheory.Abelian.Length`.

## Main definitions

* `CategoryTheory.length X`: the length of an object `X`, the Krull dimension of `Subobject X`.

## Main results

* `CategoryTheory.length_eq_of_orderIso`: objects with isomorphic subobject lattices have the same
  length, and `CategoryTheory.Iso.length_eq`: length is invariant under isomorphism.
* `CategoryTheory.length_le_of_mono`: length is monotone along monomorphisms.
* `CategoryTheory.isArtinianObject_of_length_ne_top` and
  `CategoryTheory.isNoetherianObject_of_length_ne_top`: an object of finite length satisfies the
  descending and ascending chain conditions on subobjects.
* `CategoryTheory.length_image_le_right`: the image of a morphism is at most as long as its target.
* `Quiver.Hom.length_image_comp_le`: the image of `f ≫ g` is at most as long as the image of `g`.
* `CategoryTheory.End.length_image_pow_asHom_antitone` and
  `CategoryTheory.End.exists_length_image_pow_eq`: the lengths of the images of the powers of an
  endomorphism decrease, and stabilise.
* `CategoryTheory.length_image_eq_of_fac`: if `f` factors as a strong epimorphism `e : X ⟶ I`
  followed by a monomorphism, the image of `f` is as long as `I`.
* `CategoryTheory.length_eq_zero_iff`: an object has length zero exactly when it is a zero object,
  in a category with zero morphisms and a zero object.
* `CategoryTheory.length_eq_one_iff` and `CategoryTheory.length_eq_one_of_simple`: an object has
  length one exactly when it is simple.
* `CategoryTheory.eq_zero_of_length_image_eq_zero`: a morphism whose image has length zero is
  zero.

## Implementation notes

A monomorphism `f : X ⟶ Y` induces an order embedding of `Subobject X` into `Subobject Y`
(`CategoryTheory.Subobject.map`), whence monotonicity. Images are Mathlib's
`CategoryTheory.Limits.image`; a strong epi-mono factorization of `f` is an image of `f`
(`CategoryTheory.Limits.StrongEpiMonoFactorisation.toMonoIsImage`), so it passes through an object
isomorphic to `image f`. Lengths take values in
`ℕ∞`, so that objects of infinite length are allowed.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), Chapter VI, Section 1.
-/

public section

namespace CategoryTheory

open Limits

universe v u v' u'

variable {C : Type u} [Category.{v} C]

/-- The **length** of an object `X`: the Krull dimension of the lattice of subobjects of `X`, that
is the supremum of the lengths `n` of strict chains `X₀ < X₁ < ⋯ < Xₙ` of subobjects. For a module
this is `Module.length` (`ModuleCat.length_eq`). -/
noncomputable def length (X : C) : ℕ∞ :=
  (Order.krullDim (Subobject X)).unbot (by simp [Order.krullDim_eq_bot_iff])

/-- The length of `X`, as an element of `WithBot ℕ∞`, is the Krull dimension of `Subobject X`. -/
lemma coe_length (X : C) : (length X : WithBot ℕ∞) = Order.krullDim (Subobject X) :=
  WithBot.coe_unbot _ _

/-- Objects whose lattices of subobjects are isomorphic have the same length; the objects may lie
in different categories. -/
lemma length_eq_of_orderIso {D : Type u'} [Category.{v'} D] {X : C} {Y : D}
    (e : Subobject X ≃o Subobject Y) : length X = length Y :=
  WithBot.coe_injective (by rw [coe_length, coe_length, Order.krullDim_eq_of_orderIso e])

/-- **Length is invariant under isomorphism.** -/
lemma Iso.length_eq {X Y : C} (e : X ≅ Y) : length X = length Y :=
  length_eq_of_orderIso (Subobject.mapIsoToOrderIso e)

/-- **Length is monotone along monomorphisms**: the subobjects of `X` embed into those of `Y`
along a monomorphism `f : X ⟶ Y`. -/
theorem length_le_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] : length X ≤ length Y :=
  WithBot.coe_le_coe.1 (by
    rw [coe_length, coe_length]
    exact Order.krullDim_le_of_strictMono _
      ((Subobject.map f).monotone.strictMono_of_injective (Subobject.map_obj_injective f)))

/-- The subobject lattice of an object of finite length is finite-dimensional. -/
theorem finiteDimensionalOrder_subobject_of_length_ne_top {X : C} (h : length X ≠ ⊤) :
    FiniteDimensionalOrder (Subobject X) :=
  Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨by simp, fun heq ↦ h (WithBot.coe_eq_top.mp ((coe_length X).trans heq))⟩

/-- An object of finite length satisfies the descending chain condition on subobjects. -/
theorem isArtinianObject_of_length_ne_top {X : C} (h : length X ≠ ⊤) : IsArtinianObject X :=
  have := finiteDimensionalOrder_subobject_of_length_ne_top h
  (isArtinianObject.is_iff X).mpr (FiniteDimensionalOrder.wellFoundedLT (Subobject X))

/-- An object of finite length satisfies the ascending chain condition on subobjects. -/
theorem isNoetherianObject_of_length_ne_top {X : C} (h : length X ≠ ⊤) : IsNoetherianObject X :=
  have := finiteDimensionalOrder_subobject_of_length_ne_top h
  (isNoetherianObject.is_iff X).mpr (FiniteDimensionalOrder.wellFoundedGT (Subobject X))

/-- **The image of a morphism is at most as long as its target.** -/
theorem length_image_le_right {X Y : C} (f : X ⟶ Y) [HasImage f] : length (image f) ≤ length Y :=
  length_le_of_mono (image.ι f)

/-- **The image of a composite of a strong epimorphism and a monomorphism** is as long as the
object through which they pass: if `e ≫ m = f` with `e : X ⟶ I` a strong epimorphism and
`m : I ⟶ Y` a monomorphism, then `length (image f) = length I`. -/
theorem length_image_eq_of_fac {X Y I : C} {e : X ⟶ I} [StrongEpi e] {m : I ⟶ Y} [Mono m]
    {f : X ⟶ Y} [HasImage f] (fac : e ≫ m = f) : length (image f) = length I :=
  let F : StrongEpiMonoFactorisation f := { I := I, m := m, e := e, fac := fac }
  (IsImage.isoExt F.toMonoIsImage (Image.isImage f)).length_eq.symm

/-- **The image of a composite is at most as long as the image of its second factor**: the image
of `f ≫ g` embeds into the image of `g`. -/
theorem _root_.Quiver.Hom.length_image_comp_le {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [HasImage g]
    [HasImage (f ≫ g)] : length (image (f ≫ g)) ≤ length (image g) :=
  length_le_of_mono (image.preComp f g)

/-- **The lengths of the images of the powers of an endomorphism decrease.** -/
theorem End.length_image_pow_asHom_antitone {X : C} (f : End X)
    [∀ n : ℕ, HasImage (f ^ n).asHom] : Antitone fun n : ℕ ↦ length (image (f ^ n).asHom) :=
  antitone_nat_of_succ_le fun n ↦ by
    have h : (f ^ (n + 1)).asHom = f.asHom ≫ (f ^ n).asHom := by rw [pow_succ, End.mul_asHom]
    have : HasImage (f.asHom ≫ (f ^ n).asHom) := h ▸ inferInstance
    exact (image.eqToIso h).length_eq.trans_le (f.asHom.length_image_comp_le _)

/-- **The lengths of the images of the powers of an endomorphism stabilise**: from some power
`n` on, the image of `f ^ m` is as long as the image of `f ^ n`. -/
theorem End.exists_length_image_pow_eq {X : C} (f : End X) [∀ n : ℕ, HasImage (f ^ n).asHom] :
    ∃ n : ℕ, ∀ m, n ≤ m → length (image (f ^ m).asHom) = length (image (f ^ n).asHom) :=
  have ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition f.length_image_pow_asHom_antitone
  ⟨n, fun m hm ↦ (hn m hm).symm⟩

section ZeroObject

variable [HasZeroMorphisms C] [HasZeroObject C] {X Y : C}

/-- **An object has length zero exactly when it is a zero object.** -/
@[simp]
lemma length_eq_zero_iff : length X = 0 ↔ IsZero X := by
  rw [← WithBot.coe_inj, coe_length, WithBot.coe_zero, Order.krullDim_eq_zero_iff_of_orderTop]
  refine ⟨fun h ↦ by_contra fun hX ↦ ?_, Subobject.subsingleton_of_isZero⟩
  exact not_nontrivial_iff_subsingleton.2 h (Subobject.nontrivial_of_not_isZero hX)

/-- **An object has length one exactly when it is simple.** -/
lemma length_eq_one_iff : length X = 1 ↔ Simple X := by
  rw [← WithBot.coe_inj, coe_length, WithBot.coe_one, Order.krullDim_eq_one_iff_of_boundedOrder,
    simple_iff_subobject_isSimpleOrder]

/-- **A simple object has length one.** -/
@[simp]
lemma length_eq_one_of_simple (X : C) [Simple X] : length X = 1 :=
  length_eq_one_iff.2 ‹_›

/-- **A morphism is zero when its image has length zero.** -/
theorem eq_zero_of_length_image_eq_zero (f : X ⟶ Y) [HasImage f] (h : length (image f) = 0) :
    f = 0 := by
  rw [← image.fac f, (length_eq_zero_iff.mp h).eq_of_tgt (factorThruImage f) 0, zero_comp]

end ZeroObject

end CategoryTheory
