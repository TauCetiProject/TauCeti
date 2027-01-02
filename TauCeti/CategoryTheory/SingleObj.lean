/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Functor.OfSequence

/-!
# One-object categories of opposite monoids

For a monoid `M`, the one-object category `SingleObj M` has the elements of `M` as endomorphisms
of its object `∗`, composed by `f ≫ g = g * f`. Reversing the multiplication is the same as
reversing the composition: `SingleObj Mᵐᵒᵖ` is isomorphic to the opposite category
`(SingleObj M)ᵒᵖ`, a morphism `op a` going to `a.op`. The category `SingleObj M` is also
essentially small as soon as `M` is small, since it has one object.

In `SingleObj Mᵐᵒᵖ` composition is multiplication in `M` in the written order, so the composite
`c₀ ⟶ cₙ` of a sequence of arrows `fᵢ : cᵢ ⟶ cᵢ₊₁` is the product `f₀ ⋯ fₙ₋₁` in `M`
(`CategoryTheory.SingleObj.unop_ofSequence_map_homOfLE_zero`). This is how sequence conditions on
the one-object category of left modules over a ring, such as T-nilpotence, become conditions on
products in the ring.

A homomorphism `f : M →* End X` is a functor `SingleObj.functor f` from `SingleObj M` to the
category of `X`. It is faithful exactly if `f` is injective and full exactly if `f` is surjective,
and its essential image consists of the objects isomorphic to `X`.

## Main definitions

* `CategoryTheory.SingleObj.mulOppositeEquiv M : SingleObj Mᵐᵒᵖ ≌ (SingleObj M)ᵒᵖ`, with the
  computation lemmas `mulOppositeEquiv_functor_obj`, `mulOppositeEquiv_functor_map`,
  `mulOppositeEquiv_inverse_obj` and `mulOppositeEquiv_inverse_map`, and identity unit and counit
  components.

## Main results

* The instance `EssentiallySmall.{w} (SingleObj M)` for a `w`-small monoid `M`.
* `CategoryTheory.SingleObj.functor_ext`: functors to `SingleObj M` with the same values on
  morphisms are equal. The morphisms `eqToHom` between objects of `SingleObj M` are `1`
  (`CategoryTheory.SingleObj.eqToHom_eq_one`), and composing with them does not change an element of
  `M` (`CategoryTheory.SingleObj.eqToHom_comp_comp_eqToHom`).
* `CategoryTheory.SingleObj.faithful_functor_iff`, `CategoryTheory.SingleObj.full_functor_iff` and
  `CategoryTheory.SingleObj.essImage_functor`: faithfulness, fullness and the essential image of the
  functor `SingleObj.functor f`.
* `CategoryTheory.SingleObj.unop_ofSequence_map_homOfLE_zero`: in `SingleObj Mᵐᵒᵖ`, the composite
  of the first `n` arrows of a sequence is the product of the arrows in `M`, in order, and
  `CategoryTheory.SingleObj.unop_ofSequence_map_homOfLE_zero_comp` follows it by one more arrow.
-/

public section

universe w

open Opposite

namespace CategoryTheory.SingleObj

variable (M : Type*) [Monoid M]

/-- Arrows in the one-object category of a monoid are its elements. -/
def arrowEquiv : Arrow (SingleObj M) ≃ M where
  toFun α := α.hom
  invFun m := Arrow.mk (X := SingleObj.star M) (Y := SingleObj.star M) m
  left_inv α := by
    cases α with | mk l r hom =>
    cases l; cases r; rfl
  right_inv _ := rfl

@[simp] theorem arrowEquiv_apply (α : Arrow (SingleObj M)) :
    arrowEquiv M α = (α.hom : M) := (rfl)

@[simp] theorem arrowEquiv_symm_apply (m : M) :
    (arrowEquiv M).symm m = Arrow.mk (X := SingleObj.star M) (Y := SingleObj.star M) m := (rfl)


/-- The isomorphism of categories `SingleObj Mᵐᵒᵖ ≌ (SingleObj M)ᵒᵖ`: a morphism `op a` goes to
`a.op`. -/
def mulOppositeEquiv : SingleObj Mᵐᵒᵖ ≌ (SingleObj M)ᵒᵖ where
  functor :=
    { obj _ := op (SingleObj.star M)
      map f := Quiver.Hom.op (X := SingleObj.star M) (Y := SingleObj.star M) (MulOpposite.unop f)
      map_id _ := rfl
      map_comp _ _ := rfl }
  inverse :=
    { obj _ := SingleObj.star Mᵐᵒᵖ
      map f := (MulOpposite.op f.unop : Mᵐᵒᵖ)
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

variable {M}

/-- The functor of `mulOppositeEquiv M` sends the object to `op ∗`. -/
@[simp]
theorem mulOppositeEquiv_functor_obj (X : SingleObj Mᵐᵒᵖ) :
    (mulOppositeEquiv M).functor.obj X = op (SingleObj.star M) :=
  (rfl)

/-- The functor of `mulOppositeEquiv M` sends `op a` to `a.op`. -/
@[simp]
theorem mulOppositeEquiv_functor_map {X Y : SingleObj Mᵐᵒᵖ} (f : X ⟶ Y) :
    (mulOppositeEquiv M).functor.map f =
      Quiver.Hom.op (X := SingleObj.star M) (Y := SingleObj.star M) (MulOpposite.unop f) :=
  (rfl)

/-- The inverse of `mulOppositeEquiv M` sends the object to `∗`. -/
@[simp]
theorem mulOppositeEquiv_inverse_obj (X : (SingleObj M)ᵒᵖ) :
    (mulOppositeEquiv M).inverse.obj X = SingleObj.star Mᵐᵒᵖ :=
  (rfl)

/-- The inverse of `mulOppositeEquiv M` sends `a.op` to `op a`. -/
@[simp]
theorem mulOppositeEquiv_inverse_map {X Y : (SingleObj M)ᵒᵖ} (f : X ⟶ Y) :
    (mulOppositeEquiv M).inverse.map f = (MulOpposite.op f.unop : Mᵐᵒᵖ) :=
  (rfl)

/-- The unit of `mulOppositeEquiv M` is the identity. -/
@[simp]
theorem mulOppositeEquiv_unitIso_hom_app (X : SingleObj Mᵐᵒᵖ) :
    (mulOppositeEquiv M).unitIso.hom.app X = 𝟙 X :=
  (rfl)

/-- The inverse unit of `mulOppositeEquiv M` is the identity. -/
@[simp]
theorem mulOppositeEquiv_unitIso_inv_app (X : SingleObj Mᵐᵒᵖ) :
    (mulOppositeEquiv M).unitIso.inv.app X = 𝟙 X :=
  (rfl)

/-- The counit of `mulOppositeEquiv M` is the identity. -/
@[simp]
theorem mulOppositeEquiv_counitIso_hom_app (X : (SingleObj M)ᵒᵖ) :
    (mulOppositeEquiv M).counitIso.hom.app X = 𝟙 X :=
  (rfl)

/-- The inverse counit of `mulOppositeEquiv M` is the identity. -/
@[simp]
theorem mulOppositeEquiv_counitIso_inv_app (X : (SingleObj M)ᵒᵖ) :
    (mulOppositeEquiv M).counitIso.inv.app X = 𝟙 X :=
  (rfl)

/-- **Composites of sequences in `SingleObj Mᵐᵒᵖ`.** The composite `c₀ ⟶ cₙ` of a sequence of
arrows `fᵢ : cᵢ ⟶ cᵢ₊₁` is the product `f₀ ⋯ fₙ₋₁` in `M`: passing through the multiplicative
opposite puts the newest factor on the right. -/
theorem unop_ofSequence_map_homOfLE_zero {c : ℕ → SingleObj Mᵐᵒᵖ} (f : ∀ i, c i ⟶ c (i + 1))
    (n : ℕ) :
    MulOpposite.unop ((Functor.ofSequence f).map (homOfLE (Nat.zero_le n))) =
      ((List.range n).map fun i ↦ MulOpposite.unop (f i)).prod := by
  induction n with
  | zero => simp [SingleObj.id_as_one]
  | succ n ih =>
    rw [Functor.ofSequence_map_homOfLE_le_succ f (Nat.zero_le n), SingleObj.comp_as_mul,
      MulOpposite.unop_mul, ih, List.prod_range_succ]

/-- In `SingleObj Mᵐᵒᵖ`, following the composite `c₀ ⟶ cₘ` of a sequence of arrows by `t`
multiplies the product `f₀ ⋯ fₘ₋₁` in `M` by `t` on the right. -/
theorem unop_ofSequence_map_homOfLE_zero_comp {c : ℕ → SingleObj Mᵐᵒᵖ}
    (f : ∀ i, c i ⟶ c (i + 1)) (m : ℕ) {X : SingleObj Mᵐᵒᵖ}
    (t : (Functor.ofSequence f).obj m ⟶ X) :
    MulOpposite.unop ((Functor.ofSequence f).map (homOfLE (Nat.zero_le m)) ≫ t) =
      ((List.range m).map fun i ↦ MulOpposite.unop (f i)).prod * MulOpposite.unop t := by
  rw [SingleObj.comp_as_mul, MulOpposite.unop_mul, unop_ofSequence_map_homOfLE_zero]

/-- A one-object category is essentially small as soon as its endomorphism monoid is small. -/
instance [Small.{w} M] : EssentiallySmall.{w} (SingleObj M) :=
  have : Small.{w} (SingleObj M) := inferInstanceAs (Small.{w} Unit)
  have : LocallySmall.{w} (SingleObj M) := ⟨fun _ _ ↦ inferInstanceAs (Small.{w} M)⟩
  essentiallySmall_of_small_of_locallySmall _

section EqToHom

variable {D : Type*} [Category* D]

/-- The morphism of a one-object category defined by an equality of objects is `1`. This is not a
`simp` lemma: any two objects are definitionally equal, so `simp` already rewrites `eqToHom h` to an
identity morphism by `CategoryTheory.eqToHom_refl`. -/
theorem eqToHom_eq_one {x y : SingleObj M} (h : x = y) :
    eqToHom h = (1 : M) := by
  subst h
  exact id_as_one M x

/-- In a one-object category, composition with morphisms defined by equalities of objects does not
change a morphism, as an element of the monoid. -/
theorem eqToHom_comp_comp_eqToHom {w x y z : SingleObj M} (h : w = x) (f : x ⟶ y)
    (h' : y = z) : eqToHom h ≫ f ≫ eqToHom h' = (f : M) := by
  subst h h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Two functors to a one-object category are equal if they have the same values on morphisms. -/
theorem functor_ext {F G : D ⥤ SingleObj M}
    (h : ∀ {x y : D} (f : x ⟶ y), (F.map f : M) = G.map f) : F = G :=
  CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) fun _ _ f ↦
    (h f).trans (eqToHom_comp_comp_eqToHom _ (G.map f) _).symm

end EqToHom

section Functor

variable {C : Type*} [Category* C] {X : C} (f : M →* End X)

/-- The functor `SingleObj M ⥤ C` of `f : M →* End X` is faithful exactly if `f` is injective. -/
@[simp]
theorem faithful_functor_iff : (functor f).Faithful ↔ Function.Injective f :=
  ⟨fun h _ _ hab ↦ h.map_injective (X := star M) (Y := star M) (congrArg End.asHom hab),
    fun h ↦ ⟨fun hab ↦ h (congrArg End.of hab)⟩⟩

/-- The functor `SingleObj M ⥤ C` of `f : M →* End X` is full exactly if `f` is surjective. -/
@[simp]
theorem full_functor_iff : (functor f).Full ↔ Function.Surjective f :=
  ⟨fun h g ↦ (h.map_surjective (X := star M) (Y := star M) g.asHom).imp fun _ ↦ congrArg End.of,
    fun h ↦ ⟨fun g ↦ (h (End.of g)).imp fun _ ↦ congrArg End.asHom⟩⟩

/-- The essential image of the functor `SingleObj M ⥤ C` of `f : M →* End X` consists of the objects
isomorphic to `X`. -/
@[simp]
theorem essImage_functor : (functor f).essImage = (ObjectProperty.singleton X).isoClosure := by
  ext Y
  simp only [Functor.essImage, functor_obj, exists_const, ObjectProperty.prop_isoClosure_iff,
    ObjectProperty.singleton_iff, exists_prop, exists_eq_left']
  exact ⟨fun ⟨i⟩ ↦ ⟨i.symm⟩, fun ⟨i⟩ ↦ ⟨i.symm⟩⟩

end Functor

end CategoryTheory.SingleObj
