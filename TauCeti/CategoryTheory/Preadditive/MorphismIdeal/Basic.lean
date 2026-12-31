/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Quotient.Linear
public import Mathlib.CategoryTheory.Quotient.Preadditive
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Two-sided ideals of a preadditive category and their quotients

A **two-sided ideal** `I` of a preadditive category `C` assigns to every pair of objects an
additive subgroup `I(X, Y)` of the hom group `X ⟶ Y`, stable under composition with arbitrary
morphisms on either side. Two parallel morphisms are congruent modulo `I` when their difference
lies in `I`; this is a congruence, and the quotient category `C/I` has the objects of `C` and the
hom groups `(X ⟶ Y) ⧸ I(X, Y)`.

Such quotients are how stable categories arise: the stable category of a Frobenius exact category
is the quotient by the ideal of morphisms factoring through a projective-injective object, and
the homotopy category of complexes is the quotient by the ideal of null-homotopic chain maps.
This file supplies the generic part of that construction, for an arbitrary ideal:

* the quotient category is preadditive, the quotient functor is additive, full and essentially
  surjective, and its hom groups are the quotient groups `(X ⟶ Y) ⧸ I(X, Y)`;
* every ideal is the kernel of its quotient functor, and conversely the morphisms an additive
  functor sends to zero form an ideal;
* an additive functor factors through `C/I` exactly when it kills `I`, and the factorization is
  additive (and linear, when the functor is);
* over an `R`-linear category every ideal is automatically stable under the scalar action, so the
  quotient is `R`-linear with an `R`-linear quotient functor.

The quotient is Mathlib's `CategoryTheory.Quotient` by the congruence `TauCeti.MorphismIdeal.rel`,
so its general API — uniqueness of factorizations (`CategoryTheory.Quotient.lift_unique'`),
descent of natural transformations (`CategoryTheory.Quotient.natTransLift`), and fullness and
faithfulness of precomposition with the quotient functor — applies to `C/I` unchanged.

## Main definitions

* `TauCeti.MorphismIdeal C`: a two-sided ideal of the preadditive category `C`, ordered by
  inclusion.
* `CategoryTheory.Functor.kerIdeal F`: the ideal of morphisms an additive functor `F` sends to
  zero.
* `TauCeti.MorphismIdeal.rel I`: congruence modulo `I`.
* `TauCeti.MorphismIdeal.Quotient I` and `TauCeti.MorphismIdeal.quotientFunctor I`: the quotient
  category `C/I` and the quotient functor `C ⥤ C/I`.
* `TauCeti.MorphismIdeal.homAddEquiv I X Y`: the identification of the hom group of `C/I` with
  the quotient group `(X ⟶ Y) ⧸ I(X, Y)`.
* `TauCeti.MorphismIdeal.lift I F hF`: the factorization through `C/I` of a functor killing `I`.

## Main results

* `TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff`: a morphism becomes zero in `C/I`
  exactly when it lies in `I`, and `TauCeti.MorphismIdeal.kerIdeal_quotientFunctor` the resulting
  statement that `I` is the kernel of its quotient functor.
* `TauCeti.MorphismIdeal.exists_quotientFunctor_comp_eq_iff`: an additive functor factors through
  `C/I` exactly when its kernel contains `I`.
* `TauCeti.MorphismIdeal.smul_mem`: an ideal of an `R`-linear category is stable under scalars.
* `⊤` and `⊥`: the ideal of all morphisms and the zero ideal, the top and bottom of the order.
* `TauCeti.MorphismIdeal.isZero_quotientFunctor_obj_iff`: an object becomes zero in `C/I` exactly
  when its identity belongs to `I`.
* `TauCeti.MorphismIdeal.not_isSplitMono_of_mem`: an ideal not containing `𝟙 X` contains no split
  monomorphism, in particular no isomorphism, out of `X`.
* `TauCeti.MorphismIdeal.isIso_quotientFunctor_map_iff`: a morphism becomes invertible in `C/I`
  exactly when it admits a two-sided inverse modulo `I`.

## References

* M. Auslander, I. Reiten, S. Smalø, *Representation Theory of Artin Algebras*, CUP (1995),
  Chapter IV, Section 1 (ideals of an additive category and the associated quotient categories).
* D. Happel, *Triangulated Categories in the Representation Theory of Finite Dimensional
  Algebras*, LMS Lecture Note Series 119, CUP (1988), Section I.2.
-/

public section

universe v u v' u'

namespace TauCeti

open CategoryTheory

/-- A **two-sided ideal** of a preadditive category `C`: for every pair of objects an additive
subgroup `hom X Y` of the morphisms `X ⟶ Y`, such that a composite of morphisms lies in the ideal
as soon as one of its two factors does. -/
structure MorphismIdeal (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- The morphisms `X ⟶ Y` belonging to the ideal, an additive subgroup of the hom group. -/
  hom (X Y : C) : AddSubgroup (X ⟶ Y)
  /-- Precomposing a member of the ideal with any morphism stays in the ideal. -/
  comp_mem_left {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z} : g ∈ hom Y Z → f ≫ g ∈ hom X Z
  /-- Postcomposing a member of the ideal with any morphism stays in the ideal. -/
  comp_mem_right {X Y Z : C} {f : X ⟶ Y} (g : Y ⟶ Z) : f ∈ hom X Y → f ≫ g ∈ hom X Z

namespace MorphismIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C]

theorem hom_injective :
    Function.Injective (hom : MorphismIdeal C → ∀ X Y : C, AddSubgroup (X ⟶ Y))
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- Two ideals with the same members are equal. -/
@[ext]
theorem ext {I J : MorphismIdeal C}
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ∈ I.hom X Y ↔ f ∈ J.hom X Y) : I = J :=
  hom_injective <| funext fun X ↦ funext fun Y ↦ AddSubgroup.ext (h (X := X) (Y := Y))

/-- Ideals are ordered by inclusion. -/
instance : PartialOrder (MorphismIdeal C) :=
  PartialOrder.lift hom hom_injective

theorem le_def {I J : MorphismIdeal C} :
    I ≤ J ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ∈ I.hom X Y → f ∈ J.hom X Y :=
  Iff.rfl

/-- The ideal of all morphisms. -/
instance : Top (MorphismIdeal C) where
  top :=
    { hom _ _ := ⊤
      comp_mem_left := fun _ _ _ ↦ AddSubgroup.mem_top _
      comp_mem_right := fun _ _ ↦ AddSubgroup.mem_top _ }

/-- The zero ideal. -/
instance : Bot (MorphismIdeal C) where
  bot :=
    { hom _ _ := ⊥
      comp_mem_left := fun _ _ h ↦ by simp [AddSubgroup.mem_bot.mp h]
      comp_mem_right := fun _ h ↦ by simp [AddSubgroup.mem_bot.mp h] }

@[simp]
theorem top_hom (X Y : C) : (⊤ : MorphismIdeal C).hom X Y = ⊤ :=
  (rfl)

@[simp]
theorem bot_hom (X Y : C) : (⊥ : MorphismIdeal C).hom X Y = ⊥ :=
  (rfl)

theorem mem_top {X Y : C} (f : X ⟶ Y) : f ∈ (⊤ : MorphismIdeal C).hom X Y := by
  simp

theorem mem_bot {X Y : C} {f : X ⟶ Y} : f ∈ (⊥ : MorphismIdeal C).hom X Y ↔ f = 0 := by
  rw [bot_hom, AddSubgroup.mem_bot]

instance : OrderTop (MorphismIdeal C) where
  le_top _ := le_def.mpr fun _ _ f _ ↦ mem_top f

instance : OrderBot (MorphismIdeal C) where
  bot_le _ := le_def.mpr fun _ _ _ hf ↦ by simp [mem_bot.mp hf]

/-- Over an `R`-linear category an ideal is automatically stable under the scalar action, since
`a • f = (a • 𝟙 X) ≫ f`. -/
theorem smul_mem {R : Type*} [Semiring R] [Linear R C] (I : MorphismIdeal C) (a : R) {X Y : C}
    {f : X ⟶ Y} (hf : f ∈ I.hom X Y) : a • f ∈ I.hom X Y := by
  simpa using I.comp_mem_left (a • 𝟙 X) hf

end MorphismIdeal

end TauCeti

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D]

/-- The **kernel** of an additive functor `F`: the ideal of morphisms that `F` sends to zero. -/
def kerIdeal (F : C ⥤ D) [F.Additive] : TauCeti.MorphismIdeal C where
  hom _ _ := F.mapAddHom.ker
  comp_mem_left := fun _ _ hg ↦ by
    rw [AddMonoidHom.mem_ker, coe_mapAddHom] at hg ⊢
    simp [hg]
  comp_mem_right := fun _ hf ↦ by
    rw [AddMonoidHom.mem_ker, coe_mapAddHom] at hf ⊢
    simp [hf]

@[simp]
theorem mem_kerIdeal_hom (F : C ⥤ D) [F.Additive] {X Y : C} {f : X ⟶ Y} :
    f ∈ F.kerIdeal.hom X Y ↔ F.map f = 0 := by
  simp [kerIdeal, AddMonoidHom.mem_ker]

end CategoryTheory.Functor

namespace TauCeti

namespace MorphismIdeal

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] (I : MorphismIdeal C)

/-! ### The congruence modulo an ideal -/

/-- **Congruence modulo `I`**: two parallel morphisms are related when their difference lies in
`I`. -/
def rel : HomRel C :=
  fun X Y f g ↦ f - g ∈ I.hom X Y

theorem rel_iff {X Y : C} {f g : X ⟶ Y} : I.rel f g ↔ f - g ∈ I.hom X Y :=
  Iff.rfl

instance : Congruence I.rel where
  equivalence :=
    { refl f := by simp [rel_iff]
      symm {f g} h := by
        rw [rel_iff, ← neg_sub]
        exact neg_mem h
      trans {f g h} h₁ h₂ := by
        rw [rel_iff, ← sub_add_sub_cancel f g h]
        exact add_mem h₁ h₂ }
  comp_left := by
    intro _ _ _ f _ _ h
    rw [rel_iff, ← Preadditive.comp_sub]
    exact I.comp_mem_left f h
  comp_right := by
    intro _ _ _ _ _ g h
    rw [rel_iff, ← Preadditive.sub_comp]
    exact I.comp_mem_right g h

theorem rel_add {X Y : C} {f₁ f₂ g₁ g₂ : X ⟶ Y} (hf : I.rel f₁ f₂) (hg : I.rel g₁ g₂) :
    I.rel (f₁ + g₁) (f₂ + g₂) := by
  rw [rel_iff, add_sub_add_comm]
  exact add_mem hf hg

/-! ### The quotient category -/

/-- The **quotient category** `C/I`: the objects of `C`, with morphisms taken modulo `I`. It is
Mathlib's quotient category by the congruence `I.rel`, whose API it inherits. -/
abbrev Quotient : Type u :=
  CategoryTheory.Quotient I.rel

/-- The quotient functor `C ⥤ C/I`. It is full and essentially surjective by
`CategoryTheory.Quotient.full_functor` and `CategoryTheory.Quotient.essSurj_functor`. -/
abbrev quotientFunctor : C ⥤ I.Quotient :=
  CategoryTheory.Quotient.functor I.rel

/-- The representative of the class of an object is the object itself. -/
@[simp]
theorem as_quotientFunctor_obj (X : C) : (I.quotientFunctor.obj X).as = X :=
  (rfl)

/-- Every object of the quotient category is the class of its representative. -/
theorem quotientFunctor_obj_as (X : I.Quotient) : I.quotientFunctor.obj X.as = X :=
  (rfl)

noncomputable instance : Preadditive I.Quotient :=
  CategoryTheory.Quotient.preadditive I.rel fun _ _ _ _ _ _ hf hg ↦ I.rel_add hf hg

instance : I.quotientFunctor.Additive where

theorem quotientFunctor_map_eq_iff {X Y : C} {f g : X ⟶ Y} :
    I.quotientFunctor.map f = I.quotientFunctor.map g ↔ f - g ∈ I.hom X Y :=
  CategoryTheory.Quotient.functor_map_eq_iff I.rel f g

/-- A morphism becomes zero in the quotient category exactly when it lies in the ideal. -/
@[simp]
theorem quotientFunctor_map_eq_zero_iff {X Y : C} {f : X ⟶ Y} :
    I.quotientFunctor.map f = 0 ↔ f ∈ I.hom X Y := by
  rw [← I.quotientFunctor.map_zero X Y, quotientFunctor_map_eq_iff, sub_zero]

/-- An object becomes zero in the quotient exactly when its identity belongs to the ideal. -/
@[simp]
theorem isZero_quotientFunctor_obj_iff (X : C) :
    IsZero (I.quotientFunctor.obj X) ↔ 𝟙 X ∈ I.hom X X := by
  rw [IsZero.iff_id_eq_zero, ← I.quotientFunctor.map_id,
    I.quotientFunctor_map_eq_zero_iff]

/-- The classes of `f` and `g` compose to the identity in the quotient exactly when `f ≫ g` differs
from the identity by a morphism of the ideal. -/
theorem quotientFunctor_map_comp_map_eq_id_iff {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} :
    I.quotientFunctor.map f ≫ I.quotientFunctor.map g = 𝟙 _ ↔ f ≫ g - 𝟙 X ∈ I.hom X X := by
  rw [← Functor.map_comp, ← I.quotientFunctor.map_id, quotientFunctor_map_eq_iff]

/-- A morphism is invertible in the quotient exactly when it has a two-sided inverse modulo
the ideal. The lift of the inverse need not be invertible in the original category. -/
theorem isIso_quotientFunctor_map_iff {X Y : C} (f : X ⟶ Y) :
    IsIso (I.quotientFunctor.map f) ↔
      ∃ g : Y ⟶ X, f ≫ g - 𝟙 X ∈ I.hom X X ∧ g ≫ f - 𝟙 Y ∈ I.hom Y Y := by
  -- Both conditions on `g` are the two inverse identities in the quotient category.
  simp_rw [← quotientFunctor_map_comp_map_eq_id_iff]
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := I.quotientFunctor.map_surjective (inv (I.quotientFunctor.map f))
    exact ⟨g, by simp [hg], by simp [hg]⟩
  · rintro ⟨g, hfg, hgf⟩
    exact ⟨⟨I.quotientFunctor.map g, hfg, hgf⟩⟩

/-- An ideal not containing the identity of `X` contains no split monomorphism out of `X`, in
particular no isomorphism out of `X`. -/
theorem not_isSplitMono_of_mem {X Y : C} (hX : 𝟙 X ∉ I.hom X X) {f : X ⟶ Y}
    (hf : f ∈ I.hom X Y) : ¬ IsSplitMono f :=
  fun _ ↦ hX (by simpa using I.comp_mem_right (retraction f) hf)

/-- Every ideal is the kernel of its quotient functor. -/
@[simp]
theorem kerIdeal_quotientFunctor : I.quotientFunctor.kerIdeal = I := by
  ext
  simp

/-- The hom group of the quotient category between the images of `X` and `Y` is the quotient
group `(X ⟶ Y) ⧸ I(X, Y)`. -/
noncomputable def homAddEquiv (X Y : C) :
    (X ⟶ Y) ⧸ I.hom X Y ≃+ (I.quotientFunctor.obj X ⟶ I.quotientFunctor.obj Y) :=
  QuotientAddGroup.liftEquiv (I.hom X Y) (φ := I.quotientFunctor.mapAddHom)
    I.quotientFunctor.map_surjective
    (AddSubgroup.ext fun _ ↦ by
      rw [AddMonoidHom.mem_ker, Functor.coe_mapAddHom, quotientFunctor_map_eq_zero_iff])

@[simp]
theorem homAddEquiv_mk {X Y : C} (f : X ⟶ Y) :
    I.homAddEquiv X Y (f : (X ⟶ Y) ⧸ I.hom X Y) = I.quotientFunctor.map f :=
  QuotientAddGroup.liftEquiv_coe _ _ _ f

end MorphismIdeal

end TauCeti

/-! ### The universal property -/

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D]

/-- Congruence modulo the kernel of `F` is Mathlib's relation `F.homRel` of having the same image
under `F`. -/
theorem rel_kerIdeal_iff (F : C ⥤ D) [F.Additive] {X Y : C} {f g : X ⟶ Y} :
    F.kerIdeal.rel f g ↔ F.homRel f g := by
  rw [TauCeti.MorphismIdeal.rel_iff, mem_kerIdeal_hom, F.map_sub, sub_eq_zero, homRel_iff]

end CategoryTheory.Functor

namespace TauCeti

namespace MorphismIdeal

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] (I : MorphismIdeal C)

section lift

variable {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- A functor killing `I` sends morphisms congruent modulo `I` to the same morphism. -/
theorem map_eq_of_rel (hF : I ≤ F.kerIdeal) {X Y : C} {f g : X ⟶ Y} (h : I.rel f g) :
    F.map f = F.map g := by
  rw [← sub_eq_zero, ← F.map_sub]
  exact (Functor.mem_kerIdeal_hom F).1 (le_def.1 hF _ h)

/-- The **factorization through the quotient category** of an additive functor killing `I`.
It restricts to `F` along the quotient functor by `CategoryTheory.Quotient.lift_spec`, and is the
unique such functor by `CategoryTheory.Quotient.lift_unique`. -/
abbrev lift (hF : I ≤ F.kerIdeal) : I.Quotient ⥤ D :=
  CategoryTheory.Quotient.lift I.rel F fun _ _ _ _ h ↦ I.map_eq_of_rel F hF h

instance (hF : I ≤ F.kerIdeal) : (I.lift F hF).Additive :=
  -- The lift restricts to the additive functor `F` along the full, essentially surjective
  -- quotient functor.
  have := Functor.additive_of_iso (CategoryTheory.Quotient.lift.isLift I.rel F _).symm
  Functor.additive_of_full_essSurj_comp I.quotientFunctor _

/-- **An additive functor factors through the quotient category exactly when it kills the
ideal.** -/
theorem exists_quotientFunctor_comp_eq_iff :
    (∃ G : I.Quotient ⥤ D, I.quotientFunctor ⋙ G = F) ↔ I ≤ F.kerIdeal := by
  refine ⟨?_, fun hF ↦ ⟨I.lift F hF, CategoryTheory.Quotient.lift_spec _ _ _⟩⟩
  rintro ⟨G, rfl⟩ X Y f hf
  rw [Functor.mem_kerIdeal_hom, Functor.comp_map, (quotientFunctor_map_eq_zero_iff I).2 hf,
    ← I.quotientFunctor.map_zero, ← Functor.comp_map, Functor.map_zero]

end lift

/-! ### Linear quotients -/

section Linear

variable (R : Type*) [Semiring R] [Linear R C]

theorem rel_smul (a : R) {X Y : C} {f g : X ⟶ Y} (h : I.rel f g) : I.rel (a • f) (a • g) := by
  rw [rel_iff, ← smul_sub]
  exact I.smul_mem a h

/-- Over an `R`-linear category, the quotient by any ideal is `R`-linear. -/
noncomputable instance : Linear R I.Quotient :=
  CategoryTheory.Quotient.linear R I.rel fun a _ _ _ _ h ↦ I.rel_smul R a h

instance : I.quotientFunctor.Linear R :=
  CategoryTheory.Quotient.linear_functor R I.rel fun a _ _ _ _ h ↦ I.rel_smul R a h

/-- The factorization of an `R`-linear functor through the quotient category is `R`-linear. -/
instance {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] {F : C ⥤ D} [F.Additive]
    [F.Linear R] (hF : I ≤ F.kerIdeal) : (I.lift F hF).Linear R :=
  have := Functor.linear_of_iso R (CategoryTheory.Quotient.lift.isLift I.rel F _).symm
  Functor.linear_of_full_essSurj_comp I.quotientFunctor _

end Linear

end MorphismIdeal

end TauCeti
