/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import TauCeti.RingTheory.DeltaRing.Basic

/-!
# The category of `δ`-rings

`TauCeti.DeltaRingCat p` is the category of `δ`-rings for `p`, with ring homomorphisms commuting
with `δ` (`TauCeti.DeltaRing.IsDeltaMap`) as morphisms, and its forgetful functor to `CommRingCat`.
This functor is faithful, and it reflects isomorphisms, since the inverse of a bijective `δ`-map is
a `δ`-map. It is not full: the same ring can carry several `δ`-structures.

## Main declarations

* `TauCeti.DeltaRingCat`: the category, with object constructor `of`.
* `TauCeti.DeltaRingCat.Hom.hom`, `TauCeti.DeltaRingCat.ofHom`: conversions between morphisms and
  ring homomorphisms commuting with `δ`.
* `TauCeti.DeltaRingCat.isoOfRingEquiv`: the isomorphism given by a ring isomorphism commuting
  with `δ`.
* The forgetful functor `forget₂ (DeltaRingCat p) CommRingCat`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Definition 2.1 and Remark 2.7.
* Mathlib's `Mathlib.Algebra.Category.Ring.Basic`, for the concrete-category construction.
-/

@[expose] public section

open CategoryTheory

universe u

namespace TauCeti

open DeltaRing

/-- The `δ`-maps from `A` to `B` are coerced to functions through their underlying ring
homomorphisms. -/
instance instFunLikeSubtypeIsDeltaMap {p : ℕ} {A B : Type*} [CommRing A] [DeltaRing p A]
    [CommRing B] [DeltaRing p B] : FunLike {f : A →+* B // IsDeltaMap p f} A B where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

instance instRingHomClassSubtypeIsDeltaMap {p : ℕ} {A B : Type*} [CommRing A] [DeltaRing p A]
    [CommRing B] [DeltaRing p B] : RingHomClass {f : A →+* B // IsDeltaMap p f} A B where
  map_mul f := map_mul f.val
  map_one f := map_one f.val
  map_add f := map_add f.val
  map_zero f := map_zero f.val

/-- The category of `δ`-rings for `p`. -/
structure DeltaRingCat (p : ℕ) : Type (u + 1) where
  /-- Construct a bundled `δ`-ring from its underlying type and instances. -/
  of ::
  /-- The underlying type. -/
  carrier : Type u
  /-- The ring structure. -/
  [commRing : CommRing carrier]
  /-- The `δ`-structure. -/
  [deltaRing : DeltaRing p carrier]

attribute [instance] DeltaRingCat.commRing DeltaRingCat.deltaRing

initialize_simps_projections DeltaRingCat (-commRing, -deltaRing)

namespace DeltaRingCat

variable {p : ℕ}

instance instCoeSort : CoeSort (DeltaRingCat.{u} p) (Type u) :=
  ⟨carrier⟩

attribute [coe] carrier

/-- A morphism of bundled `δ`-rings. -/
@[ext]
structure Hom (A B : DeltaRingCat.{u} p) where
  /-- The underlying `δ`-map. Use `Hom.hom` to access the ring homomorphism. -/
  hom' : {f : A →+* B // IsDeltaMap p f}

instance instCategory : Category (DeltaRingCat.{u} p) where
  Hom A B := Hom A B
  id A := ⟨⟨RingHom.id A, isDeltaMap_id p A⟩⟩
  comp f g := ⟨⟨g.hom'.val.comp f.hom'.val, g.hom'.property.comp f.hom'.property⟩⟩

instance instConcreteCategory : ConcreteCategory (DeltaRingCat.{u} p)
    (fun A B ↦ {f : A →+* B // IsDeltaMap p f}) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- The ring homomorphism underlying a morphism of `δ`-rings. -/
abbrev Hom.hom {A B : DeltaRingCat.{u} p} (f : A ⟶ B) : A →+* B :=
  (ConcreteCategory.hom f).val

/-- The ring homomorphism underlying a morphism of `δ`-rings is a `δ`-map. -/
theorem Hom.isDeltaMap {A B : DeltaRingCat.{u} p} (f : A ⟶ B) : IsDeltaMap p (Hom.hom f) :=
  (ConcreteCategory.hom f).property

section OfHom

variable {A B C : Type u} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B]
  [CommRing C] [DeltaRing p C]

/-- The morphism of bundled `δ`-rings given by a ring homomorphism commuting with `δ`. -/
abbrev ofHom (f : A →+* B) (hf : IsDeltaMap p f) : of (p := p) A ⟶ of B :=
  ConcreteCategory.ofHom (C := DeltaRingCat p) ⟨f, hf⟩

@[simp]
theorem hom_ofHom (f : A →+* B) (hf : IsDeltaMap p f) : Hom.hom (ofHom f hf) = f :=
  rfl

@[simp]
theorem ofHom_id : ofHom (RingHom.id A) (isDeltaMap_id p A) = 𝟙 (of A) :=
  rfl

@[simp]
theorem ofHom_comp (f : A →+* B) (g : B →+* C) (hf : IsDeltaMap p f) (hg : IsDeltaMap p g) :
    ofHom (g.comp f) (hg.comp hf) = ofHom f hf ≫ ofHom g hg :=
  rfl

end OfHom

variable {A B C : DeltaRingCat.{u} p}

@[simp]
theorem ofHom_hom (f : A ⟶ B) : ofHom (Hom.hom f) (Hom.isDeltaMap f) = f :=
  rfl

@[simp]
theorem hom_id : Hom.hom (𝟙 A) = RingHom.id A :=
  rfl

@[simp]
theorem hom_comp (f : A ⟶ B) (g : B ⟶ C) : Hom.hom (f ≫ g) = (Hom.hom g).comp (Hom.hom f) :=
  rfl

/-- Morphisms of `δ`-rings are equal if their underlying ring homomorphisms are. -/
@[ext]
theorem hom_ext {f g : A ⟶ B} (h : Hom.hom f = Hom.hom g) : f = g :=
  ConcreteCategory.hom_injective (Subtype.ext h)

/-- Morphisms of `δ`-rings commute with `δ`. -/
theorem hom_delta (f : A ⟶ B) (x : A) : Hom.hom f (delta p x) = delta p (Hom.hom f x) :=
  (Hom.isDeltaMap f).map_delta x

/-- The forgetful functor from `δ`-rings to commutative rings. -/
instance hasForgetToCommRingCat : HasForget₂ (DeltaRingCat.{u} p) CommRingCat.{u} where
  forget₂ :=
    { obj A := CommRingCat.of A
      map f := CommRingCat.ofHom (Hom.hom f) }

@[simp]
theorem forget₂_commRingCat_obj (A : DeltaRingCat.{u} p) :
    (forget₂ (DeltaRingCat p) CommRingCat).obj A = CommRingCat.of A :=
  rfl

@[simp]
theorem forget₂_commRingCat_map (f : A ⟶ B) :
    (forget₂ (DeltaRingCat p) CommRingCat).map f = CommRingCat.ofHom (Hom.hom f) :=
  rfl

/-- The isomorphism of bundled `δ`-rings given by a ring isomorphism commuting with `δ`. -/
@[simps]
def isoOfRingEquiv (e : A ≃+* B) (he : IsDeltaMap p (e : A →+* B)) : A ≅ B where
  hom := ofHom (e : A →+* B) he
  inv := ofHom (e.symm : B →+* A) <| (he.comp_iff_of_surjective e.surjective).1 <| by simp
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext x; simp

/-- A `δ`-map which is an isomorphism of rings is an isomorphism of `δ`-rings. -/
instance reflectsIsomorphisms_forget₂ :
    (forget₂ (DeltaRingCat.{u} p) CommRingCat.{u}).ReflectsIsomorphisms where
  reflects {A B} f _ := by
    let e := (asIso ((forget₂ (DeltaRingCat p) CommRingCat).map f)).commRingCatIsoToRingEquiv
    have he : (e : A →+* B) = Hom.hom f := RingHom.ext fun _ ↦ rfl
    have : (isoOfRingEquiv e (he ▸ Hom.isDeltaMap f)).hom = f := hom_ext he
    rw [← this]
    infer_instance

end DeltaRingCat

end TauCeti
