/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The conjugate of a linear category

Let `k` be a semiring, `γ : k ≃+* k` a ring automorphism and `C` a `k`-linear category. The
**conjugate** `TauCeti.CategoryTheory.Conjugate γ C` has the objects, morphisms, composition and
additive structure of `C`, and `a : k` acts on a morphism as `γ.symm a` acts in `C`. So the
identity on morphisms, `TauCeti.CategoryTheory.Conjugate.homEquiv`, carries `a • f` to `γ a • f`:
it is `γ`-semilinear (`TauCeti.CategoryTheory.Conjugate.homEquiv_smul`), and a scalar `a` read in
`C` is read as `γ a` in the conjugate.

The conjugate is the basic construction of the Galois conjugation of fusion categories: for an
automorphism `γ` of the field of scalars, the conjugate of a fusion category has the same fusion
rules, while its dimensions are read through `γ`. The Galois conjugates of the Fibonacci and
Yang–Lee categories are the standard example.

The conjugate is a type synonym of `C`, so that the two linear structures are never instances on
the same type. Objects pass between `C` and its conjugate by `TauCeti.CategoryTheory.Conjugate.of`
and `TauCeti.CategoryTheory.Conjugate.unof`, and `TauCeti.CategoryTheory.Conjugate.rec` reduces a
statement about an object of the conjugate to one about `of X`. For commutative `k`, the extension
of scalars `TauCeti.LinearScalarExtension` along `γ` describes the same category up to
equivalence, with morphisms `k ⊗[k] (X ⟶ Y)`; the conjugate keeps the morphisms of `C` themselves,
so that the monoidal, braided and rigid structures of `C` are its own.

The identity is an additive equivalence `TauCeti.CategoryTheory.Conjugate.equivalence` from `C` to
its conjugate, which is not linear in general. Conjugation is compatible with composition of
automorphisms: `TauCeti.CategoryTheory.Conjugate.reflEquivalence` and
`TauCeti.CategoryTheory.Conjugate.transEquivalence` are `k`-linear equivalences `C^id ≌ C` and
`(C^γ)^δ ≌ C^(δγ)`, the identity on objects and morphisms. It is also functorial: a functor `F`, a
natural transformation `α` and an equivalence `e` have conjugates `F.conjugate γ`, `α.conjugate γ`
and `e.conjugate γ`, with the same components, and the conjugate of a `k`-linear functor is
`k`-linear.

The monoidal, braided and rigid structures of the conjugate are in
`TauCeti/CategoryTheory/Linear/Conjugate/Monoidal.lean`.

## Main definitions

* `TauCeti.CategoryTheory.Conjugate γ C`: the conjugate category, with its `Preadditive`,
  `Abelian` and `Linear k` instances.
* `TauCeti.CategoryTheory.Conjugate.of`, `TauCeti.CategoryTheory.Conjugate.unof`: the passage of
  objects between `C` and its conjugate.
* `TauCeti.CategoryTheory.Conjugate.homEquiv`: the identity on morphisms, an equivalence that is
  additive and `γ`-semilinear.
* `TauCeti.CategoryTheory.Conjugate.homAddEquiv`: the same map, as an additive equivalence when
  `C` is preadditive.
* `TauCeti.CategoryTheory.Conjugate.equivalence`: the identity equivalence `C ≌ Conjugate γ C`.
* `TauCeti.CategoryTheory.Conjugate.reflEquivalence`,
  `TauCeti.CategoryTheory.Conjugate.transEquivalence`: the linear equivalences
  `Conjugate (RingEquiv.refl k) C ≌ C` and `Conjugate δ (Conjugate γ C) ≌ Conjugate (γ.trans δ) C`.
* `CategoryTheory.Functor.conjugate`, `CategoryTheory.NatTrans.conjugate`,
  `CategoryTheory.Equivalence.conjugate`: conjugation of functors, natural transformations and
  equivalences.

## References

* P. Etingof, D. Nikshych, V. Ostrik, *On fusion categories*, Ann. of Math. **162** (2005),
  Remarks 3.6 and 8.26.
-/

public section

open CategoryTheory

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace TauCeti.CategoryTheory

/-- The **conjugate** of a category `C` along a ring automorphism `γ` of the scalars: a type
synonym of `C`. When `C` is `k`-linear, `a : k` acts on the morphisms of the conjugate as
`γ.symm a` acts in `C` (`TauCeti.CategoryTheory.Conjugate.homEquiv_smul`). -/
-- The body is exposed: the structures of the conjugate are those of `C`, transported by
-- `inferInstanceAs`, and their characterizing lemmas hold by `rfl` in importing modules.
@[expose]
def Conjugate {k : Type w} [Semiring k] (_γ : k ≃+* k) (C : Type u₁) : Type u₁ := C

namespace Conjugate

variable {k : Type w} [Semiring k] (γ δ : k ≃+* k)

section Objects

variable (C : Type u₁)

/-- An object of `C`, as an object of the conjugate. -/
@[expose] def of (X : C) : Conjugate γ C := X

/-- An object of the conjugate, as an object of `C`. -/
@[expose] def unof (X : Conjugate γ C) : C := X

@[simp]
theorem unof_of (X : C) : unof γ C (of γ C X) = X := (rfl)

@[simp]
theorem of_unof (X : Conjugate γ C) : of γ C (unof γ C X) = X := (rfl)

/-- To prove a statement about every object of the conjugate, it suffices to prove it for the
objects `of γ C X`. -/
@[elab_as_elim]
protected def rec {motive : Conjugate γ C → Sort*} (of : ∀ X : C, motive (of γ C X))
    (X : Conjugate γ C) : motive X :=
  of (unof γ C X)

@[simp]
theorem rec_of {motive : Conjugate γ C → Sort*} (f : ∀ X : C, motive (of γ C X)) (X : C) :
    Conjugate.rec γ C f (of γ C X) = f X :=
  (rfl)

end Objects

section Category

variable (C : Type u₁) [Category.{v₁} C]

instance : Category.{v₁} (Conjugate γ C) := inferInstanceAs (Category.{v₁} C)

/-- The identity on morphisms, from `C` to its conjugate. When `C` is preadditive it is additive
(`TauCeti.CategoryTheory.Conjugate.homEquiv_add`), and when `C` is `k`-linear it is
`γ`-semilinear (`TauCeti.CategoryTheory.Conjugate.homEquiv_smul`). -/
def homEquiv (X Y : C) : (X ⟶ Y) ≃ (of γ C X ⟶ of γ C Y) := Equiv.refl (X ⟶ Y)

/-- The identity equivalence from `C` to its conjugate: the identity on objects and morphisms. It
is additive, and `γ`-semilinear on morphisms
(`TauCeti.CategoryTheory.Conjugate.equivalence_functor_map` and
`TauCeti.CategoryTheory.Conjugate.homEquiv_smul`), so in general not `k`-linear. -/
@[expose] def equivalence : C ≌ Conjugate γ C := CategoryTheory.Equivalence.refl (C := C)

@[simp]
theorem equivalence_functor_obj (X : C) : (equivalence γ C).functor.obj X = of γ C X := (rfl)

@[simp]
theorem equivalence_inverse_obj_of (X : C) : (equivalence γ C).inverse.obj (of γ C X) = X :=
  (rfl)

@[simp]
theorem equivalence_unitIso_hom_app (X : C) :
    (equivalence γ C).unitIso.hom.app X = 𝟙 X :=
  (rfl)

@[simp]
theorem equivalence_unitIso_inv_app (X : C) :
    (equivalence γ C).unitIso.inv.app X = 𝟙 X :=
  (rfl)

@[simp]
theorem equivalence_counitIso_hom_app (X : C) :
    (equivalence γ C).counitIso.hom.app (of γ C X) = 𝟙 (of γ C X) :=
  (rfl)

@[simp]
theorem equivalence_counitIso_inv_app (X : C) :
    (equivalence γ C).counitIso.inv.app (of γ C X) = 𝟙 (of γ C X) :=
  (rfl)

variable {C}

/-- The identity functor to the conjugate acts on morphisms by
`TauCeti.CategoryTheory.Conjugate.homEquiv`. -/
@[simp]
theorem equivalence_functor_map {X Y : C} (f : X ⟶ Y) :
    (equivalence γ C).functor.map f = homEquiv γ C X Y f :=
  (rfl)

/-- The identity functor from the conjugate acts on morphisms by the inverse of
`TauCeti.CategoryTheory.Conjugate.homEquiv`. -/
@[simp]
theorem equivalence_inverse_map {X Y : C} (f : of γ C X ⟶ of γ C Y) :
    (equivalence γ C).inverse.map f = (homEquiv γ C X Y).symm f :=
  (rfl)

@[simp]
theorem homEquiv_id (X : C) : homEquiv γ C X X (𝟙 X) = 𝟙 (of γ C X) := (rfl)

@[simp]
theorem homEquiv_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv γ C X Z (f ≫ g) = homEquiv γ C X Y f ≫ homEquiv γ C Y Z g :=
  (rfl)

@[simp]
theorem homEquiv_symm_id (X : C) : (homEquiv γ C X X).symm (𝟙 (of γ C X)) = 𝟙 X := (rfl)

@[simp]
theorem homEquiv_symm_comp {X Y Z : C} (f : of γ C X ⟶ of γ C Y) (g : of γ C Y ⟶ of γ C Z) :
    (homEquiv γ C X Z).symm (f ≫ g) = (homEquiv γ C X Y).symm f ≫ (homEquiv γ C Y Z).symm g :=
  (rfl)

end Category

section Preadditive

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C]

instance : Preadditive (Conjugate γ C) := inferInstanceAs (Preadditive C)

variable {C}

/-- The identity on morphisms to the conjugate is additive. -/
@[simp]
theorem homEquiv_add {X Y : C} (f g : X ⟶ Y) :
    homEquiv γ C X Y (f + g) = homEquiv γ C X Y f + homEquiv γ C X Y g :=
  (rfl)

/-- The identity on morphisms from the conjugate is additive. -/
@[simp]
theorem homEquiv_symm_add {X Y : C} (f g : of γ C X ⟶ of γ C Y) :
    (homEquiv γ C X Y).symm (f + g) = (homEquiv γ C X Y).symm f + (homEquiv γ C X Y).symm g :=
  (rfl)

variable (C) in
/-- The identity on morphisms to the conjugate, as an additive equivalence. -/
def homAddEquiv (X Y : C) : (X ⟶ Y) ≃+ (of γ C X ⟶ of γ C Y) :=
  { homEquiv γ C X Y with map_add' := homEquiv_add γ }

@[simp]
theorem coe_homAddEquiv (X Y : C) : ⇑(homAddEquiv γ C X Y) = homEquiv γ C X Y := (rfl)

@[simp]
theorem coe_homAddEquiv_symm (X Y : C) :
    ⇑(homAddEquiv γ C X Y).symm = (homEquiv γ C X Y).symm :=
  (rfl)

@[simp]
theorem homEquiv_zero (X Y : C) : homEquiv γ C X Y 0 = 0 := map_zero (homAddEquiv γ C X Y)

@[simp]
theorem homEquiv_symm_zero (X Y : C) : (homEquiv γ C X Y).symm 0 = 0 :=
  map_zero (homAddEquiv γ C X Y).symm

@[simp]
theorem homEquiv_neg {X Y : C} (f : X ⟶ Y) : homEquiv γ C X Y (-f) = -homEquiv γ C X Y f :=
  map_neg (homAddEquiv γ C X Y) f

@[simp]
theorem homEquiv_symm_neg {X Y : C} (f : of γ C X ⟶ of γ C Y) :
    (homEquiv γ C X Y).symm (-f) = -(homEquiv γ C X Y).symm f :=
  map_neg (homAddEquiv γ C X Y).symm f

@[simp]
theorem homEquiv_sub {X Y : C} (f g : X ⟶ Y) :
    homEquiv γ C X Y (f - g) = homEquiv γ C X Y f - homEquiv γ C X Y g :=
  map_sub (homAddEquiv γ C X Y) f g

@[simp]
theorem homEquiv_symm_sub {X Y : C} (f g : of γ C X ⟶ of γ C Y) :
    (homEquiv γ C X Y).symm (f - g) = (homEquiv γ C X Y).symm f - (homEquiv γ C X Y).symm g :=
  map_sub (homAddEquiv γ C X Y).symm f g

@[simp]
theorem homEquiv_sum {ι : Type*} (s : Finset ι) {X Y : C} (f : ι → (X ⟶ Y)) :
    homEquiv γ C X Y (∑ i ∈ s, f i) = ∑ i ∈ s, homEquiv γ C X Y (f i) :=
  map_sum (homAddEquiv γ C X Y) f s

@[simp]
theorem homEquiv_symm_sum {ι : Type*} (s : Finset ι) {X Y : C} (f : ι → (of γ C X ⟶ of γ C Y)) :
    (homEquiv γ C X Y).symm (∑ i ∈ s, f i) = ∑ i ∈ s, (homEquiv γ C X Y).symm (f i) :=
  map_sum (homAddEquiv γ C X Y).symm f s

instance : (equivalence γ C).functor.Additive where
  map_add := (rfl)

instance : (equivalence γ C).inverse.Additive where
  map_add := (rfl)

end Preadditive

section Abelian

variable (C : Type u₁) [Category.{v₁} C] [Abelian C]

instance : Abelian (Conjugate γ C) := inferInstanceAs (Abelian C)

end Abelian

section Linear

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- `a : k` acts on a morphism of the conjugate as `γ.symm a` acts in `C`. -/
instance instLinear : Linear k (Conjugate γ C) where
  homModule X Y := Module.compHom ((show C from X) ⟶ (show C from Y)) γ.symm.toRingHom
  smul_comp X Y Z r f g := Linear.smul_comp (C := C) X Y Z (γ.symm r) f g
  comp_smul X Y Z f r g := Linear.comp_smul (C := C) X Y Z f (γ.symm r) g

variable {C}

/-- Scalars act on the morphisms of the conjugate through `γ.symm`. -/
theorem smul_homEquiv {X Y : C} (a : k) (f : X ⟶ Y) :
    a • homEquiv γ C X Y f = homEquiv γ C X Y (γ.symm a • f) :=
  (rfl)

/-- The identity on morphisms is `γ`-semilinear: `a • f` in `C` is `γ a • f` in the conjugate.
This fixes the direction of conjugation. -/
@[simp]
theorem homEquiv_smul {X Y : C} (a : k) (f : X ⟶ Y) :
    homEquiv γ C X Y (a • f) = γ a • homEquiv γ C X Y f := by
  rw [smul_homEquiv, γ.symm_apply_apply]

/-- The inverse of the identity on morphisms is `γ.symm`-semilinear. -/
@[simp]
theorem homEquiv_symm_smul {X Y : C} (a : k) (f : of γ C X ⟶ of γ C Y) :
    (homEquiv γ C X Y).symm (a • f) = γ.symm a • (homEquiv γ C X Y).symm f :=
  (rfl)

end Linear

section Equivalences

variable (C : Type u₁) [Category.{v₁} C]

/-- The conjugate along the identity automorphism is `C`, by the identity on objects and
morphisms. It is `k`-linear when `C` is. -/
@[expose] def reflEquivalence : Conjugate (RingEquiv.refl k) C ≌ C :=
  CategoryTheory.Equivalence.refl (C := C)

/-- Conjugating along `γ` and then along `δ` is conjugating along `γ.trans δ`, the composite
`δ ∘ γ`, by the identity on objects and morphisms. It is `k`-linear when `C` is. -/
@[expose] def transEquivalence : Conjugate δ (Conjugate γ C) ≌ Conjugate (γ.trans δ) C :=
  CategoryTheory.Equivalence.refl (C := C)

@[simp]
theorem reflEquivalence_functor_obj (X : C) :
    (reflEquivalence C).functor.obj (of (RingEquiv.refl k) C X) = X :=
  (rfl)

@[simp]
theorem reflEquivalence_inverse_obj (X : C) :
    (reflEquivalence (k := k) C).inverse.obj X = of (RingEquiv.refl k) C X :=
  (rfl)

@[simp]
theorem transEquivalence_functor_obj (X : C) :
    (transEquivalence γ δ C).functor.obj (of δ (Conjugate γ C) (of γ C X)) = of (γ.trans δ) C X :=
  (rfl)

@[simp]
theorem transEquivalence_inverse_obj (X : C) :
    (transEquivalence γ δ C).inverse.obj (of (γ.trans δ) C X) = of δ (Conjugate γ C) (of γ C X) :=
  (rfl)

@[simp]
theorem reflEquivalence_functor_map {X Y : C} (f : X ⟶ Y) :
    (reflEquivalence C).functor.map (homEquiv (RingEquiv.refl k) C X Y f) = f :=
  (rfl)

@[simp]
theorem reflEquivalence_inverse_map {X Y : C} (f : X ⟶ Y) :
    (reflEquivalence (k := k) C).inverse.map f = homEquiv (RingEquiv.refl k) C X Y f :=
  (rfl)

@[simp]
theorem transEquivalence_functor_map {X Y : C} (f : X ⟶ Y) :
    (transEquivalence γ δ C).functor.map
        (homEquiv δ (Conjugate γ C) (of γ C X) (of γ C Y) (homEquiv γ C X Y f)) =
      homEquiv (γ.trans δ) C X Y f :=
  (rfl)

@[simp]
theorem transEquivalence_inverse_map {X Y : C} (f : X ⟶ Y) :
    (transEquivalence γ δ C).inverse.map (homEquiv (γ.trans δ) C X Y f) =
      homEquiv δ (Conjugate γ C) (of γ C X) (of γ C Y) (homEquiv γ C X Y f) :=
  (rfl)

@[simp]
theorem reflEquivalence_unitIso_hom_app (X : C) :
    (reflEquivalence C).unitIso.hom.app (of (RingEquiv.refl k) C X) =
      𝟙 (of (RingEquiv.refl k) C X) :=
  (rfl)

@[simp]
theorem reflEquivalence_unitIso_inv_app (X : C) :
    (reflEquivalence C).unitIso.inv.app (of (RingEquiv.refl k) C X) =
      𝟙 (of (RingEquiv.refl k) C X) :=
  (rfl)

@[simp]
theorem reflEquivalence_counitIso_hom_app (X : C) :
    (reflEquivalence (k := k) C).counitIso.hom.app X = 𝟙 X :=
  (rfl)

@[simp]
theorem reflEquivalence_counitIso_inv_app (X : C) :
    (reflEquivalence (k := k) C).counitIso.inv.app X = 𝟙 X :=
  (rfl)

@[simp]
theorem transEquivalence_unitIso_hom_app (X : C) :
    (transEquivalence γ δ C).unitIso.hom.app (of δ (Conjugate γ C) (of γ C X)) =
      𝟙 (of δ (Conjugate γ C) (of γ C X)) :=
  (rfl)

@[simp]
theorem transEquivalence_unitIso_inv_app (X : C) :
    (transEquivalence γ δ C).unitIso.inv.app (of δ (Conjugate γ C) (of γ C X)) =
      𝟙 (of δ (Conjugate γ C) (of γ C X)) :=
  (rfl)

@[simp]
theorem transEquivalence_counitIso_hom_app (X : C) :
    (transEquivalence γ δ C).counitIso.hom.app (of (γ.trans δ) C X) = 𝟙 (of (γ.trans δ) C X) :=
  (rfl)

@[simp]
theorem transEquivalence_counitIso_inv_app (X : C) :
    (transEquivalence γ δ C).counitIso.inv.app (of (γ.trans δ) C X) = 𝟙 (of (γ.trans δ) C X) :=
  (rfl)

section Additive

variable [Preadditive C]

instance : (reflEquivalence (k := k) C).functor.Additive where
  map_add := (rfl)

instance : (reflEquivalence (k := k) C).inverse.Additive where
  map_add := (rfl)

instance : (transEquivalence γ δ C).functor.Additive where
  map_add := (rfl)

instance : (transEquivalence γ δ C).inverse.Additive where
  map_add := (rfl)

end Additive

variable [Preadditive C] [Linear k C]

instance : (reflEquivalence (k := k) C).functor.Linear k where
  map_smul _ _ := (rfl)

instance : (reflEquivalence (k := k) C).inverse.Linear k where
  map_smul _ _ := (rfl)

instance : (transEquivalence γ δ C).functor.Linear k where
  map_smul _ _ := (rfl)

instance : (transEquivalence γ δ C).inverse.Linear k where
  map_smul _ _ := (rfl)

end Equivalences

end Conjugate

end TauCeti.CategoryTheory

namespace CategoryTheory

open TauCeti.CategoryTheory

variable {k : Type w} [Semiring k]
  {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]

namespace Functor

/-- The **conjugate** of a functor `F : C ⥤ D`, a functor between the conjugate categories with
the same action on objects and morphisms. It is `k`-linear when `F` is. -/
@[expose] def conjugate (F : C ⥤ D) (γ : k ≃+* k) : Conjugate γ C ⥤ Conjugate γ D := F

@[simp]
theorem conjugate_obj (F : C ⥤ D) (γ : k ≃+* k) (X : C) :
    (F.conjugate γ).obj (Conjugate.of γ C X) = Conjugate.of γ D (F.obj X) :=
  (rfl)

@[simp]
theorem conjugate_map (F : C ⥤ D) (γ : k ≃+* k) {X Y : C} (f : X ⟶ Y) :
    (F.conjugate γ).map (Conjugate.homEquiv γ C X Y f) =
      Conjugate.homEquiv γ D (F.obj X) (F.obj Y) (F.map f) :=
  (rfl)

variable (C) in
/-- Conjugation of functors preserves identities. -/
@[simp]
theorem conjugate_id (γ : k ≃+* k) : (𝟭 C).conjugate γ = 𝟭 (Conjugate γ C) := (rfl)

/-- Conjugation of functors preserves composition. -/
@[simp]
theorem conjugate_comp (F : C ⥤ D) (G : D ⥤ E) (γ : k ≃+* k) :
    (F ⋙ G).conjugate γ = F.conjugate γ ⋙ G.conjugate γ :=
  (rfl)

/-- The identity equivalences to the conjugates intertwine a functor and its conjugate. -/
theorem equivalence_functor_comp_conjugate (F : C ⥤ D) (γ : k ≃+* k) :
    (Conjugate.equivalence γ C).functor ⋙ F.conjugate γ =
      F ⋙ (Conjugate.equivalence γ D).functor :=
  (rfl)

instance [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] (γ : k ≃+* k) :
    (F.conjugate γ).Additive :=
  inferInstanceAs F.Additive

instance [Preadditive C] [Preadditive D] [CategoryTheory.Linear k C] [CategoryTheory.Linear k D]
    (F : C ⥤ D) [F.Linear k] (γ : k ≃+* k) :
    (F.conjugate γ).Linear k where
  map_smul f r := F.map_smul (γ.symm r) f

end Functor

namespace NatTrans

/-- The **conjugate** of a natural transformation `α : F ⟶ G`, with the same components, between
the conjugate functors. -/
@[expose] def conjugate {F G : C ⥤ D} (α : F ⟶ G) (γ : k ≃+* k) :
    F.conjugate γ ⟶ G.conjugate γ :=
  α

@[simp]
theorem conjugate_app {F G : C ⥤ D} (α : F ⟶ G) (γ : k ≃+* k) (X : C) :
    (conjugate α γ).app (Conjugate.of γ C X) =
      Conjugate.homEquiv γ D (F.obj X) (G.obj X) (α.app X) :=
  (rfl)

@[simp]
theorem conjugate_id (F : C ⥤ D) (γ : k ≃+* k) : conjugate (𝟙 F) γ = 𝟙 (F.conjugate γ) := (rfl)

@[simp]
theorem conjugate_comp {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) (γ : k ≃+* k) :
    conjugate (α ≫ β) γ = conjugate α γ ≫ conjugate β γ :=
  (rfl)

end NatTrans

variable (C D) in
/-- Conjugation of functors, as a functor between functor categories. -/
@[expose, simps]
def Functor.conjugateFunctor (γ : k ≃+* k) : (C ⥤ D) ⥤ (Conjugate γ C ⥤ Conjugate γ D) where
  obj F := F.conjugate γ
  map α := NatTrans.conjugate α γ

namespace Equivalence

/-- The **conjugate** of an equivalence `e : C ≌ D`: the conjugates of its functors, unit and
counit. It is `k`-linear when `e` is. -/
@[expose] def conjugate (e : C ≌ D) (γ : k ≃+* k) : Conjugate γ C ≌ Conjugate γ D where
  functor := e.functor.conjugate γ
  inverse := e.inverse.conjugate γ
  unitIso := (Functor.conjugateFunctor C C γ).mapIso e.unitIso
  counitIso := (Functor.conjugateFunctor D D γ).mapIso e.counitIso
  functor_unitIso_comp X := e.functor_unitIso_comp X

@[simp]
theorem conjugate_functor (e : C ≌ D) (γ : k ≃+* k) :
    (e.conjugate γ).functor = e.functor.conjugate γ :=
  (rfl)

@[simp]
theorem conjugate_inverse (e : C ≌ D) (γ : k ≃+* k) :
    (e.conjugate γ).inverse = e.inverse.conjugate γ :=
  (rfl)

@[simp]
theorem conjugate_unitIso (e : C ≌ D) (γ : k ≃+* k) :
    (e.conjugate γ).unitIso = (Functor.conjugateFunctor C C γ).mapIso e.unitIso :=
  (rfl)

@[simp]
theorem conjugate_counitIso (e : C ≌ D) (γ : k ≃+* k) :
    (e.conjugate γ).counitIso = (Functor.conjugateFunctor D D γ).mapIso e.counitIso :=
  (rfl)

section Additive

variable [Preadditive C] [Preadditive D]

instance (e : C ≌ D) [e.functor.Additive] (γ : k ≃+* k) : (e.conjugate γ).functor.Additive :=
  inferInstanceAs (e.functor.conjugate γ).Additive

instance (e : C ≌ D) [e.inverse.Additive] (γ : k ≃+* k) : (e.conjugate γ).inverse.Additive :=
  inferInstanceAs (e.inverse.conjugate γ).Additive

end Additive

section Linear

variable [Preadditive C] [Preadditive D] [CategoryTheory.Linear k C] [CategoryTheory.Linear k D]

instance (e : C ≌ D) [e.functor.Linear k] (γ : k ≃+* k) :
    (e.conjugate γ).functor.Linear k :=
  inferInstanceAs ((e.functor.conjugate γ).Linear k)

instance (e : C ≌ D) [e.inverse.Linear k] (γ : k ≃+* k) :
    (e.conjugate γ).inverse.Linear k :=
  inferInstanceAs ((e.inverse.conjugate γ).Linear k)

end Linear

end Equivalence

end CategoryTheory
