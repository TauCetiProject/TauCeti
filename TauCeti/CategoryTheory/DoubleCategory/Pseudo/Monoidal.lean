/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso

/-!
# Monoidal categories as one-object discrete pseudo double categories

A monoidal category `C` induces a pseudo double category `TauCeti.MonoidalDbl C` whose tight
category is `Discrete PUnit` (via a wrapper keeping the monoidal instance separate from the
terminal pseudo double category), whose loose arrows are the objects of `C`, whose cells are the
morphisms of `C`, and whose loose composition and coherence cells are given by the tensor product,
unitors, and associator of `C`.

Conversely, for any pseudo double category `D` whose tight category is one-object (`[Unique D]`),
Mathlib's `CategoryTheory.EndMonoidal` places a `MonoidalCategory` structure on the loose
endomorphisms of the unique object. Mutually inverse strict pseudofunctors identify:
* `LooseBicat (MonoidalDbl C)` with `CategoryTheory.MonoidalSingleObj C`,
* `EndMonoidal` of the unique object of `LooseBicat (MonoidalDbl C)` with `C` (as a monoidal
  equivalence), and
* `LooseBicat D` with `LooseBicat (MonoidalDbl (EndMonoidal (⟨default⟩ : LooseBicat D)))`.
When the tight category is also thin (`[Quiver.IsThin D]`), `looseEquivEndMonoidal` and
`cellEquivEndMonoidal` identify all loose arrows and all cells (with arbitrary tight frames)
of `D` with the objects and morphisms of `EndMonoidal`.

Finally, discreteness (thinness) of the tight category is essential: on the one-object category
`CategoryTheory.SingleObj M` of a monoid `M` with a non-identity element (such as `M = ℕ`),
`TauCeti.SingleObjFull M` and `TauCeti.SingleObjDiag M` have monoidally equivalent globular
hom-categories `EndMonoidal`, yet non-equivalent cell types over non-identity tight frames.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct MonoidalCategory

/-! ### From a monoidal category to a pseudo double category -/

/-- Wrap `Discrete PUnit` to carry the pseudo double category associated to a monoidal category
`C`. Loose arrows are objects of `C`, cells are morphisms of `C`, and loose composition is the
tensor product. -/
@[ext]
structure MonoidalDbl (C : Type w) where
  /-- The underlying object in `Discrete PUnit`. -/
  as : Discrete PUnit.{u + 1}

namespace MonoidalDbl

/-- The unique object of `MonoidalDbl C`. -/
@[expose]
def star (C : Type w) : MonoidalDbl.{u} C :=
  ⟨⟨PUnit.unit⟩⟩

instance (C : Type w) : Unique (MonoidalDbl.{u} C) where
  default := star C
  uniq := by rintro ⟨⟨⟨⟩⟩⟩; rfl

instance (C : Type w) : Category.{u} (MonoidalDbl.{u} C) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp f g := f ≫ g

instance (C : Type w) : Quiver.IsThin (MonoidalDbl.{u} C) :=
  fun a b ↦ inferInstanceAs (Subsingleton (a.as ⟶ b.as))

/-- The tight category of `MonoidalDbl C` is equivalent to `Discrete PUnit`. -/
@[expose]
def tightEquivalence (C : Type w) : MonoidalDbl.{u} C ≌ Discrete PUnit.{u + 1} where
  functor :=
    { obj := MonoidalDbl.as
      map f := f }
  inverse :=
    { obj := MonoidalDbl.mk
      map f := f }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

section PseudoDoubleCategory

variable {C : Type w} [Category.{x} C] [MonoidalCategory C]

instance instPseudoDoubleCategoryStruct :
    PseudoDoubleCategoryStruct.{u, u, w, x} (MonoidalDbl.{u} C) where
  Loose _ _ := C
  Cell m n _ _ := m ⟶ n
  looseId _ := 𝟙_ C
  looseComp m n := m ⊗ n
  cellId m := 𝟙 m
  vcomp α β _ _ := α ≫ β
  unitCell _ := 𝟙 (𝟙_ C)
  hcomp α β := α ⊗ₘ β
  leftUnitor m := (λ_ m).hom
  leftUnitorInv m := (λ_ m).inv
  rightUnitor m := (ρ_ m).hom
  rightUnitorInv m := (ρ_ m).inv
  associator m n p := (α_ m n p).hom
  associatorInv m n p := (α_ m n p).inv

instance instPseudoDoubleCategory : PseudoDoubleCategory.{u, u, w, x} (MonoidalDbl.{u} C) where
  id_vcomp α := Category.id_comp α
  vcomp_id α := Category.comp_id α
  vcomp_assoc α β γ _ _ _ _ _ _ _ _ := Category.assoc α β γ
  unitCell_id _ := rfl
  unitCell_comp _ _ _ := Category.id_comp (𝟙 (𝟙_ C))
  hcomp_cellId m m' := MonoidalCategory.id_tensorHom_id m m'
  interchange α α' β β' _ _ _ := (MonoidalCategory.tensorHom_comp_tensorHom α β α' β').symm
  leftUnitor_vcomp_inv m := (λ_ m).hom_inv_id
  leftUnitorInv_vcomp m := (λ_ m).inv_hom_id
  rightUnitor_vcomp_inv m := (ρ_ m).hom_inv_id
  rightUnitorInv_vcomp m := (ρ_ m).inv_hom_id
  associator_vcomp_inv m n p := (α_ m n p).hom_inv_id
  associatorInv_vcomp m n p := (α_ m n p).inv_hom_id
  leftUnitor_naturality {a b c d m n f g} α :=
    (congrArg (· ≫ (λ_ (n : C)).hom)
      (MonoidalCategory.id_tensorHom (𝟙_ C) (α : (m : C) ⟶ n))).trans
      (MonoidalCategory.leftUnitor_naturality (α : (m : C) ⟶ n))
  rightUnitor_naturality {a b c d m n f g} α :=
    (congrArg (· ≫ (ρ_ (n : C)).hom)
      (MonoidalCategory.tensorHom_id (α : (m : C) ⟶ n) (𝟙_ C))).trans
      (MonoidalCategory.rightUnitor_naturality (α : (m : C) ⟶ n))
  associator_naturality α β γ := by
    dsimp [hcomp, vcomp, associator]
    exact MonoidalCategory.associator_naturality α β γ
  pentagon m n p q := by
    dsimp [hcomp, vcomp, cellId, associator, looseComp]
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Category.assoc]
    exact MonoidalCategory.pentagon (m : C) n p q
  triangle m n := by
    dsimp [hcomp, vcomp, cellId, associator, leftUnitor, rightUnitor, looseId]
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact MonoidalCategory.triangle (m : C) n

@[simp]
theorem looseId_def (a : MonoidalDbl.{u} C) : looseId a = 𝟙_ C :=
  (rfl)

@[simp]
theorem looseComp_def {a b c : MonoidalDbl.{u} C} (m : Loose a b) (n : Loose b c) :
    m ⊙ n = (m : C) ⊗ (n : C) :=
  (rfl)

@[simp]
theorem cellId_def {a b : MonoidalDbl.{u} C} (m : Loose a b) : cellId m = 𝟙 (m : C) :=
  (rfl)

@[simp]
theorem vcomp_def {a b c d e e' : MonoidalDbl.{u} C}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    vcomp α β hf hg = (α : (m : C) ⟶ n) ≫ (β : (n : C) ⟶ p) :=
  (rfl)

@[simp]
theorem unitCell_def {a c : MonoidalDbl.{u} C} (f : a ⟶ c) : unitCell f = 𝟙 (𝟙_ C) :=
  (rfl)

@[simp]
theorem hcomp_def {a b c a' b' c' : MonoidalDbl.{u} C}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} (α : Cell m n f g) (β : Cell m' n' g h) :
    hcomp α β = (α : (m : C) ⟶ n) ⊗ₘ (β : (m' : C) ⟶ n') :=
  (rfl)

@[simp]
theorem leftUnitor_def {a b : MonoidalDbl.{u} C} (m : Loose a b) :
    leftUnitor m = (λ_ (m : C)).hom :=
  (rfl)

@[simp]
theorem leftUnitorInv_def {a b : MonoidalDbl.{u} C} (m : Loose a b) :
    leftUnitorInv m = (λ_ (m : C)).inv :=
  (rfl)

@[simp]
theorem rightUnitor_def {a b : MonoidalDbl.{u} C} (m : Loose a b) :
    rightUnitor m = (ρ_ (m : C)).hom :=
  (rfl)

@[simp]
theorem rightUnitorInv_def {a b : MonoidalDbl.{u} C} (m : Loose a b) :
    rightUnitorInv m = (ρ_ (m : C)).inv :=
  (rfl)

@[simp]
theorem associator_def {a b c d : MonoidalDbl.{u} C}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    associator m n p = (α_ (m : C) (n : C) (p : C)).hom :=
  (rfl)

@[simp]
theorem associatorInv_def {a b c d : MonoidalDbl.{u} C}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    associatorInv m n p = (α_ (m : C) (n : C) (p : C)).inv :=
  (rfl)

end PseudoDoubleCategory

/-! ### Loose bicategory comparison with `MonoidalSingleObj` -/

section SingleObjComparison

variable (C : Type w) [Category.{x} C] [MonoidalCategory C]

/-- The strict pseudofunctor from `LooseBicat (MonoidalDbl C)` to Mathlib's
`MonoidalSingleObj C`. -/
@[expose]
def toMonoidalSingleObj :
    StrictPseudofunctor (LooseBicat (MonoidalDbl.{u} C)) (MonoidalSingleObj C) :=
  StrictPseudofunctor.mk' {
    obj _ := MonoidalSingleObj.star C
    map m := m
    map₂ α := α
    map₂_id {a b} m := LooseHom.id_def (a := a.obj) (b := b.obj) m
    map₂_comp {a b} {m n p} α β := LooseHom.comp_def (a := a.obj) (b := b.obj) α β
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left {a b c} m {n n'} α := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
        LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def]
      exact MonoidalCategory.id_tensorHom (C := C) m α
    map₂_whisker_right {a b c} {m m'} α n := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
        LooseBicat.whiskerRight_def, Globular.whiskerRight_def]
      exact MonoidalCategory.tensorHom_id (C := C) α n
    map₂_left_unitor {a b} m := by
      simp only [eqToHom_refl, Category.id_comp, LooseBicat.leftUnitor_hom]; rfl
    map₂_right_unitor {a b} m := by
      simp only [eqToHom_refl, Category.id_comp, LooseBicat.rightUnitor_hom]; rfl
    map₂_associator {a b c d} m n p := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
        LooseBicat.associator_hom]; rfl }

/-- The inverse strict pseudofunctor from `MonoidalSingleObj C` to
`LooseBicat (MonoidalDbl C)`. -/
@[expose]
def ofMonoidalSingleObj :
    StrictPseudofunctor (MonoidalSingleObj C) (LooseBicat (MonoidalDbl.{u} C)) :=
  StrictPseudofunctor.mk' {
    obj _ := ⟨star C⟩
    map m := m
    map₂ α := α
    map₂_id _ := (LooseHom.id_def (a := star C) (b := star C) _).symm
    map₂_comp {a b} {m n p} α β := (LooseHom.comp_def (a := star C) (b := star C) α β).symm
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left {a b c} m {n n'} α := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
        LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def]
      exact (MonoidalCategory.id_tensorHom m α).symm
    map₂_whisker_right {a b c} {m m'} α n := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
        LooseBicat.whiskerRight_def, Globular.whiskerRight_def]
      exact (MonoidalCategory.tensorHom_id α n).symm
    map₂_left_unitor {a b} m := by
      simp only [eqToHom_refl, Category.id_comp, LooseBicat.leftUnitor_hom]; rfl
    map₂_right_unitor {a b} m := by
      simp only [eqToHom_refl, Category.id_comp, LooseBicat.rightUnitor_hom]; rfl
    map₂_associator {a b c d} m n p := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
        LooseBicat.associator_hom]; rfl }

@[simp]
theorem toMonoidalSingleObj_obj (a : LooseBicat (MonoidalDbl.{u} C)) :
    (toMonoidalSingleObj.{u} C).obj a = MonoidalSingleObj.star C :=
  (rfl)

@[simp]
theorem toMonoidalSingleObj_map {a b : LooseBicat (MonoidalDbl.{u} C)} (m : a ⟶ b) :
    (toMonoidalSingleObj.{u} C).map m = m :=
  (rfl)

@[simp]
theorem toMonoidalSingleObj_map₂ {a b : LooseBicat (MonoidalDbl.{u} C)}
    {m n : a ⟶ b} (α : m ⟶ n) :
    (toMonoidalSingleObj.{u} C).map₂ α = α :=
  (rfl)

@[simp]
theorem ofMonoidalSingleObj_obj (a : MonoidalSingleObj C) :
    (ofMonoidalSingleObj.{u} C).obj a = ⟨star C⟩ :=
  (rfl)

@[simp]
theorem ofMonoidalSingleObj_map {a b : MonoidalSingleObj C} (m : a ⟶ b) :
    (ofMonoidalSingleObj.{u} C).map m = m :=
  (rfl)

@[simp]
theorem ofMonoidalSingleObj_map₂ {a b : MonoidalSingleObj C} {m n : a ⟶ b} (α : m ⟶ n) :
    (ofMonoidalSingleObj.{u} C).map₂ α = α :=
  (rfl)

@[simp]
theorem toMonoidalSingleObj_comp_ofMonoidalSingleObj :
    (toMonoidalSingleObj.{u} C).comp (ofMonoidalSingleObj.{u} C) = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun a ↦ congrArg LooseBicat.mk (Unique.eq_default a.obj).symm)
    (fun _ ↦ .rfl) (fun _ ↦ by simp; rfl)

@[simp]
theorem ofMonoidalSingleObj_comp_toMonoidalSingleObj :
    (ofMonoidalSingleObj.{u} C).comp (toMonoidalSingleObj.{u} C) = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ .rfl) (fun _ ↦ by simp; rfl)

/-- The monoidal functor from the endomorphism monoidal category of the unique object of
`LooseBicat (MonoidalDbl C)` back to `C`. -/
@[expose]
def endMonoidalFunctor :
    EndMonoidal (⟨star C⟩ : LooseBicat (MonoidalDbl.{u} C)) ⥤ C where
  obj X := X
  map f := f
  map_id X := LooseHom.id_def (a := star C) (b := star C) X
  map_comp f g := LooseHom.comp_def (a := star C) (b := star C) f g

instance : (endMonoidalFunctor.{u} C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f X' ↦ by
        simp [endMonoidalFunctor, LooseBicat.whiskerRight_def, Globular.whiskerRight_def,
          MonoidalCategory.tensorHom_id]
      μIso_hom_natural_right := fun X' f ↦ by
        simp [endMonoidalFunctor, LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def,
          MonoidalCategory.id_tensorHom]
      associativity := fun X Y Z ↦ by
        simp [endMonoidalFunctor, LooseBicat.associator_hom]
      left_unitality := fun X ↦ by
        simp [endMonoidalFunctor, LooseBicat.leftUnitor_hom]
      right_unitality := fun X ↦ by
        simp [endMonoidalFunctor, LooseBicat.rightUnitor_hom] }

/-- The equivalence of categories identifying `EndMonoidal` of the unique object of
`LooseBicat (MonoidalDbl C)` with `C`. -/
@[expose]
def endMonoidalEquivalence :
    EndMonoidal (⟨star C⟩ : LooseBicat (MonoidalDbl.{u} C)) ≌ C where
  functor := endMonoidalFunctor.{u} C
  inverse :=
    { obj X := X
      map f := f
      map_id X := (LooseHom.id_def (a := star C) (b := star C) X).symm
      map_comp f g := (LooseHom.comp_def (a := star C) (b := star C) f g).symm }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    simp [endMonoidalFunctor, LooseHom.id_def (a := star C) (b := star C) (X : C)]

end SingleObjComparison

end MonoidalDbl

/-! ### From a one-object thin pseudo double category to a monoidal category -/

section Converse

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [Unique D]

section EndMonoidalAPI

theorem endMonoidal_tensorUnit :
    (𝟙_ (EndMonoidal (⟨default⟩ : LooseBicat D))) = looseId (default : D) :=
  (rfl)

theorem endMonoidal_tensorObj (m n : EndMonoidal (⟨default⟩ : LooseBicat D)) :
    m ⊗ n = m ⊙ n :=
  (rfl)

theorem endMonoidal_tensorHom {m₁ m₂ n₁ n₂ : EndMonoidal (⟨default⟩ : LooseBicat D)}
    (α : m₁ ⟶ m₂) (β : n₁ ⟶ n₂) :
    α ⊗ₘ β = hcomp α β :=
  (MonoidalCategory.tensorHom_def α β).trans
    (Globular.hcomp_eq_whiskerRight_comp_whiskerLeft α β).symm

theorem endMonoidal_leftUnitor_hom (m : EndMonoidal (⟨default⟩ : LooseBicat D)) :
    (λ_ m).hom = leftUnitor m :=
  LooseBicat.leftUnitor_hom m

theorem endMonoidal_leftUnitor_inv (m : EndMonoidal (⟨default⟩ : LooseBicat D)) :
    (λ_ m).inv = leftUnitorInv m :=
  LooseBicat.leftUnitor_inv m

theorem endMonoidal_rightUnitor_hom (m : EndMonoidal (⟨default⟩ : LooseBicat D)) :
    (ρ_ m).hom = rightUnitor m :=
  LooseBicat.rightUnitor_hom m

theorem endMonoidal_rightUnitor_inv (m : EndMonoidal (⟨default⟩ : LooseBicat D)) :
    (ρ_ m).inv = rightUnitorInv m :=
  LooseBicat.rightUnitor_inv m

theorem endMonoidal_associator_hom (m n p : EndMonoidal (⟨default⟩ : LooseBicat D)) :
    (α_ m n p).hom = associator m n p :=
  LooseBicat.associator_hom m n p

theorem endMonoidal_associator_inv (m n p : EndMonoidal (⟨default⟩ : LooseBicat D)) :
    (α_ m n p).inv = associatorInv m n p :=
  LooseBicat.associator_inv m n p

end EndMonoidalAPI

section TransportEquiv

/-- Identify loose arrows between any two objects of a one-object pseudo double category `D`
with objects of `EndMonoidal (⟨default⟩ : LooseBicat D)`. -/
@[expose]
def looseEquivEndMonoidal (a b : D) : Loose a b ≃ EndMonoidal (⟨default⟩ : LooseBicat D) where
  toFun m := by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    exact m
  invFun m := by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    exact m
  left_inv m := by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    rfl
  right_inv m := by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    rfl

@[simp]
theorem looseEquivEndMonoidal_default (m : Loose (default : D) default) :
    looseEquivEndMonoidal (default : D) default m = m := by
  dsimp [looseEquivEndMonoidal]

@[simp]
theorem looseEquivEndMonoidal_looseId (a : D) :
    looseEquivEndMonoidal a a (looseId a) = 𝟙_ (EndMonoidal (⟨default⟩ : LooseBicat D)) := by
  obtain rfl := Unique.eq_default a
  simp only [looseEquivEndMonoidal_default, endMonoidal_tensorUnit]

@[simp]
theorem looseEquivEndMonoidal_looseComp {a b c : D} (m : Loose a b) (n : Loose b c) :
    looseEquivEndMonoidal a c (m ⊙ n) =
      looseEquivEndMonoidal a b m ⊗ looseEquivEndMonoidal b c n := by
  obtain rfl := Unique.eq_default a
  obtain rfl := Unique.eq_default b
  obtain rfl := Unique.eq_default c
  simp only [looseEquivEndMonoidal_default, endMonoidal_tensorObj]

private theorem eqToHom_comp_eqToHom_of_heq {C : Type*} [Category C]
    {X X' Y Y' : C} {h₁ : X = X'} {h₂ : Y' = Y} {f : X' ⟶ Y'} {g : X ⟶ Y}
    (h : HEq f g) :
    eqToHom h₁ ≫ f ≫ eqToHom h₂ = g := by
  subst h₁ h₂
  simpa using eq_of_heq h

private theorem eqToHom_comp_of_heq {C : Type*} [Category C]
    {X X' Y : C} {h₁ : X = X'} {f : X' ⟶ Y} {g : X ⟶ Y}
    (h : HEq f g) :
    eqToHom h₁ ≫ f = g := by
  subst h₁
  simpa using eq_of_heq h

/-- Identify globular cells between any two objects of a one-object pseudo double category `D`
with morphisms in `EndMonoidal (⟨default⟩ : LooseBicat D)`. -/
@[expose]
def globularEquivEndMonoidal {a b : D} (m n : Loose a b) :
    Globular m n ≃ (looseEquivEndMonoidal a b m ⟶ looseEquivEndMonoidal a b n) where
  toFun α := by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    exact α
  invFun α := by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    exact α
  left_inv α := by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    rfl
  right_inv α := by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    rfl

@[simp]
theorem globularEquivEndMonoidal_default {m n : Loose (default : D) default}
    (α : Globular m n) :
    globularEquivEndMonoidal m n α = α :=
  rfl

/-- Compatibility of `globularEquivEndMonoidal` with left whiskering. -/
theorem globularEquivEndMonoidal_whiskerLeft {a b c : LooseBicat D}
    (m : a ⟶ b) {n n' : b ⟶ c} (α : n ⟶ n') :
    globularEquivEndMonoidal (m ≫ n) (m ≫ n') (Bicategory.whiskerLeft m α) =
      @eqToHom ((⟨MonoidalDbl.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
          LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))) ⟶
          ⟨MonoidalDbl.star _⟩) _ _ _
          (by rw [LooseBicat.comp_def]; exact looseEquivEndMonoidal_looseComp m n) ≫
        Bicategory.whiskerLeft
          (a := (⟨MonoidalDbl.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
            LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
          (b := ⟨MonoidalDbl.star _⟩) (c := ⟨MonoidalDbl.star _⟩)
          (looseEquivEndMonoidal a.obj b.obj m) (globularEquivEndMonoidal n n' α) ≫
          @eqToHom ((⟨MonoidalDbl.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
              LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))) ⟶
              ⟨MonoidalDbl.star _⟩) _ _ _
            (by rw [LooseBicat.comp_def]; exact (looseEquivEndMonoidal_looseComp m n').symm) := by
  obtain ⟨xa⟩ := a; obtain ⟨xb⟩ := b; obtain ⟨xc⟩ := c
  obtain rfl := Unique.eq_default xa
  obtain rfl := Unique.eq_default xb
  obtain rfl := Unique.eq_default xc
  symm
  refine eqToHom_comp_eqToHom_of_heq (heq_of_eq ?_)
  simp only [globularEquivEndMonoidal_default,
    LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def]
  exact (LooseBicat.whiskerLeft_def
      (a := (⟨MonoidalDbl.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
        LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
      (b := ⟨MonoidalDbl.star _⟩) (c := ⟨MonoidalDbl.star _⟩) m α).trans
    ((Globular.whiskerLeft_def _ _).trans
      ((MonoidalDbl.hcomp_def.{u, w, x} (C := EndMonoidal (⟨default⟩ : LooseBicat D)) _ _).trans
        ((congrArg (· ⊗ₘ α)
            (MonoidalDbl.cellId_def.{u, w, x}
              (C := EndMonoidal (⟨default⟩ : LooseBicat D)) m)).trans
          ((endMonoidal_tensorHom _ _).trans
            (congrArg (fun x ↦ hcomp x α)
              (LooseHom.id_def (a := (default : D)) (b := default) m))))))

/-- Compatibility of `globularEquivEndMonoidal` with right whiskering. -/
theorem globularEquivEndMonoidal_whiskerRight {a b c : LooseBicat D}
    {m m' : a ⟶ b} (α : m ⟶ m') (n : b ⟶ c) :
    globularEquivEndMonoidal (m ≫ n) (m' ≫ n) (Bicategory.whiskerRight α n) =
      @eqToHom ((⟨MonoidalDbl.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
          LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))) ⟶
          ⟨MonoidalDbl.star _⟩) _ _ _
          (by rw [LooseBicat.comp_def]; exact looseEquivEndMonoidal_looseComp m n) ≫
        Bicategory.whiskerRight
          (a := (⟨MonoidalDbl.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
            LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
          (b := ⟨MonoidalDbl.star _⟩) (c := ⟨MonoidalDbl.star _⟩)
          (globularEquivEndMonoidal m m' α) (looseEquivEndMonoidal b.obj c.obj n) ≫
          @eqToHom ((⟨MonoidalDbl.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
              LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))) ⟶
              ⟨MonoidalDbl.star _⟩) _ _ _
            (by rw [LooseBicat.comp_def]; exact (looseEquivEndMonoidal_looseComp m' n).symm) := by
  obtain ⟨xa⟩ := a; obtain ⟨xb⟩ := b; obtain ⟨xc⟩ := c
  obtain rfl := Unique.eq_default xa
  obtain rfl := Unique.eq_default xb
  obtain rfl := Unique.eq_default xc
  symm
  refine eqToHom_comp_eqToHom_of_heq (heq_of_eq ?_)
  simp only [globularEquivEndMonoidal_default,
    LooseBicat.whiskerRight_def, Globular.whiskerRight_def]
  exact (LooseBicat.whiskerRight_def
      (a := (⟨MonoidalDbl.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
        LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
      (b := ⟨MonoidalDbl.star _⟩) (c := ⟨MonoidalDbl.star _⟩) α n).trans
    ((Globular.whiskerRight_def _ _).trans
      ((MonoidalDbl.hcomp_def.{u, w, x} (C := EndMonoidal (⟨default⟩ : LooseBicat D)) _ _).trans
        ((congrArg (α ⊗ₘ ·)
            (MonoidalDbl.cellId_def.{u, w, x}
              (C := EndMonoidal (⟨default⟩ : LooseBicat D)) n)).trans
          ((endMonoidal_tensorHom _ _).trans
            (congrArg (fun x ↦ hcomp α x)
              (LooseHom.id_def (a := (default : D)) (b := default) n))))))

/-- Compatibility of `globularEquivEndMonoidal` with the left unitor. -/
theorem globularEquivEndMonoidal_leftUnitor {a b : LooseBicat D} (m : a ⟶ b) :
    globularEquivEndMonoidal (𝟙 a ≫ m) m (Bicategory.leftUnitor m).hom =
      eqToHom (by rw [LooseBicat.comp_def, LooseBicat.id_def,
          looseEquivEndMonoidal_looseComp, looseEquivEndMonoidal_looseId]; rfl) ≫
        (Bicategory.leftUnitor
          (a := (⟨MonoidalDbl.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
            LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
          (b := ⟨MonoidalDbl.star _⟩) (looseEquivEndMonoidal a.obj b.obj m)).hom := by
  obtain ⟨xa⟩ := a; obtain ⟨xb⟩ := b
  obtain rfl := Unique.eq_default xa
  obtain rfl := Unique.eq_default xb
  symm
  refine eqToHom_comp_of_heq (heq_of_eq ?_)
  simp only [globularEquivEndMonoidal_default, LooseBicat.leftUnitor_hom]
  exact (MonoidalDbl.leftUnitor_def.{u, w, x} (C := EndMonoidal (⟨default⟩ : LooseBicat D))
    (looseEquivEndMonoidal default default m)).trans (endMonoidal_leftUnitor_hom m)

/-- Compatibility of `globularEquivEndMonoidal` with the right unitor. -/
theorem globularEquivEndMonoidal_rightUnitor {a b : LooseBicat D} (m : a ⟶ b) :
    globularEquivEndMonoidal (m ≫ 𝟙 b) m (Bicategory.rightUnitor m).hom =
      eqToHom (by rw [LooseBicat.comp_def, LooseBicat.id_def,
          looseEquivEndMonoidal_looseComp, looseEquivEndMonoidal_looseId]; rfl) ≫
        (Bicategory.rightUnitor
          (a := (⟨MonoidalDbl.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
            LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
          (b := ⟨MonoidalDbl.star _⟩) (looseEquivEndMonoidal a.obj b.obj m)).hom := by
  obtain ⟨xa⟩ := a; obtain ⟨xb⟩ := b
  obtain rfl := Unique.eq_default xa
  obtain rfl := Unique.eq_default xb
  symm
  refine eqToHom_comp_of_heq (heq_of_eq ?_)
  simp only [globularEquivEndMonoidal_default, LooseBicat.rightUnitor_hom]
  exact (MonoidalDbl.rightUnitor_def.{u, w, x} (C := EndMonoidal (⟨default⟩ : LooseBicat D))
    (looseEquivEndMonoidal default default m)).trans (endMonoidal_rightUnitor_hom m)

/-- Compatibility of `globularEquivEndMonoidal` with the associator. -/
theorem globularEquivEndMonoidal_associator {a b c d : LooseBicat D}
    (m : a ⟶ b) (n : b ⟶ c) (p : c ⟶ d) :
    globularEquivEndMonoidal ((m ≫ n) ≫ p) (m ≫ n ≫ p)
        (Bicategory.associator m n p).hom =
      eqToHom (by simp only [LooseBicat.comp_def, looseEquivEndMonoidal_looseComp]; rfl) ≫
        (Bicategory.associator
          (a := (⟨MonoidalDbl.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
            LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
          (b := ⟨MonoidalDbl.star _⟩) (c := ⟨MonoidalDbl.star _⟩) (d := ⟨MonoidalDbl.star _⟩)
          (looseEquivEndMonoidal a.obj b.obj m)
          (looseEquivEndMonoidal b.obj c.obj n)
          (looseEquivEndMonoidal c.obj d.obj p)).hom ≫
          eqToHom (by simp only [LooseBicat.comp_def, looseEquivEndMonoidal_looseComp]; rfl) := by
  obtain ⟨xa⟩ := a; obtain ⟨xb⟩ := b; obtain ⟨xc⟩ := c; obtain ⟨xd⟩ := d
  obtain rfl := Unique.eq_default xa
  obtain rfl := Unique.eq_default xb
  obtain rfl := Unique.eq_default xc
  obtain rfl := Unique.eq_default xd
  symm
  refine eqToHom_comp_eqToHom_of_heq (heq_of_eq ?_)
  simp only [globularEquivEndMonoidal_default, LooseBicat.associator_hom]
  exact (MonoidalDbl.associator_def.{u, w, x} (C := EndMonoidal (⟨default⟩ : LooseBicat D))
    (looseEquivEndMonoidal default default m) (looseEquivEndMonoidal default default n)
    (looseEquivEndMonoidal default default p)).trans (endMonoidal_associator_hom m n p)

variable [Quiver.IsThin D]

/-- Identify cells of a one-object thin pseudo double category `D` with morphisms of
`EndMonoidal (⟨default⟩ : LooseBicat D)`. -/
@[expose]
def cellEquivEndMonoidal {a b c d : D} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) :
    Cell m n f g ≃ (looseEquivEndMonoidal a b m ⟶ looseEquivEndMonoidal c d n) where
  toFun α := by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    obtain rfl := Unique.eq_default c
    obtain rfl := Unique.eq_default d
    obtain rfl : f = 𝟙 default := Subsingleton.elim _ _
    obtain rfl : g = 𝟙 default := Subsingleton.elim _ _
    exact α
  invFun α := by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    obtain rfl := Unique.eq_default c
    obtain rfl := Unique.eq_default d
    obtain rfl : f = 𝟙 default := Subsingleton.elim _ _
    obtain rfl : g = 𝟙 default := Subsingleton.elim _ _
    exact α
  left_inv α := by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    obtain rfl := Unique.eq_default c
    obtain rfl := Unique.eq_default d
    obtain rfl : f = 𝟙 default := Subsingleton.elim _ _
    obtain rfl : g = 𝟙 default := Subsingleton.elim _ _
    rfl
  right_inv α := by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    obtain rfl := Unique.eq_default c
    obtain rfl := Unique.eq_default d
    obtain rfl : f = 𝟙 default := Subsingleton.elim _ _
    obtain rfl : g = 𝟙 default := Subsingleton.elim _ _
    rfl

@[simp]
theorem cellEquivEndMonoidal_default {m n : Loose (default : D) default}
    (α : Cell m n (𝟙 default) (𝟙 default)) :
    cellEquivEndMonoidal m n (𝟙 default) (𝟙 default) α = α :=
  rfl

@[simp]
theorem cellEquivEndMonoidal_cellId {a b : D} (m : Loose a b) :
    cellEquivEndMonoidal m m (𝟙 a) (𝟙 b) (cellId m) = 𝟙 (looseEquivEndMonoidal a b m) := by
  obtain rfl := Unique.eq_default a
  obtain rfl := Unique.eq_default b
  exact (LooseHom.id_def m).symm

@[simp]
theorem cellEquivEndMonoidal_vcomp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    cellEquivEndMonoidal m p f'' g'' (vcomp α β hf hg) =
      cellEquivEndMonoidal m n f g α ≫ cellEquivEndMonoidal n p f' g' β := by
  obtain rfl := Unique.eq_default a
  obtain rfl := Unique.eq_default b
  obtain rfl := Unique.eq_default c
  obtain rfl := Unique.eq_default d
  obtain rfl := Unique.eq_default e
  obtain rfl := Unique.eq_default e'
  obtain rfl : f = 𝟙 default := Subsingleton.elim _ _
  obtain rfl : g = 𝟙 default := Subsingleton.elim _ _
  obtain rfl : f' = 𝟙 default := Subsingleton.elim _ _
  obtain rfl : g' = 𝟙 default := Subsingleton.elim _ _
  obtain rfl : f'' = 𝟙 default := Subsingleton.elim _ _
  obtain rfl : g'' = 𝟙 default := Subsingleton.elim _ _
  exact (LooseHom.comp_def α β).symm

@[simp]
theorem cellEquivEndMonoidal_unitCell {a c : D} (f : a ⟶ c) :
    cellEquivEndMonoidal (looseId a) (looseId c) f f (unitCell f) =
      eqToHom (looseEquivEndMonoidal_looseId a) ≫
        𝟙 (𝟙_ (EndMonoidal (⟨default⟩ : LooseBicat D))) ≫
          eqToHom (looseEquivEndMonoidal_looseId c).symm := by
  obtain rfl := Unique.eq_default a
  obtain rfl := Unique.eq_default c
  obtain rfl : f = 𝟙 default := Subsingleton.elim _ _
  rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
  exact (PseudoDoubleCategory.unitCell_id (default : D)).trans
    (LooseHom.id_def (looseId default)).symm

@[simp]
theorem cellEquivEndMonoidal_hcomp {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} (α : Cell m n f g) (β : Cell m' n' g h) :
    cellEquivEndMonoidal (m ⊙ m') (n ⊙ n') f h (hcomp α β) =
      eqToHom (looseEquivEndMonoidal_looseComp m m') ≫
        (cellEquivEndMonoidal m n f g α ⊗ₘ cellEquivEndMonoidal m' n' g h β) ≫
          eqToHom (looseEquivEndMonoidal_looseComp n n').symm := by
  obtain rfl := Unique.eq_default a
  obtain rfl := Unique.eq_default b
  obtain rfl := Unique.eq_default c
  obtain rfl := Unique.eq_default a'
  obtain rfl := Unique.eq_default b'
  obtain rfl := Unique.eq_default c'
  obtain rfl : f = 𝟙 default := Subsingleton.elim _ _
  obtain rfl : g = 𝟙 default := Subsingleton.elim _ _
  obtain rfl : h = 𝟙 default := Subsingleton.elim _ _
  symm
  exact eqToHom_comp_eqToHom_of_heq (heq_of_eq (endMonoidal_tensorHom α β))

@[simp]
theorem cellEquivEndMonoidal_leftUnitor {a b : D} (m : Loose a b) :
    cellEquivEndMonoidal (looseId a ⊙ m) m (𝟙 a) (𝟙 b) (leftUnitor m) =
      eqToHom (by simp) ≫ (λ_ (looseEquivEndMonoidal a b m)).hom := by
  obtain rfl := Unique.eq_default a
  obtain rfl := Unique.eq_default b
  symm
  exact eqToHom_comp_of_heq (heq_of_eq (endMonoidal_leftUnitor_hom m))

@[simp]
theorem cellEquivEndMonoidal_rightUnitor {a b : D} (m : Loose a b) :
    cellEquivEndMonoidal (m ⊙ looseId b) m (𝟙 a) (𝟙 b) (rightUnitor m) =
      eqToHom (by simp) ≫ (ρ_ (looseEquivEndMonoidal a b m)).hom := by
  obtain rfl := Unique.eq_default a
  obtain rfl := Unique.eq_default b
  symm
  exact eqToHom_comp_of_heq (heq_of_eq (endMonoidal_rightUnitor_hom m))

@[simp]
theorem cellEquivEndMonoidal_associator {a b c d : D}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    cellEquivEndMonoidal ((m ⊙ n) ⊙ p) (m ⊙ (n ⊙ p)) (𝟙 a) (𝟙 d) (associator m n p) =
      eqToHom (by simp) ≫
        (α_ (looseEquivEndMonoidal a b m) (looseEquivEndMonoidal b c n)
          (looseEquivEndMonoidal c d p)).hom ≫ eqToHom (by simp) := by
  obtain rfl := Unique.eq_default a
  obtain rfl := Unique.eq_default b
  obtain rfl := Unique.eq_default c
  obtain rfl := Unique.eq_default d
  symm
  exact eqToHom_comp_eqToHom_of_heq (heq_of_eq (endMonoidal_associator_hom m n p))

end TransportEquiv

section RoundTrip

variable (D)

/-- The strict pseudofunctor from `LooseBicat D` to
`LooseBicat (MonoidalDbl (EndMonoidal (⟨default⟩ : LooseBicat D)))`. -/
@[expose]
def toMonoidalDblBicat :
    StrictPseudofunctor (LooseBicat D)
      (LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))) :=
  StrictPseudofunctor.mk' {
    obj _ := ⟨MonoidalDbl.star _⟩
    map {a b} m := looseEquivEndMonoidal a.obj b.obj m
    map₂ {a b} {m n} α := globularEquivEndMonoidal m n α
    map₂_id {a b} m := by
      obtain ⟨xa⟩ := a
      obtain ⟨xb⟩ := b
      obtain rfl := Unique.eq_default xa
      obtain rfl := Unique.eq_default xb
      exact (LooseHom.id_def (D := MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))
        (looseEquivEndMonoidal default default m)).symm
    map₂_comp {a b} {m n p} α β := by
      obtain ⟨xa⟩ := a
      obtain ⟨xb⟩ := b
      obtain rfl := Unique.eq_default xa
      obtain rfl := Unique.eq_default xb
      exact (LooseHom.comp_def (D := MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))
        (globularEquivEndMonoidal m n α) (globularEquivEndMonoidal n p β)).symm
    map_id a := looseEquivEndMonoidal_looseId a.obj
    map_comp {a b c} m n := looseEquivEndMonoidal_looseComp m n
    map₂_whisker_left {a b c} m {n n'} α := globularEquivEndMonoidal_whiskerLeft m α
    map₂_whisker_right {a b c} {m m'} α n := globularEquivEndMonoidal_whiskerRight α n
    map₂_left_unitor {a b} m := globularEquivEndMonoidal_leftUnitor m
    map₂_right_unitor {a b} m := globularEquivEndMonoidal_rightUnitor m
    map₂_associator {a b c d} m n p := globularEquivEndMonoidal_associator m n p }

/-- The inverse strict pseudofunctor from
`LooseBicat (MonoidalDbl (EndMonoidal (⟨default⟩ : LooseBicat D)))` to `LooseBicat D`. -/
@[expose]
def ofMonoidalDblBicat :
    StrictPseudofunctor
      (LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D))))
      (LooseBicat D) :=
  StrictPseudofunctor.mk' {
    obj _ := ⟨default⟩
    map m := m
    map₂ α := α
    map₂_id {a b} m :=
      (LooseHom.id_def (D := MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))
        (a := a.obj) (b := b.obj) m).trans
        (MonoidalDbl.cellId_def (C := EndMonoidal (⟨default⟩ : LooseBicat D)) m)
    map₂_comp {a b} {m n p} α β :=
      (LooseHom.comp_def (D := MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))
        (a := a.obj) (b := b.obj) α β).trans
        (MonoidalDbl.vcomp_def (C := EndMonoidal (⟨default⟩ : LooseBicat D)) α β rfl rfl)
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left {a b c} m {n n'} α := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, LooseBicat.whiskerLeft_def,
        Globular.whiskerLeft_def, MonoidalDbl.hcomp_def, MonoidalDbl.cellId_def,
        endMonoidal_tensorHom]
      exact congrArg (fun x ↦ hcomp x α) (LooseHom.id_def (a := (default : D)) (b := default) m)
    map₂_whisker_right {a b c} {m m'} α n := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, LooseBicat.whiskerRight_def,
        Globular.whiskerRight_def, MonoidalDbl.hcomp_def, MonoidalDbl.cellId_def,
        endMonoidal_tensorHom]
      exact congrArg (fun x ↦ hcomp α x) (LooseHom.id_def (a := (default : D)) (b := default) n)
    map₂_left_unitor {a b} m := by
      simp only [eqToHom_refl, Category.id_comp]
      exact (LooseBicat.leftUnitor_hom (a := a) (b := b) m).trans
        ((MonoidalDbl.leftUnitor_def (C := EndMonoidal (⟨default⟩ : LooseBicat D)) m).trans
          ((endMonoidal_leftUnitor_hom (D := D) m).trans
            (LooseBicat.leftUnitor_hom (D := D) (a := ⟨default⟩) (b := ⟨default⟩) m).symm))
    map₂_right_unitor {a b} m := by
      simp only [eqToHom_refl, Category.id_comp]
      exact (LooseBicat.rightUnitor_hom (a := a) (b := b) m).trans
        ((MonoidalDbl.rightUnitor_def (C := EndMonoidal (⟨default⟩ : LooseBicat D)) m).trans
          ((endMonoidal_rightUnitor_hom (D := D) m).trans
            (LooseBicat.rightUnitor_hom (D := D) (a := ⟨default⟩) (b := ⟨default⟩) m).symm))
    map₂_associator {a b c d} m n p := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (LooseBicat.associator_hom (a := a) (b := b) (c := c) (d := d) m n p).trans
        ((MonoidalDbl.associator_def (C := EndMonoidal (⟨default⟩ : LooseBicat D)) m n p).trans
          ((endMonoidal_associator_hom (D := D) m n p).trans
            (LooseBicat.associator_hom (D := D) (a := ⟨default⟩) (b := ⟨default⟩)
              (c := ⟨default⟩) (d := ⟨default⟩) m n p).symm)) }

@[simp]
theorem toMonoidalDblBicat_obj (a : LooseBicat D) :
    (toMonoidalDblBicat D).obj a = ⟨MonoidalDbl.star _⟩ :=
  (rfl)

@[simp]
theorem toMonoidalDblBicat_map {a b : LooseBicat D} (m : a ⟶ b) :
    (toMonoidalDblBicat D).map m = looseEquivEndMonoidal a.obj b.obj m :=
  (rfl)

@[simp]
theorem toMonoidalDblBicat_map₂ {a b : LooseBicat D} {m n : a ⟶ b} (α : m ⟶ n) :
    (toMonoidalDblBicat D).map₂ α = globularEquivEndMonoidal m n α :=
  (rfl)

@[simp]
theorem ofMonoidalDblBicat_obj
    (a : LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))) :
    (ofMonoidalDblBicat D).obj a = ⟨default⟩ :=
  (rfl)

@[simp]
theorem ofMonoidalDblBicat_map
    {a b : LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))} (m : a ⟶ b) :
    (ofMonoidalDblBicat D).map m = m :=
  (rfl)

@[simp]
theorem ofMonoidalDblBicat_map₂
    {a b : LooseBicat (MonoidalDbl.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))}
    {m n : a ⟶ b} (α : m ⟶ n) :
    (ofMonoidalDblBicat D).map₂ α = α :=
  (rfl)

@[simp]
theorem toMonoidalDblBicat_comp_ofMonoidalDblBicat :
    (toMonoidalDblBicat D).comp (ofMonoidalDblBicat D) = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun a ↦ congrArg LooseBicat.mk (Unique.eq_default a.obj).symm)
    (fun {a b} m ↦ by
      obtain ⟨xa⟩ := a
      obtain ⟨xb⟩ := b
      obtain rfl := Unique.eq_default xa
      obtain rfl := Unique.eq_default xb
      simp only [StrictPseudofunctor.comp_map, toMonoidalDblBicat_map,
        looseEquivEndMonoidal_default, ofMonoidalDblBicat_map, StrictPseudofunctor.id_map]
      exact .rfl)
    (fun {a b} {m n} α ↦ by
      obtain ⟨xa⟩ := a
      obtain ⟨xb⟩ := b
      obtain rfl := Unique.eq_default xa
      obtain rfl := Unique.eq_default xb
      simp only [StrictPseudofunctor.comp_map₂, toMonoidalDblBicat_map₂,
        globularEquivEndMonoidal_default, StrictPseudofunctor.id_map₂]
      exact .rfl)

@[simp]
theorem ofMonoidalDblBicat_comp_toMonoidalDblBicat :
    (ofMonoidalDblBicat D).comp (toMonoidalDblBicat D) = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun a ↦ congrArg LooseBicat.mk (Unique.eq_default a.obj).symm)
    (fun {a b} m ↦ by
      obtain ⟨⟨⟨⟨⟩⟩⟩⟩ := a
      obtain ⟨⟨⟨⟨⟩⟩⟩⟩ := b
      simp; rfl)
    (fun {a b} {m n} α ↦ by
      obtain ⟨⟨⟨⟨⟩⟩⟩⟩ := a
      obtain ⟨⟨⟨⟨⟩⟩⟩⟩ := b
      simp only [StrictPseudofunctor.comp_map₂, ofMonoidalDblBicat_map₂,
        StrictPseudofunctor.id_map₂]
      exact .rfl)

end RoundTrip

end Converse

/-! ### Discreteness counterexample: `SingleObj M` -/

/-- Wrapper around `CategoryTheory.SingleObj M` carrying a pseudo double category with a unique
cell for every boundary, including non-identity tight frames. -/
@[ext]
structure SingleObjFull (M : Type u) where
  /-- The underlying object of `SingleObj M`. -/
  obj : SingleObj M

/-- Wrapper around `CategoryTheory.SingleObj M` carrying a pseudo double category whose cells
exist only when the left and right tight frames are equal. -/
@[ext]
structure SingleObjDiag (M : Type u) where
  /-- The underlying object of `SingleObj M`. -/
  obj : SingleObj M

section SingleObjInstances

variable (M : Type u) [Monoid M]

instance : Unique (SingleObjFull M) where
  default := ⟨SingleObj.star M⟩
  uniq := by rintro ⟨⟨⟩⟩; rfl

instance : Unique (SingleObjDiag M) where
  default := ⟨SingleObj.star M⟩
  uniq := by rintro ⟨⟨⟩⟩; rfl

instance : Category.{u} (SingleObjFull M) where
  Hom a b := a.obj ⟶ b.obj
  id a := 𝟙 a.obj
  comp f g := f ≫ g

instance : Category.{u} (SingleObjDiag M) where
  Hom a b := a.obj ⟶ b.obj
  id a := 𝟙 a.obj
  comp f g := f ≫ g

instance : PseudoDoubleCategoryStruct.{0, u, 0, 0} (SingleObjFull M) where
  Loose _ _ := PUnit
  Cell _ _ _ _ := PUnit
  looseId _ := PUnit.unit
  looseComp _ _ := PUnit.unit
  cellId _ := PUnit.unit
  vcomp _ _ _ _ := PUnit.unit
  unitCell _ := PUnit.unit
  hcomp _ _ := PUnit.unit
  leftUnitor _ := PUnit.unit
  leftUnitorInv _ := PUnit.unit
  rightUnitor _ := PUnit.unit
  rightUnitorInv _ := PUnit.unit
  associator _ _ _ := PUnit.unit
  associatorInv _ _ _ := PUnit.unit

instance : PseudoDoubleCategory.{0, u, 0, 0} (SingleObjFull M) where
  id_vcomp _ := rfl
  vcomp_id _ := rfl
  vcomp_assoc _ _ _ _ _ _ _ _ _ _ _ := rfl
  unitCell_id _ := rfl
  unitCell_comp _ _ _ := rfl
  hcomp_cellId _ _ := rfl
  interchange _ _ _ _ _ _ _ := rfl
  leftUnitor_vcomp_inv _ := rfl
  leftUnitorInv_vcomp _ := rfl
  rightUnitor_vcomp_inv _ := rfl
  rightUnitorInv_vcomp _ := rfl
  associator_vcomp_inv _ _ _ := rfl
  associatorInv_vcomp _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  associator_naturality _ _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : PseudoDoubleCategoryStruct.{0, u, 0, 0} (SingleObjDiag M) where
  Loose _ _ := PUnit
  Cell _ _ f g := PLift (f = g)
  looseId _ := PUnit.unit
  looseComp _ _ := PUnit.unit
  cellId _ := ⟨rfl⟩
  vcomp α β hf hg := ⟨hf.symm.trans ((congrArg₂ (· ≫ ·) α.down β.down).trans hg)⟩
  unitCell _ := ⟨rfl⟩
  hcomp α β := ⟨α.down.trans β.down⟩
  leftUnitor _ := ⟨rfl⟩
  leftUnitorInv _ := ⟨rfl⟩
  rightUnitor _ := ⟨rfl⟩
  rightUnitorInv _ := ⟨rfl⟩
  associator _ _ _ := ⟨rfl⟩
  associatorInv _ _ _ := ⟨rfl⟩

/-- Every cell type in `SingleObjDiag M` is a subsingleton. -/
theorem singleObjDiag_cell_subsingleton {M : Type u} [Monoid M]
    {a b c d : SingleObjDiag M} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α β : Cell m n f g) : α = β := by
  cases α; cases β; rfl

instance : PseudoDoubleCategory.{0, u, 0, 0} (SingleObjDiag M) where
  id_vcomp _ := singleObjDiag_cell_subsingleton _ _
  vcomp_id _ := singleObjDiag_cell_subsingleton _ _
  vcomp_assoc _ _ _ _ _ _ _ _ _ _ _ := singleObjDiag_cell_subsingleton _ _
  unitCell_id _ := singleObjDiag_cell_subsingleton _ _
  unitCell_comp _ _ _ := singleObjDiag_cell_subsingleton _ _
  hcomp_cellId _ _ := singleObjDiag_cell_subsingleton _ _
  interchange _ _ _ _ _ _ _ := singleObjDiag_cell_subsingleton _ _
  leftUnitor_vcomp_inv _ := singleObjDiag_cell_subsingleton _ _
  leftUnitorInv_vcomp _ := singleObjDiag_cell_subsingleton _ _
  rightUnitor_vcomp_inv _ := singleObjDiag_cell_subsingleton _ _
  rightUnitorInv_vcomp _ := singleObjDiag_cell_subsingleton _ _
  associator_vcomp_inv _ _ _ := singleObjDiag_cell_subsingleton _ _
  associatorInv_vcomp _ _ _ := singleObjDiag_cell_subsingleton _ _
  leftUnitor_naturality _ := singleObjDiag_cell_subsingleton _ _
  rightUnitor_naturality _ := singleObjDiag_cell_subsingleton _ _
  associator_naturality _ _ _ := singleObjDiag_cell_subsingleton _ _
  pentagon _ _ _ _ := singleObjDiag_cell_subsingleton _ _
  triangle _ _ := singleObjDiag_cell_subsingleton _ _

/-- Any two morphisms in `EndMonoidal` of `LooseBicat (SingleObjDiag M)` are equal. -/
theorem singleObjDiag_endHom_eq {M : Type u} [Monoid M]
    {X Y : EndMonoidal (⟨⟨SingleObj.star M⟩⟩ : LooseBicat (SingleObjDiag M))} (α β : X ⟶ Y) :
    α = β :=
  singleObjDiag_cell_subsingleton
    (m := (X : Loose (⟨SingleObj.star M⟩ : SingleObjDiag M) ⟨SingleObj.star M⟩))
    (n := (Y : Loose (⟨SingleObj.star M⟩ : SingleObjDiag M) ⟨SingleObj.star M⟩)) α β

/-- The globular endomorphism monoidal categories of `SingleObjFull M` and `SingleObjDiag M`
are equivalent as categories (and monoidal categories). -/
@[expose]
def singleObjFullDiagEndEquivalence :
    EndMonoidal (⟨⟨SingleObj.star M⟩⟩ : LooseBicat (SingleObjFull M)) ≌
      EndMonoidal (⟨⟨SingleObj.star M⟩⟩ : LooseBicat (SingleObjDiag M)) where
  functor :=
    { obj _ := PUnit.unit
      map _ := ⟨rfl⟩ }
  inverse :=
    { obj _ := PUnit.unit
      map _ := PUnit.unit }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ singleObjDiag_endHom_eq _ _)

instance : (singleObjFullDiagEndEquivalence M).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ singleObjDiag_endHom_eq _ _
      μIso_hom_natural_right := fun _ _ ↦ singleObjDiag_endHom_eq _ _
      associativity := fun _ _ _ ↦ singleObjDiag_endHom_eq _ _
      left_unitality := fun _ ↦ singleObjDiag_endHom_eq _ _
      right_unitality := fun _ ↦ singleObjDiag_endHom_eq _ _ }

theorem singleObjFull_cell_nonempty
    (f : (⟨SingleObj.star M⟩ : SingleObjFull M) ⟶ ⟨SingleObj.star M⟩) :
    Nonempty (Cell (D := SingleObjFull M)
      (a := ⟨SingleObj.star M⟩) (b := ⟨SingleObj.star M⟩)
      (c := ⟨SingleObj.star M⟩) (d := ⟨SingleObj.star M⟩)
      PUnit.unit PUnit.unit f (𝟙 (⟨SingleObj.star M⟩ : SingleObjFull M))) :=
  ⟨PUnit.unit⟩

theorem singleObjDiag_cell_isEmpty_of_ne
    {f : (⟨SingleObj.star M⟩ : SingleObjDiag M) ⟶ ⟨SingleObj.star M⟩} (hf : f ≠ 𝟙 _) :
    IsEmpty (Cell (D := SingleObjDiag M)
      (a := ⟨SingleObj.star M⟩) (b := ⟨SingleObj.star M⟩)
      (c := ⟨SingleObj.star M⟩) (d := ⟨SingleObj.star M⟩)
      PUnit.unit PUnit.unit f (𝟙 (⟨SingleObj.star M⟩ : SingleObjDiag M))) :=
  ⟨fun α ↦ hf α.down⟩

/-- When `M` has a non-identity element `f`, `SingleObjFull M` and `SingleObjDiag M` have
monoidally equivalent globular `EndMonoidal` categories, yet non-equivalent cell types over
the frame `(f, 𝟙)`. -/
theorem singleObjFull_not_equiv_singleObjDiag
    {f : SingleObj.star M ⟶ SingleObj.star M} (hf : f ≠ 𝟙 _) :
    IsEmpty (Cell (D := SingleObjFull M)
      (a := ⟨SingleObj.star M⟩) (b := ⟨SingleObj.star M⟩)
      (c := ⟨SingleObj.star M⟩) (d := ⟨SingleObj.star M⟩)
      PUnit.unit PUnit.unit
      (f : (⟨SingleObj.star M⟩ : SingleObjFull M) ⟶ ⟨SingleObj.star M⟩)
      (𝟙 (⟨SingleObj.star M⟩ : SingleObjFull M)) ≃
      Cell (D := SingleObjDiag M)
        (a := ⟨SingleObj.star M⟩) (b := ⟨SingleObj.star M⟩)
        (c := ⟨SingleObj.star M⟩) (d := ⟨SingleObj.star M⟩)
        PUnit.unit PUnit.unit
        (f : (⟨SingleObj.star M⟩ : SingleObjDiag M) ⟶ ⟨SingleObj.star M⟩)
        (𝟙 (⟨SingleObj.star M⟩ : SingleObjDiag M))) :=
  ⟨fun e ↦ (singleObjDiag_cell_isEmpty_of_ne M hf).false (e PUnit.unit)⟩

end SingleObjInstances

/-- Concrete witness on the multiplicative monoid `ℕ`: the non-identity endomorphism `0 ≠ 1`
separates `SingleObjFull ℕ` from `SingleObjDiag ℕ`. -/
theorem singleObjFull_nat_not_equiv_singleObjDiag :
    IsEmpty (Cell (D := SingleObjFull ℕ)
      (a := ⟨SingleObj.star ℕ⟩) (b := ⟨SingleObj.star ℕ⟩)
      (c := ⟨SingleObj.star ℕ⟩) (d := ⟨SingleObj.star ℕ⟩)
      PUnit.unit PUnit.unit
      (((0 : ℕ) : SingleObj.star ℕ ⟶ SingleObj.star ℕ) :
        (⟨SingleObj.star ℕ⟩ : SingleObjFull ℕ) ⟶ ⟨SingleObj.star ℕ⟩)
      (𝟙 (⟨SingleObj.star ℕ⟩ : SingleObjFull ℕ)) ≃
      Cell (D := SingleObjDiag ℕ)
        (a := ⟨SingleObj.star ℕ⟩) (b := ⟨SingleObj.star ℕ⟩)
        (c := ⟨SingleObj.star ℕ⟩) (d := ⟨SingleObj.star ℕ⟩)
        PUnit.unit PUnit.unit
        (((0 : ℕ) : SingleObj.star ℕ ⟶ SingleObj.star ℕ) :
          (⟨SingleObj.star ℕ⟩ : SingleObjDiag ℕ) ⟶ ⟨SingleObj.star ℕ⟩)
        (𝟙 (⟨SingleObj.star ℕ⟩ : SingleObjDiag ℕ))) :=
  singleObjFull_not_equiv_singleObjDiag ℕ (by simp [SingleObj.id_as_one])

end TauCeti
