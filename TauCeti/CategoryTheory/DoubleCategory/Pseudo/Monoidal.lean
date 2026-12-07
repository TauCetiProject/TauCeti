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

A monoidal category `C` induces a pseudo double category `TauCeti.MonoidalDouble C` whose tight
category is `Discrete PUnit` (via a wrapper keeping the monoidal instance separate from the
terminal pseudo double category), whose loose arrows are the objects of `C`, whose cells are the
morphisms of `C`, and whose loose composition and coherence cells are given by the tensor product,
unitors, and associator of `C`.

Conversely, for any pseudo double category `D` whose tight category is one-object (`[Unique D]`),
Mathlib's `CategoryTheory.EndMonoidal` places a `MonoidalCategory` structure on the loose
endomorphisms of the unique object. Mutually inverse strict pseudofunctors identify:
* `LooseBicat (MonoidalDouble C)` with `CategoryTheory.MonoidalSingleObj C`,
* `LooseBicat D` with `LooseBicat (MonoidalDouble (EndMonoidal (⟨default⟩ : LooseBicat D)))`.
There is also an equivalence of categories between `EndMonoidal` of the unique object of
`LooseBicat (MonoidalDouble C)` and `C`, whose forward functor is monoidal.
When the tight category is also thin (`[Quiver.IsThin D]`), `looseEquivEndMonoidal` and
`cellEquivEndMonoidal` identify all loose arrows and all cells (with arbitrary tight frames)
of `D` with the objects and morphisms of `EndMonoidal`.

Finally, discreteness (thinness) of the tight category is essential: on the one-object category
`CategoryTheory.SingleObj M` of a monoid `M` with a non-identity element (such as `M = ℕ`),
`TauCeti.SingleObjFull M` and `TauCeti.SingleObjDiag M` have monoidally equivalent globular
hom-categories `EndMonoidal`,
yet a nonempty cell type in the former and an empty cell type in the latter over the same
non-identity tight frame `(f, 𝟙)`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct LooseBicat
open scoped PseudoDoubleCategoryStruct MonoidalCategory

/-! ### From a monoidal category to a pseudo double category -/

/-- Wrap `Discrete PUnit` to carry the pseudo double category associated to a monoidal category
`C`. Loose arrows are objects of `C`, cells are morphisms of `C`, and loose composition is the
tensor product. -/
@[ext]
structure MonoidalDouble (C : Type w) where
  /-- The underlying object in `Discrete PUnit`. -/
  as : Discrete PUnit.{u + 1}

namespace MonoidalDouble

/-- The unique object of `MonoidalDouble C`. -/
@[expose]
def star (C : Type w) : MonoidalDouble.{u} C :=
  ⟨⟨PUnit.unit⟩⟩

instance (C : Type w) : Unique (MonoidalDouble.{u} C) where
  default := star C
  uniq := by rintro ⟨⟨⟨⟩⟩⟩; rfl

@[simp]
theorem default_eq_star (C : Type w) : (default : MonoidalDouble.{u} C) = star C :=
  rfl

instance (C : Type w) : Category.{u} (MonoidalDouble.{u} C) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp f g := f ≫ g

instance (C : Type w) : Quiver.IsThin (MonoidalDouble.{u} C) :=
  fun a b ↦ inferInstanceAs (Subsingleton (a.as ⟶ b.as))

/-- The tight category of `MonoidalDouble C` is equivalent to `Discrete PUnit`. -/
@[expose, simps]
def tightEquivalence (C : Type w) : MonoidalDouble.{u} C ≌ Discrete PUnit.{u + 1} where
  functor :=
    { obj := MonoidalDouble.as
      map f := f }
  inverse :=
    { obj := MonoidalDouble.mk
      map f := f }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

section PseudoDoubleCategory

variable {C : Type w} [Category.{x} C] [MonoidalCategory C]

/-- The pseudo double category operations induced by tensor and composition in `C`. -/
instance instPseudoDoubleCategoryStruct :
    PseudoDoubleCategoryStruct.{u, u, w, x} (MonoidalDouble.{u} C) where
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

/-- The monoidal coherence and functoriality laws give the pseudo double category axioms. -/
instance instPseudoDoubleCategory : PseudoDoubleCategory.{u, u, w, x} (MonoidalDouble.{u} C) where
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
theorem looseId_def (a : MonoidalDouble.{u} C) : looseId a = 𝟙_ C :=
  (rfl)

@[simp]
theorem looseComp_def {a b c : MonoidalDouble.{u} C} (m : Loose a b) (n : Loose b c) :
    m ⊙ n = (m : C) ⊗ (n : C) :=
  (rfl)

@[simp]
theorem cellId_def {a b : MonoidalDouble.{u} C} (m : Loose a b) : cellId m = 𝟙 (m : C) :=
  (rfl)

@[simp]
theorem vcomp_def {a b c d e e' : MonoidalDouble.{u} C}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    vcomp α β hf hg = (α : (m : C) ⟶ n) ≫ (β : (n : C) ⟶ p) :=
  (rfl)

@[simp]
theorem unitCell_def {a c : MonoidalDouble.{u} C} (f : a ⟶ c) : unitCell f = 𝟙 (𝟙_ C) :=
  (rfl)

@[simp]
theorem hcomp_def {a b c a' b' c' : MonoidalDouble.{u} C}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} (α : Cell m n f g) (β : Cell m' n' g h) :
    hcomp α β = (α : (m : C) ⟶ n) ⊗ₘ (β : (m' : C) ⟶ n') :=
  (rfl)

@[simp]
theorem leftUnitor_def {a b : MonoidalDouble.{u} C} (m : Loose a b) :
    leftUnitor m = (λ_ (m : C)).hom :=
  (rfl)

@[simp]
theorem leftUnitorInv_def {a b : MonoidalDouble.{u} C} (m : Loose a b) :
    leftUnitorInv m = (λ_ (m : C)).inv :=
  (rfl)

@[simp]
theorem rightUnitor_def {a b : MonoidalDouble.{u} C} (m : Loose a b) :
    rightUnitor m = (ρ_ (m : C)).hom :=
  (rfl)

@[simp]
theorem rightUnitorInv_def {a b : MonoidalDouble.{u} C} (m : Loose a b) :
    rightUnitorInv m = (ρ_ (m : C)).inv :=
  (rfl)

@[simp]
theorem associator_def {a b c d : MonoidalDouble.{u} C}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    associator m n p = (α_ (m : C) (n : C) (p : C)).hom :=
  (rfl)

@[simp]
theorem associatorInv_def {a b c d : MonoidalDouble.{u} C}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    associatorInv m n p = (α_ (m : C) (n : C) (p : C)).inv :=
  (rfl)

end PseudoDoubleCategory

/-! ### Loose bicategory comparison with `MonoidalSingleObj` -/

section SingleObjComparison

variable (C : Type w) [Category.{x} C] [MonoidalCategory C]

/-- The strict pseudofunctor from `LooseBicat (MonoidalDouble C)` to Mathlib's
`MonoidalSingleObj C`. -/
@[expose]
def toMonoidalSingleObj :
    StrictPseudofunctor (LooseBicat (MonoidalDouble.{u} C)) (MonoidalSingleObj C) :=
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
      simp only [eqToHom_refl, Category.id_comp, LooseBicat.leftUnitor_hom, leftUnitor_def]
      -- Mathlib's MonoidalSingleObj unitor computes to the same monoidal unitor.
      rfl
    map₂_right_unitor {a b} m := by
      simp only [eqToHom_refl, Category.id_comp, LooseBicat.rightUnitor_hom, rightUnitor_def]
      -- Mathlib's MonoidalSingleObj unitor computes to the same monoidal unitor.
      rfl
    map₂_associator {a b c d} m n p := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
        LooseBicat.associator_hom, associator_def]
      -- Mathlib's MonoidalSingleObj associator computes to the monoidal associator.
      rfl }

/-- The inverse strict pseudofunctor from `MonoidalSingleObj C` to
`LooseBicat (MonoidalDouble C)`. -/
@[expose]
def ofMonoidalSingleObj :
    StrictPseudofunctor (MonoidalSingleObj C) (LooseBicat (MonoidalDouble.{u} C)) :=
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
      simp only [eqToHom_refl, Category.id_comp, LooseBicat.leftUnitor_hom, leftUnitor_def]
      -- Mathlib's MonoidalSingleObj unitor computes to the same monoidal unitor.
      rfl
    map₂_right_unitor {a b} m := by
      simp only [eqToHom_refl, Category.id_comp, LooseBicat.rightUnitor_hom, rightUnitor_def]
      -- Mathlib's MonoidalSingleObj unitor computes to the same monoidal unitor.
      rfl
    map₂_associator {a b c d} m n p := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
        LooseBicat.associator_hom, associator_def]
      -- Mathlib's MonoidalSingleObj associator computes to the monoidal associator.
      rfl }

@[simp]
theorem toMonoidalSingleObj_obj (a : LooseBicat (MonoidalDouble.{u} C)) :
    (toMonoidalSingleObj.{u} C).obj a = MonoidalSingleObj.star C :=
  (rfl)

@[simp]
theorem toMonoidalSingleObj_map {a b : LooseBicat (MonoidalDouble.{u} C)} (m : a ⟶ b) :
    (toMonoidalSingleObj.{u} C).map m = m :=
  (rfl)

@[simp]
theorem toMonoidalSingleObj_map₂ {a b : LooseBicat (MonoidalDouble.{u} C)}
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
  -- Projection equations leave reflexive HEq goals: both maps retain the underlying cell.
  StrictPseudofunctor.hext (fun a ↦ congrArg LooseBicat.mk (Unique.eq_default a.obj).symm)
    (fun _ ↦ .rfl) (fun _ ↦ by simp; rfl)

@[simp]
theorem ofMonoidalSingleObj_comp_toMonoidalSingleObj :
    (ofMonoidalSingleObj.{u} C).comp (toMonoidalSingleObj.{u} C) = StrictPseudofunctor.id _ :=
  -- Projection equations leave reflexive HEq goals: both maps retain the underlying cell.
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ .rfl) (fun _ ↦ by simp; rfl)

/-- The monoidal functor from the endomorphism monoidal category of the unique object of
`LooseBicat (MonoidalDouble C)` back to `C`. -/
@[expose, simps]
def endMonoidalFunctor :
    EndMonoidal (⟨star C⟩ : LooseBicat (MonoidalDouble.{u} C)) ⥤ C where
  obj X := X
  map f := f
  map_id X := LooseHom.id_def (a := star C) (b := star C) X
  map_comp f g := LooseHom.comp_def (a := star C) (b := star C) f g

/-- The identity-on-morphisms comparison preserves the tensor product and unit. -/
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

@[simp]
theorem endMonoidalFunctor_ε : Functor.LaxMonoidal.ε (endMonoidalFunctor.{u} C) = 𝟙 _ :=
  rfl

@[simp]
theorem endMonoidalFunctor_μ
    (X Y : EndMonoidal (⟨star C⟩ : LooseBicat (MonoidalDouble.{u} C))) :
    Functor.LaxMonoidal.μ (endMonoidalFunctor.{u} C) X Y = 𝟙 _ :=
  rfl

/-- The equivalence of categories identifying `EndMonoidal` of the unique object of
`LooseBicat (MonoidalDouble C)` with `C`. -/
@[expose, simps]
def endMonoidalEquivalence :
    EndMonoidal (⟨star C⟩ : LooseBicat (MonoidalDouble.{u} C)) ≌ C where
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

end MonoidalDouble

/-! ### From a one-object thin pseudo double category to a monoidal category -/

section Converse

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [Unique D]


section TransportEquiv

-- Compatibility proofs first reduce dependent endpoints to default, then use the three
-- default reduction lemmas. Thinness additionally reduces arbitrary tight frames to identities.

/-- Identify loose arrows between any two objects of a one-object pseudo double category `D`
with objects of `EndMonoidal (⟨default⟩ : LooseBicat D)`. -/
@[expose]
def looseEquivEndMonoidal (a b : D) : Loose a b ≃ EndMonoidal (⟨default⟩ : LooseBicat D) :=
  Equiv.cast (by rw [Unique.eq_default a, Unique.eq_default b]; rfl)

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

/-- Identify globular cells between any two objects of a one-object pseudo double category `D`
with morphisms in `EndMonoidal (⟨default⟩ : LooseBicat D)`. -/
def globularEquivEndMonoidal {a b : D} (m n : Loose a b) :
    Globular m n ≃ (looseEquivEndMonoidal a b m ⟶ looseEquivEndMonoidal a b n) :=
  Equiv.cast (by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    rfl)

@[simp]
theorem globularEquivEndMonoidal_default {m n : Loose (default : D) default}
    (α : Globular m n) :
    globularEquivEndMonoidal m n α = α :=
  (rfl)

/-- Compatibility of `globularEquivEndMonoidal` with left whiskering. -/
theorem globularEquivEndMonoidal_whiskerLeft {a b c : LooseBicat D}
    (m : a ⟶ b) {n n' : b ⟶ c} (α : n ⟶ n') :
    globularEquivEndMonoidal (m ≫ n) (m ≫ n') (Bicategory.whiskerLeft m α) =
      @eqToHom ((⟨MonoidalDouble.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
          LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))) ⟶
          ⟨MonoidalDouble.star _⟩) _ _ _
          (by rw [LooseBicat.comp_def]; exact looseEquivEndMonoidal_looseComp m n) ≫
        Bicategory.whiskerLeft
          (a := (⟨MonoidalDouble.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
            LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
          (b := ⟨MonoidalDouble.star _⟩) (c := ⟨MonoidalDouble.star _⟩)
          (looseEquivEndMonoidal a.obj b.obj m) (globularEquivEndMonoidal n n' α) ≫
          @eqToHom ((⟨MonoidalDouble.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
              LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))) ⟶
              ⟨MonoidalDouble.star _⟩) _ _ _
            (by rw [LooseBicat.comp_def]; exact (looseEquivEndMonoidal_looseComp m n').symm) := by
  obtain ⟨xa⟩ := a; obtain ⟨xb⟩ := b; obtain ⟨xc⟩ := c
  obtain rfl := Unique.eq_default xa
  obtain rfl := Unique.eq_default xb
  obtain rfl := Unique.eq_default xc
  symm
  refine ((conj_eqToHom_iff_heq' _ _ _ _).2 (heq_of_eq ?_).symm).symm
  simp only [globularEquivEndMonoidal_default,
    LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def]
  dsimp [looseEquivEndMonoidal]
  rw [LooseBicat.whiskerLeft_def
    (a := (⟨MonoidalDouble.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
      LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
    (b := ⟨MonoidalDouble.star _⟩) (c := ⟨MonoidalDouble.star _⟩) m α,
    Globular.whiskerLeft_def,
    MonoidalDouble.hcomp_def.{u, w, x} (C := EndMonoidal (⟨default⟩ : LooseBicat D)),
    MonoidalDouble.cellId_def.{u, w, x} (C := EndMonoidal (⟨default⟩ : LooseBicat D)),
    endMonoidal_tensorHom (D := D) (a := default),
    LooseHom.id_def (a := (default : D)) (b := default)]

/-- Compatibility of `globularEquivEndMonoidal` with right whiskering. -/
theorem globularEquivEndMonoidal_whiskerRight {a b c : LooseBicat D}
    {m m' : a ⟶ b} (α : m ⟶ m') (n : b ⟶ c) :
    globularEquivEndMonoidal (m ≫ n) (m' ≫ n) (Bicategory.whiskerRight α n) =
      @eqToHom ((⟨MonoidalDouble.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
          LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))) ⟶
          ⟨MonoidalDouble.star _⟩) _ _ _
          (by rw [LooseBicat.comp_def]; exact looseEquivEndMonoidal_looseComp m n) ≫
        Bicategory.whiskerRight
          (a := (⟨MonoidalDouble.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
            LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
          (b := ⟨MonoidalDouble.star _⟩) (c := ⟨MonoidalDouble.star _⟩)
          (globularEquivEndMonoidal m m' α) (looseEquivEndMonoidal b.obj c.obj n) ≫
          @eqToHom ((⟨MonoidalDouble.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
              LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))) ⟶
              ⟨MonoidalDouble.star _⟩) _ _ _
            (by rw [LooseBicat.comp_def]; exact (looseEquivEndMonoidal_looseComp m' n).symm) := by
  obtain ⟨xa⟩ := a; obtain ⟨xb⟩ := b; obtain ⟨xc⟩ := c
  obtain rfl := Unique.eq_default xa
  obtain rfl := Unique.eq_default xb
  obtain rfl := Unique.eq_default xc
  symm
  refine ((conj_eqToHom_iff_heq' _ _ _ _).2 (heq_of_eq ?_).symm).symm
  simp only [globularEquivEndMonoidal_default,
    LooseBicat.whiskerRight_def, Globular.whiskerRight_def]
  dsimp [looseEquivEndMonoidal]
  rw [LooseBicat.whiskerRight_def
    (a := (⟨MonoidalDouble.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
      LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
    (b := ⟨MonoidalDouble.star _⟩) (c := ⟨MonoidalDouble.star _⟩) α n,
    Globular.whiskerRight_def,
    MonoidalDouble.hcomp_def.{u, w, x} (C := EndMonoidal (⟨default⟩ : LooseBicat D)),
    MonoidalDouble.cellId_def.{u, w, x} (C := EndMonoidal (⟨default⟩ : LooseBicat D)),
    endMonoidal_tensorHom (D := D) (a := default),
    LooseHom.id_def (a := (default : D)) (b := default)]

/-- Compatibility of `globularEquivEndMonoidal` with the left unitor. -/
theorem globularEquivEndMonoidal_leftUnitor {a b : LooseBicat D} (m : a ⟶ b) :
    globularEquivEndMonoidal (𝟙 a ≫ m) m (Bicategory.leftUnitor m).hom =
      eqToHom (by
        rw [LooseBicat.comp_def, LooseBicat.id_def,
          looseEquivEndMonoidal_looseComp, looseEquivEndMonoidal_looseId]
        -- Loose composition and identity in MonoidalDouble compute to tensor and its unit.
        rfl) ≫
        (Bicategory.leftUnitor
          (a := (⟨MonoidalDouble.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
            LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
          (b := ⟨MonoidalDouble.star _⟩) (looseEquivEndMonoidal a.obj b.obj m)).hom := by
  obtain ⟨xa⟩ := a; obtain ⟨xb⟩ := b
  obtain rfl := Unique.eq_default xa
  obtain rfl := Unique.eq_default xb
  symm
  refine eq_of_heq ((eqToHom_comp_heq_iff _ _ _).2 (heq_of_eq ?_))
  simp only [globularEquivEndMonoidal_default, LooseBicat.leftUnitor_hom]
  rw [MonoidalDouble.leftUnitor_def.{u, w, x}
    (C := EndMonoidal (⟨default⟩ : LooseBicat D))]
  exact endMonoidal_leftUnitor_hom (D := D) m

/-- Compatibility of `globularEquivEndMonoidal` with the right unitor. -/
theorem globularEquivEndMonoidal_rightUnitor {a b : LooseBicat D} (m : a ⟶ b) :
    globularEquivEndMonoidal (m ≫ 𝟙 b) m (Bicategory.rightUnitor m).hom =
      eqToHom (by
        rw [LooseBicat.comp_def, LooseBicat.id_def,
          looseEquivEndMonoidal_looseComp, looseEquivEndMonoidal_looseId]
        -- Loose composition and identity in MonoidalDouble compute to tensor and its unit.
        rfl) ≫
        (Bicategory.rightUnitor
          (a := (⟨MonoidalDouble.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
            LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
          (b := ⟨MonoidalDouble.star _⟩) (looseEquivEndMonoidal a.obj b.obj m)).hom := by
  obtain ⟨xa⟩ := a; obtain ⟨xb⟩ := b
  obtain rfl := Unique.eq_default xa
  obtain rfl := Unique.eq_default xb
  symm
  refine eq_of_heq ((eqToHom_comp_heq_iff _ _ _).2 (heq_of_eq ?_))
  simp only [globularEquivEndMonoidal_default, LooseBicat.rightUnitor_hom]
  rw [MonoidalDouble.rightUnitor_def.{u, w, x}
    (C := EndMonoidal (⟨default⟩ : LooseBicat D))]
  exact endMonoidal_rightUnitor_hom (D := D) m

/-- Compatibility of `globularEquivEndMonoidal` with the associator. -/
theorem globularEquivEndMonoidal_associator {a b c d : LooseBicat D}
    (m : a ⟶ b) (n : b ⟶ c) (p : c ⟶ d) :
    globularEquivEndMonoidal ((m ≫ n) ≫ p) (m ≫ n ≫ p)
        (Bicategory.associator m n p).hom =
      eqToHom (by
        simp only [LooseBicat.comp_def, looseEquivEndMonoidal_looseComp]
        -- Loose composition in MonoidalDouble computes to tensor.
        rfl) ≫
        (Bicategory.associator
          (a := (⟨MonoidalDouble.star (EndMonoidal (⟨default⟩ : LooseBicat D))⟩ :
            LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))))
          (b := ⟨MonoidalDouble.star _⟩) (c := ⟨MonoidalDouble.star _⟩)
          (d := ⟨MonoidalDouble.star _⟩)
          (looseEquivEndMonoidal a.obj b.obj m)
          (looseEquivEndMonoidal b.obj c.obj n)
          (looseEquivEndMonoidal c.obj d.obj p)).hom ≫
          eqToHom (by
        simp only [LooseBicat.comp_def, looseEquivEndMonoidal_looseComp]
        -- Loose composition in MonoidalDouble computes to tensor.
        rfl) := by
  obtain ⟨xa⟩ := a; obtain ⟨xb⟩ := b; obtain ⟨xc⟩ := c; obtain ⟨xd⟩ := d
  obtain rfl := Unique.eq_default xa
  obtain rfl := Unique.eq_default xb
  obtain rfl := Unique.eq_default xc
  obtain rfl := Unique.eq_default xd
  symm
  refine ((conj_eqToHom_iff_heq' _ _ _ _).2 (heq_of_eq ?_).symm).symm
  simp only [globularEquivEndMonoidal_default, LooseBicat.associator_hom]
  rw [MonoidalDouble.associator_def.{u, w, x}
    (C := EndMonoidal (⟨default⟩ : LooseBicat D))]
  exact endMonoidal_associator_hom (D := D) m n p

variable [Quiver.IsThin D]

/-- Identify cells of a one-object thin pseudo double category `D` with morphisms of
`EndMonoidal (⟨default⟩ : LooseBicat D)`. -/
def cellEquivEndMonoidal {a b c d : D} (m : Loose a b) (n : Loose c d)
    (f : a ⟶ c) (g : b ⟶ d) :
    Cell m n f g ≃ (looseEquivEndMonoidal a b m ⟶ looseEquivEndMonoidal c d n) :=
  Equiv.cast (by
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    obtain rfl := Unique.eq_default c
    obtain rfl := Unique.eq_default d
    obtain rfl : f = 𝟙 default := Subsingleton.elim _ _
    obtain rfl : g = 𝟙 default := Subsingleton.elim _ _
    rfl)

@[simp]
theorem cellEquivEndMonoidal_default {m n : Loose (default : D) default}
    (α : Cell m n (𝟙 default) (𝟙 default)) :
    cellEquivEndMonoidal m n (𝟙 default) (𝟙 default) α = α :=
  (rfl)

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
  exact ((conj_eqToHom_iff_heq' _ _ _ _).2 (heq_of_eq (endMonoidal_tensorHom α β)).symm).symm

@[simp]
theorem cellEquivEndMonoidal_leftUnitor {a b : D} (m : Loose a b) :
    cellEquivEndMonoidal (looseId a ⊙ m) m (𝟙 a) (𝟙 b) (leftUnitor m) =
      eqToHom (by simp) ≫ (λ_ (looseEquivEndMonoidal a b m)).hom := by
  obtain rfl := Unique.eq_default a
  obtain rfl := Unique.eq_default b
  symm
  exact eq_of_heq ((eqToHom_comp_heq_iff _ _ _).2 (heq_of_eq (endMonoidal_leftUnitor_hom m)))

@[simp]
theorem cellEquivEndMonoidal_rightUnitor {a b : D} (m : Loose a b) :
    cellEquivEndMonoidal (m ⊙ looseId b) m (𝟙 a) (𝟙 b) (rightUnitor m) =
      eqToHom (by simp) ≫ (ρ_ (looseEquivEndMonoidal a b m)).hom := by
  obtain rfl := Unique.eq_default a
  obtain rfl := Unique.eq_default b
  symm
  exact eq_of_heq ((eqToHom_comp_heq_iff _ _ _).2 (heq_of_eq (endMonoidal_rightUnitor_hom m)))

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
  exact ((conj_eqToHom_iff_heq' _ _ _ _).2 (heq_of_eq (endMonoidal_associator_hom m n p)).symm).symm

end TransportEquiv

section RoundTrip

variable (D)

/-- The strict pseudofunctor from `LooseBicat D` to
`LooseBicat (MonoidalDouble (EndMonoidal (⟨default⟩ : LooseBicat D)))`. -/
@[expose]
def toMonoidalDoubleBicat :
    StrictPseudofunctor (LooseBicat D)
      (LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))) :=
  StrictPseudofunctor.mk' {
    obj _ := ⟨MonoidalDouble.star _⟩
    map {a b} m := looseEquivEndMonoidal a.obj b.obj m
    map₂ {a b} {m n} α := globularEquivEndMonoidal m n α
    map₂_id {a b} m := by
      obtain ⟨xa⟩ := a
      obtain ⟨xb⟩ := b
      obtain rfl := Unique.eq_default xa
      obtain rfl := Unique.eq_default xb
      exact (LooseHom.id_def (D := MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))
        (looseEquivEndMonoidal default default m)).symm
    map₂_comp {a b} {m n p} α β := by
      obtain ⟨xa⟩ := a
      obtain ⟨xb⟩ := b
      obtain rfl := Unique.eq_default xa
      obtain rfl := Unique.eq_default xb
      exact (LooseHom.comp_def (D := MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))
        (globularEquivEndMonoidal m n α) (globularEquivEndMonoidal n p β)).symm
    map_id a := looseEquivEndMonoidal_looseId a.obj
    map_comp {a b c} m n := looseEquivEndMonoidal_looseComp m n
    map₂_whisker_left {a b c} m {n n'} α := globularEquivEndMonoidal_whiskerLeft m α
    map₂_whisker_right {a b c} {m m'} α n := globularEquivEndMonoidal_whiskerRight α n
    map₂_left_unitor {a b} m := globularEquivEndMonoidal_leftUnitor m
    map₂_right_unitor {a b} m := globularEquivEndMonoidal_rightUnitor m
    map₂_associator {a b c d} m n p := globularEquivEndMonoidal_associator m n p }

/-- The inverse strict pseudofunctor from
`LooseBicat (MonoidalDouble (EndMonoidal (⟨default⟩ : LooseBicat D)))` to `LooseBicat D`. -/
@[expose]
def ofMonoidalDoubleBicat :
    StrictPseudofunctor
      (LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D))))
      (LooseBicat D) :=
  StrictPseudofunctor.mk' {
    obj _ := ⟨default⟩
    map m := m
    map₂ α := α
    map₂_id {a b} m :=
      (LooseHom.id_def (D := MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))
        (a := a.obj) (b := b.obj) m).trans
        (MonoidalDouble.cellId_def (C := EndMonoidal (⟨default⟩ : LooseBicat D)) m)
    map₂_comp {a b} {m n p} α β :=
      (LooseHom.comp_def (D := MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))
        (a := a.obj) (b := b.obj) α β).trans
        (MonoidalDouble.vcomp_def (C := EndMonoidal (⟨default⟩ : LooseBicat D)) α β rfl rfl)
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left {a b c} m {n n'} α := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, LooseBicat.whiskerLeft_def,
        Globular.whiskerLeft_def, MonoidalDouble.hcomp_def, MonoidalDouble.cellId_def,
        endMonoidal_tensorHom]
      exact congrArg (fun x ↦ hcomp x α) (LooseHom.id_def (a := (default : D)) (b := default) m)
    map₂_whisker_right {a b c} {m m'} α n := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, LooseBicat.whiskerRight_def,
        Globular.whiskerRight_def, MonoidalDouble.hcomp_def, MonoidalDouble.cellId_def,
        endMonoidal_tensorHom]
      exact congrArg (fun x ↦ hcomp α x) (LooseHom.id_def (a := (default : D)) (b := default) n)
    map₂_left_unitor {a b} m := by
      simp [LooseBicat.leftUnitor_hom, MonoidalDouble.leftUnitor_def,
        endMonoidal_leftUnitor_hom (D := D) (a := default)]
    map₂_right_unitor {a b} m := by
      simp [LooseBicat.rightUnitor_hom, MonoidalDouble.rightUnitor_def,
        endMonoidal_rightUnitor_hom (D := D) (a := default)]
    map₂_associator {a b c d} m n p := by
      simp [LooseBicat.associator_hom, MonoidalDouble.associator_def,
        endMonoidal_associator_hom (D := D) (a := default)] }

@[simp]
theorem toMonoidalDoubleBicat_obj (a : LooseBicat D) :
    (toMonoidalDoubleBicat D).obj a = ⟨MonoidalDouble.star _⟩ :=
  (rfl)

@[simp]
theorem toMonoidalDoubleBicat_map {a b : LooseBicat D} (m : a ⟶ b) :
    (toMonoidalDoubleBicat D).map m = looseEquivEndMonoidal a.obj b.obj m :=
  (rfl)

@[simp]
theorem toMonoidalDoubleBicat_map₂ {a b : LooseBicat D} {m n : a ⟶ b} (α : m ⟶ n) :
    (toMonoidalDoubleBicat D).map₂ α = globularEquivEndMonoidal m n α :=
  (rfl)

@[simp]
theorem ofMonoidalDoubleBicat_obj
    (a : LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))) :
    (ofMonoidalDoubleBicat D).obj a = ⟨default⟩ :=
  (rfl)

@[simp]
theorem ofMonoidalDoubleBicat_map
    {a b : LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))} (m : a ⟶ b) :
    (ofMonoidalDoubleBicat D).map m = m :=
  (rfl)

@[simp]
theorem ofMonoidalDoubleBicat_map₂
    {a b : LooseBicat (MonoidalDouble.{u} (EndMonoidal (⟨default⟩ : LooseBicat D)))}
    {m n : a ⟶ b} (α : m ⟶ n) :
    (ofMonoidalDoubleBicat D).map₂ α = α :=
  (rfl)

@[simp]
theorem toMonoidalDoubleBicat_comp_ofMonoidalDoubleBicat :
    (toMonoidalDoubleBicat D).comp (ofMonoidalDoubleBicat D) = StrictPseudofunctor.id _ :=
  -- Projection equations leave reflexive HEq goals: both maps retain the underlying cell.
  StrictPseudofunctor.hext (fun a ↦ congrArg LooseBicat.mk (Unique.eq_default a.obj).symm)
    (fun {a b} m ↦ by
      obtain ⟨xa⟩ := a
      obtain ⟨xb⟩ := b
      obtain rfl := Unique.eq_default xa
      obtain rfl := Unique.eq_default xb
      simp only [StrictPseudofunctor.comp_map, toMonoidalDoubleBicat_map,
        looseEquivEndMonoidal_default, ofMonoidalDoubleBicat_map, StrictPseudofunctor.id_map]
      exact .rfl)
    (fun {a b} {m n} α ↦ by
      obtain ⟨xa⟩ := a
      obtain ⟨xb⟩ := b
      obtain rfl := Unique.eq_default xa
      obtain rfl := Unique.eq_default xb
      simp only [StrictPseudofunctor.comp_map₂, toMonoidalDoubleBicat_map₂,
        globularEquivEndMonoidal_default, StrictPseudofunctor.id_map₂]
      exact .rfl)

@[simp]
theorem ofMonoidalDoubleBicat_comp_toMonoidalDoubleBicat :
    (ofMonoidalDoubleBicat D).comp (toMonoidalDoubleBicat D) = StrictPseudofunctor.id _ :=
  -- Projection equations leave reflexive HEq goals: both maps retain the underlying cell.
  StrictPseudofunctor.hext (fun a ↦ congrArg LooseBicat.mk (Unique.eq_default a.obj).symm)
    (fun {a b} m ↦ by
      obtain ⟨⟨⟨⟨⟩⟩⟩⟩ := a
      obtain ⟨⟨⟨⟨⟩⟩⟩⟩ := b
      simp; rfl)
    (fun {a b} {m n} α ↦ by
      obtain ⟨⟨⟨⟨⟩⟩⟩⟩ := a
      obtain ⟨⟨⟨⟨⟩⟩⟩⟩ := b
      simp only [StrictPseudofunctor.comp_map₂, ofMonoidalDoubleBicat_map₂,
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

/-- Every boundary has one cell, so all pseudo double category laws hold. -/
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

/-- Every boundary has one cell, so all pseudo double category laws hold. -/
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

/-- Equality of tight frames is preserved by composition and supplies all coherence cells. -/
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
instance SingleObjDiag.subsingletonCell {M : Type u} [Monoid M]
    {a b c d : SingleObjDiag M} (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d) :
    Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton (PLift (f = g)))

/-- Equality of tight frames is preserved by composition and supplies all coherence cells. -/
instance : PseudoDoubleCategory.{0, u, 0, 0} (SingleObjDiag M) where
  id_vcomp _ := Subsingleton.elim _ _
  vcomp_id _ := Subsingleton.elim _ _
  vcomp_assoc _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  unitCell_id _ := Subsingleton.elim _ _
  unitCell_comp _ _ _ := Subsingleton.elim _ _
  hcomp_cellId _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ _ _ _ := Subsingleton.elim _ _
  leftUnitor_vcomp_inv _ := Subsingleton.elim _ _
  leftUnitorInv_vcomp _ := Subsingleton.elim _ _
  rightUnitor_vcomp_inv _ := Subsingleton.elim _ _
  rightUnitorInv_vcomp _ := Subsingleton.elim _ _
  associator_vcomp_inv _ _ _ := Subsingleton.elim _ _
  associatorInv_vcomp _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- Any two morphisms in `EndMonoidal` of `LooseBicat (SingleObjDiag M)` are equal. -/
theorem singleObjDiag_endHom_eq {M : Type u} [Monoid M]
    {X Y : EndMonoidal (⟨⟨SingleObj.star M⟩⟩ : LooseBicat (SingleObjDiag M))} (α β : X ⟶ Y) :
    α = β :=
  (SingleObjDiag.subsingletonCell
    (X : Loose (⟨SingleObj.star M⟩ : SingleObjDiag M) ⟨SingleObj.star M⟩)
    (Y : Loose (⟨SingleObj.star M⟩ : SingleObjDiag M) ⟨SingleObj.star M⟩) (𝟙 _) (𝟙 _)).elim α β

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

/-- The equivalence of globular endomorphism categories preserves their monoidal structures. -/
instance : (singleObjFullDiagEndEquivalence M).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ singleObjDiag_endHom_eq _ _
      μIso_hom_natural_right := fun _ _ ↦ singleObjDiag_endHom_eq _ _
      associativity := fun _ _ _ ↦ singleObjDiag_endHom_eq _ _
      left_unitality := fun _ ↦ singleObjDiag_endHom_eq _ _
      right_unitality := fun _ ↦ singleObjDiag_endHom_eq _ _ }

/-- The full example has a cell over every frame `(f, 𝟙)`. -/
theorem singleObjFull_cell_nonempty
    (f : (⟨SingleObj.star M⟩ : SingleObjFull M) ⟶ ⟨SingleObj.star M⟩) :
    Nonempty (Cell (D := SingleObjFull M)
      (a := ⟨SingleObj.star M⟩) (b := ⟨SingleObj.star M⟩)
      (c := ⟨SingleObj.star M⟩) (d := ⟨SingleObj.star M⟩)
      PUnit.unit PUnit.unit f (𝟙 (⟨SingleObj.star M⟩ : SingleObjFull M))) :=
  ⟨PUnit.unit⟩

/-- The diagonal example has no cell over `(f, 𝟙)` when `f` is not the identity. -/
theorem singleObjDiag_cell_isEmpty_of_ne
    {f : (⟨SingleObj.star M⟩ : SingleObjDiag M) ⟶ ⟨SingleObj.star M⟩} (hf : f ≠ 𝟙 _) :
    IsEmpty (Cell (D := SingleObjDiag M)
      (a := ⟨SingleObj.star M⟩) (b := ⟨SingleObj.star M⟩)
      (c := ⟨SingleObj.star M⟩) (d := ⟨SingleObj.star M⟩)
      PUnit.unit PUnit.unit f (𝟙 (⟨SingleObj.star M⟩ : SingleObjDiag M))) :=
  ⟨fun α ↦ hf α.down⟩

/-- When `M` has a non-identity element `f`, `SingleObjFull M` and `SingleObjDiag M` have
monoidally equivalent globular `EndMonoidal` categories, but the cell types over
the frame `(f, 𝟙)` admit no bijection: the former is nonempty and the latter empty. -/
theorem isEmpty_cell_equiv_singleObjFull_singleObjDiag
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
gives non-bijective cell types over `(0, 𝟙)` in `SingleObjFull ℕ` and `SingleObjDiag ℕ`. -/
theorem isEmpty_cell_equiv_singleObjFull_singleObjDiag_nat :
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
  isEmpty_cell_equiv_singleObjFull_singleObjDiag ℕ (by simp [SingleObj.id_as_one])

end TauCeti
