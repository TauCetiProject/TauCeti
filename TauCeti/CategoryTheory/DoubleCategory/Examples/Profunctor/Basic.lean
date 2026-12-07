/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ULift
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Profunctor.Bicategory
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso
public import TauCeti.CategoryTheory.Profunctor.Examples
public import TauCeti.CategoryTheory.Profunctor.Framed

/-!
# The pseudo double category of profunctors

This file constructs the pseudo double category `TauCeti.ProfDbl.{u}` of categories, functors,
and profunctors:

* **Tight objects and arrows**: `TauCeti.ProfDbl.{u}` is a one-field wrapper around `Cat.{u, u}`,
  so its tight category is `Cat.{u, u}` (categories and functors).
* **Loose arrows (proarrows)**: `Loose C D` is `Profunctor.{u} C D` (`C ⥤ Dᵒᵖ ⥤ Type u`), with
  loose identity `Profunctor.id` and loose composition `P.comp Q` in diagrammatic order.
  Under this orientation, `Functor.toProfunctor` is the companion of a functor and
  `Functor.toProfunctorRev` is its conjoint.
* **Cells**: a cell `Cell P Q F G` with frames `(F, G)` is a natural transformation
  `P ⟶ Q.whiskerLeft₂ (toFunctor F) (toFunctor G)`, composed tightly via `Profunctor.framedVComp`
  and loosely via `Profunctor.framedHComp`.

## Main declarations

* `TauCeti.ProfDbl` and `TauCeti.ProfDbl.instPseudoDoubleCategory`: the pseudo double category of
  categories, functors, and profunctors.
* `TauCeti.ProfDbl.toProfCat` and `TauCeti.ProfDbl.ofProfCat`: mutually inverse strict
  pseudofunctors identifying `LooseBicat ProfDbl.{u}` with Mathlib's `ProfCat.{u, u}`.
* `TauCeti.ProfDbl.unitBoundaryCellEquiv`: bijection between
  `Cell (looseId C) (looseId D) F G` and natural transformations `toFunctor G ⟶ toFunctor F`,
  compatible with tight composition.
* `TauCeti.ProfDbl.not_subsingleton_globular_id_singleObj_multiplicative_nat` and
  `TauCeti.ProfDbl.not_forall_subsingleton_cell`: non-flatness witnesses from the nontrivial
  center of `Multiplicative ℕ`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Examples 2.5 (TAC 2.5) and 2.6 (arXiv 2.6).
-/

public section

universe u

open _root_.CategoryTheory

namespace TauCeti

open PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Objects and tight category -/

/-- The objects of the pseudo double category of profunctors: categories in `Cat.{u, u}`. -/
@[ext]
structure ProfDbl : Type (u + 1) where
  /-- Constructor from a bundled category in `Cat.{u, u}`. -/
  ofCat ::
  /-- The underlying bundled category. -/
  toCat : Cat.{u, u}

namespace ProfDbl

/-- Construct an object of `ProfDbl.{u}` from a category `C : Type u`. -/
@[expose, implicit_reducible]
def of (C : Type u) [Category.{u} C] : ProfDbl.{u} :=
  ⟨Cat.of C⟩

instance : CoeSort ProfDbl.{u} (Type u) :=
  ⟨fun C => C.toCat⟩

instance str (C : ProfDbl.{u}) : Category.{u} C :=
  C.toCat.str

theorem of_coe (C : Type u) [Category.{u} C] : ((of C : ProfDbl.{u}) : Type u) = C := (rfl)

@[simp]
theorem toCat_of (C : Type u) [Category.{u} C] : (of C).toCat = Cat.of C := (rfl)

@[simp]
theorem of_toCat (C : ProfDbl.{u}) : of C = C := (rfl)

/-- The tight category of `ProfDbl.{u}`, induced from `Cat.{u, u}`. -/
instance instCategory : Category.{u} ProfDbl.{u} :=
  inferInstanceAs (Category (InducedCategory Cat.{u, u} ProfDbl.toCat))

/-- Tight morphisms in `ProfDbl` are determined by their underlying `Cat` morphisms. -/
@[ext]
theorem hom_ext' {C D : ProfDbl.{u}} {F G : C ⟶ D} (h : F.hom = G.hom) : F = G :=
  InducedCategory.hom_ext h

/-- Extract the underlying functor of a tight morphism in `ProfDbl`.
The body is exposed so `toFunctor F` computes in `Cell` signatures. -/
@[expose]
def toFunctor {C D : ProfDbl.{u}} (F : C ⟶ D) : C ⥤ D :=
  F.hom.toFunctor

/-- Package a functor as a tight morphism in `ProfDbl`.
The body is exposed so `homMk F` computes in `Cell` signatures. -/
@[expose]
def homMk {C D : ProfDbl.{u}} (F : C ⥤ D) : C ⟶ D :=
  InducedCategory.homMk F.toCatHom

/-- Tight morphisms in `ProfDbl` are equal when their underlying functors are equal. -/
@[ext]
theorem hom_ext {C D : ProfDbl.{u}} {F G : C ⟶ D} (h : toFunctor F = toFunctor G) : F = G :=
  InducedCategory.hom_ext (Cat.ext h)

@[simp]
theorem toFunctor_id (C : ProfDbl.{u}) : toFunctor (𝟙 C : C ⟶ C) = 𝟭 C := (rfl)

@[simp]
theorem toFunctor_comp {C D E : ProfDbl.{u}} (F : C ⟶ D) (G : D ⟶ E) :
    toFunctor (F ≫ G) = toFunctor F ⋙ toFunctor G := (rfl)

@[simp]
theorem toFunctor_homMk {C D : ProfDbl.{u}} (F : C ⥤ D) : toFunctor (homMk F) = F := (rfl)

@[simp]
theorem homMk_toFunctor {C D : ProfDbl.{u}} (F : C ⟶ D) : homMk (toFunctor F) = F := (rfl)

@[simp]
theorem homMk_id (C : ProfDbl.{u}) : homMk (𝟭 C) = (𝟙 C : C ⟶ C) := (rfl)

@[simp]
theorem homMk_comp {C D E : ProfDbl.{u}} (F : C ⥤ D) (G : D ⥤ E) :
    homMk (F ⋙ G) = homMk F ≫ homMk G := (rfl)

@[simp]
theorem homMk_inj {C D : ProfDbl.{u}} {F G : C ⥤ D} : homMk F = homMk G ↔ F = G :=
  ⟨congrArg toFunctor, fun h => congrArg homMk h⟩

/-- The underlying-category functor `ProfDbl.{u} ⥤ Cat.{u, u}` on tight categories. -/
@[expose]
def toCatFunctor : ProfDbl.{u} ⥤ Cat.{u, u} :=
  inducedFunctor ProfDbl.toCat

/-- The inclusion functor `Cat.{u, u} ⥤ ProfDbl.{u}` on tight categories. -/
@[expose]
def ofCatFunctor : Cat.{u, u} ⥤ ProfDbl.{u} where
  obj C := ofCat C
  map F := InducedCategory.homMk F

@[simp]
theorem toCatFunctor_obj (C : ProfDbl.{u}) : toCatFunctor.obj C = C.toCat := (rfl)

@[simp]
theorem toCatFunctor_map {C D : ProfDbl.{u}} (F : C ⟶ D) : toCatFunctor.map F = F.hom := (rfl)

@[simp]
theorem ofCatFunctor_obj (C : Cat.{u, u}) : ofCatFunctor.obj C = ofCat C := (rfl)

@[simp]
theorem ofCatFunctor_map {C D : Cat.{u, u}} (F : C ⟶ D) :
    ofCatFunctor.map F = InducedCategory.homMk F := (rfl)

/-- Strict isomorphism of categories identifying the tight category of `ProfDbl.{u}` with
`Cat.{u, u}`. -/
def isoCat : IsoCat ProfDbl.{u} Cat.{u, u} where
  functor := toCatFunctor
  inverse := ofCatFunctor
  unit_eq := Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  counit_eq := Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

/-- Equivalence between the tight category of `ProfDbl.{u}` and `Cat.{u, u}`. -/
def categoryEquivalence : ProfDbl.{u} ≌ Cat.{u, u} :=
  isoCat.toEquivalence

@[simp]
theorem categoryEquivalence_functor :
    (categoryEquivalence.{u}).functor = toCatFunctor := (rfl)

@[simp]
theorem categoryEquivalence_inverse :
    (categoryEquivalence.{u}).inverse = ofCatFunctor := (rfl)

end ProfDbl

/-! ### Pseudo double category structure -/

section Struct

/-- The operations of the pseudo double category of profunctors on `ProfDbl.{u}`:
loose arrows are Mathlib profunctors `Profunctor.{u} C D` composed via `Profunctor.comp`, and
cells with frames `(F, G)` are natural transformations
`P ⟶ Q.whiskerLeft₂ (ProfDbl.toFunctor F) (ProfDbl.toFunctor G)`.
-/
instance ProfDbl.instPseudoDoubleCategoryStruct :
    PseudoDoubleCategoryStruct.{u + 1, u, u + 1, u} ProfDbl.{u} where
  Loose C D := Profunctor.{u} C D
  Cell P Q F G := P ⟶ Q.whiskerLeft₂ (ProfDbl.toFunctor F) (ProfDbl.toFunctor G)
  looseId _ := Profunctor.id
  looseComp P Q := P.comp Q
  cellId P := Profunctor.framedId P
  vcomp α β hf hg := Profunctor.framedVComp α β
    (congrArg ProfDbl.toFunctor hf) (congrArg ProfDbl.toFunctor hg)
  unitCell F := (ProfDbl.toFunctor F).profunctorUnitMap
  hcomp α β := Profunctor.framedHComp α β
  leftUnitor P := P.leftUnitor.hom ≫ P.whiskerLeft₂IdIso.inv
  leftUnitorInv P := P.leftUnitor.inv ≫ (Profunctor.id.comp P).whiskerLeft₂IdIso.inv
  rightUnitor P := P.rightUnitor.hom ≫ P.whiskerLeft₂IdIso.inv
  rightUnitorInv P := P.rightUnitor.inv ≫ (P.comp Profunctor.id).whiskerLeft₂IdIso.inv
  associator P Q R := (P.associator Q R).hom ≫ (P.comp (Q.comp R)).whiskerLeft₂IdIso.inv
  associatorInv P Q R := (P.associator Q R).inv ≫ ((P.comp Q).comp R).whiskerLeft₂IdIso.inv

end Struct

namespace ProfDbl

section Operations

@[simp]
theorem looseId_eq (C : ProfDbl.{u}) :
    (looseId C : Loose C C) = Profunctor.id := (rfl)

@[simp]
theorem looseComp_eq {C D E : ProfDbl.{u}} (P : Loose C D) (Q : Loose D E) :
    P ⊙ Q = Profunctor.comp (P : Profunctor.{u} C D) Q := (rfl)

theorem cellId_eq {C D : ProfDbl.{u}} (P : Loose C D) :
    (cellId P : Globular P P) = Profunctor.framedId (P : Profunctor.{u} C D) := (rfl)

theorem vcomp_eq {C₀ D₀ C₁ D₁ C₂ D₂ : ProfDbl.{u}}
    {P₀ : Loose C₀ D₀} {P₁ : Loose C₁ D₁} {P₂ : Loose C₂ D₂}
    {F₁ : C₀ ⟶ C₁} {G₁ : D₀ ⟶ D₁} {F₂ : C₁ ⟶ C₂} {G₂ : D₁ ⟶ D₂}
    {F₃ : C₀ ⟶ C₂} {G₃ : D₀ ⟶ D₂}
    (α : Cell P₀ P₁ F₁ G₁) (β : Cell P₁ P₂ F₂ G₂)
    (hF : F₁ ≫ F₂ = F₃) (hG : G₁ ≫ G₂ = G₃) :
    vcomp α β hF hG =
      Profunctor.framedVComp α β (congrArg toFunctor hF) (congrArg toFunctor hG) := (rfl)

theorem unitCell_eq {C D : ProfDbl.{u}} (F : C ⟶ D) :
    (unitCell F : Cell (looseId C) (looseId D) F F) = (toFunctor F).profunctorUnitMap := (rfl)

theorem hcomp_eq {C₀ C₁ C₂ D₀ D₁ D₂ : ProfDbl.{u}}
    {P : Loose C₀ C₁} {P' : Loose C₁ C₂} {Q : Loose D₀ D₁} {Q' : Loose D₁ D₂}
    {F : C₀ ⟶ D₀} {G : C₁ ⟶ D₁} {H : C₂ ⟶ D₂}
    (α : Cell P Q F G) (β : Cell P' Q' G H) :
    hcomp α β = Profunctor.framedHComp α β := (rfl)

@[simp]
theorem leftUnitor_eq {C D : ProfDbl.{u}} (P : Loose C D) :
    (leftUnitor P : Globular (looseId C ⊙ P) P) =
      (P : Profunctor.{u} C D).leftUnitor.hom ≫
        (P : Profunctor.{u} C D).whiskerLeft₂IdIso.inv := (rfl)

@[simp]
theorem leftUnitorInv_eq {C D : ProfDbl.{u}} (P : Loose C D) :
    (leftUnitorInv P : Globular P (looseId C ⊙ P)) =
      (P : Profunctor.{u} C D).leftUnitor.inv ≫
        (Profunctor.id.comp (P : Profunctor.{u} C D)).whiskerLeft₂IdIso.inv := (rfl)

@[simp]
theorem rightUnitor_eq {C D : ProfDbl.{u}} (P : Loose C D) :
    (rightUnitor P : Globular (P ⊙ looseId D) P) =
      (P : Profunctor.{u} C D).rightUnitor.hom ≫
        (P : Profunctor.{u} C D).whiskerLeft₂IdIso.inv := (rfl)

@[simp]
theorem rightUnitorInv_eq {C D : ProfDbl.{u}} (P : Loose C D) :
    (rightUnitorInv P : Globular P (P ⊙ looseId D)) =
      (P : Profunctor.{u} C D).rightUnitor.inv ≫
        ((P : Profunctor.{u} C D).comp Profunctor.id).whiskerLeft₂IdIso.inv := (rfl)

@[simp]
theorem associator_eq {A B C D : ProfDbl.{u}}
    (P : Loose A B) (Q : Loose B C) (R : Loose C D) :
    (associator P Q R : Globular ((P ⊙ Q) ⊙ R) (P ⊙ (Q ⊙ R))) =
      ((P : Profunctor.{u} A B).associator Q R).hom ≫
        ((P : Profunctor.{u} A B).comp
          (Profunctor.comp (Q : Profunctor.{u} B C) R)).whiskerLeft₂IdIso.inv :=
  (rfl)

@[simp]
theorem associatorInv_eq {A B C D : ProfDbl.{u}}
    (P : Loose A B) (Q : Loose B C) (R : Loose C D) :
    (associatorInv P Q R : Globular (P ⊙ (Q ⊙ R)) ((P ⊙ Q) ⊙ R)) =
      ((P : Profunctor.{u} A B).associator Q R).inv ≫
        ((Profunctor.comp (P : Profunctor.{u} A B) Q).comp R).whiskerLeft₂IdIso.inv :=
  (rfl)

/-- Cells in `ProfDbl` are determined by their components as natural transformations. -/
@[ext]
theorem cell_ext {C D C' D' : ProfDbl.{u}} {P : Loose C D} {Q : Loose C' D'}
    {F : C ⟶ C'} {G : D ⟶ D'} {α β : Cell P Q F G}
    (h : ∀ (X : C) (Y : Dᵒᵖ) (p : ((P : Profunctor.{u} C D).obj X).obj Y),
      (α.app X).app Y p = (β.app X).app Y p) : α = β := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext Y
  exact ConcreteCategory.hom_ext _ _ (h X Y)

end Operations

/-! ### Globular cells and natural transformations -/

section Globular

/-- View a natural transformation `P ⟶ Q` of profunctors as a globular cell in `ProfDbl`. -/
def globularOfNatTrans {C D : ProfDbl.{u}} {P Q : Profunctor.{u} C D} (φ : P ⟶ Q) :
    Globular (D := ProfDbl.{u}) P Q :=
  φ ≫ Q.whiskerLeft₂IdIso.inv

/-- Extract the underlying natural transformation `P ⟶ Q` from a globular cell in `ProfDbl`. -/
def natTransOfGlobular {C D : ProfDbl.{u}} {P Q : Profunctor.{u} C D}
    (α : Globular (D := ProfDbl.{u}) P Q) : P ⟶ Q :=
  (α : P ⟶ Q.whiskerLeft₂ (𝟭 C) (𝟭 D)) ≫ Q.whiskerLeft₂IdIso.hom

/-- Equivalence between globular cells in `ProfDbl` and natural transformations of profunctors. -/
def globularEquiv {C D : ProfDbl.{u}} (P Q : Profunctor.{u} C D) :
    Globular (D := ProfDbl.{u}) P Q ≃ (P ⟶ Q) where
  toFun := natTransOfGlobular
  invFun := globularOfNatTrans
  left_inv α := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext Y
    apply ConcreteCategory.hom_ext
    intro p
    dsimp only [globularOfNatTrans, natTransOfGlobular]
    erw [NatTrans.comp_app_app_apply, NatTrans.comp_app_app_apply,
      Profunctor.whiskerLeft₂IdIso_hom_app_app_apply,
      Profunctor.whiskerLeft₂IdIso_inv_app_app_apply]
    rfl
  right_inv φ := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext Y
    apply ConcreteCategory.hom_ext
    intro p
    dsimp only [globularOfNatTrans, natTransOfGlobular]
    erw [NatTrans.comp_app_app_apply, NatTrans.comp_app_app_apply,
      Profunctor.whiskerLeft₂IdIso_inv_app_app_apply,
      Profunctor.whiskerLeft₂IdIso_hom_app_app_apply]
    rfl

@[simp]
theorem globularEquiv_apply {C D : ProfDbl.{u}} {P Q : Profunctor.{u} C D}
    (α : Globular (D := ProfDbl.{u}) P Q) :
    globularEquiv P Q α = natTransOfGlobular α := (rfl)

@[simp]
theorem globularEquiv_symm_apply {C D : ProfDbl.{u}} {P Q : Profunctor.{u} C D} (φ : P ⟶ Q) :
    (globularEquiv P Q).symm φ = globularOfNatTrans φ := (rfl)

@[simp]
theorem globularOfNatTrans_app_app_apply {C D : ProfDbl.{u}} {P Q : Profunctor.{u} C D}
    (φ : P ⟶ Q) (X : C) (Y : Dᵒᵖ) (p : (P.obj X).obj Y) :
    ((globularOfNatTrans φ).app X).app Y p = (φ.app X).app Y p := by
  erw [NatTrans.comp_app_app_apply, Profunctor.whiskerLeft₂IdIso_inv_app_app_apply]

@[simp]
theorem natTransOfGlobular_app_app_apply {C D : ProfDbl.{u}} {P Q : Profunctor.{u} C D}
    (α : Globular (D := ProfDbl.{u}) P Q) (X : C) (Y : Dᵒᵖ) (p : (P.obj X).obj Y) :
    ((natTransOfGlobular α).app X).app Y p = (α.app X).app Y p := by
  erw [NatTrans.comp_app_app_apply, Profunctor.whiskerLeft₂IdIso_hom_app_app_apply]

@[simp]
theorem natTransOfGlobular_globularOfNatTrans {C D : ProfDbl.{u}} {P Q : Profunctor.{u} C D}
    (φ : P ⟶ Q) : natTransOfGlobular (globularOfNatTrans φ) = φ :=
  (globularEquiv P Q).apply_symm_apply φ

@[simp]
theorem globularOfNatTrans_natTransOfGlobular {C D : ProfDbl.{u}} {P Q : Profunctor.{u} C D}
    (α : Globular (D := ProfDbl.{u}) P Q) : globularOfNatTrans (natTransOfGlobular α) = α :=
  (globularEquiv P Q).symm_apply_apply α

@[simp]
theorem globularOfNatTrans_id {C D : ProfDbl.{u}} (P : Profunctor.{u} C D) :
    globularOfNatTrans (𝟙 P) = cellId (D := ProfDbl.{u}) P := by
  change 𝟙 P ≫ P.whiskerLeft₂IdIso.inv = Profunctor.framedId P
  rw [Category.id_comp]
  ext X Y p
  exact (Profunctor.whiskerLeft₂IdIso_inv_app_app_apply P X Y p).trans
    (Profunctor.framedId_app_app_apply P X Y p).symm

@[simp]
theorem globularOfNatTrans_comp {C D : ProfDbl.{u}} {P Q R : Profunctor.{u} C D}
    (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    vcomp (D := ProfDbl.{u}) (globularOfNatTrans φ) (globularOfNatTrans ψ)
        (Category.id_comp _) (Category.id_comp _) =
      globularOfNatTrans (φ ≫ ψ) := by
  dsimp only [globularOfNatTrans, vcomp_eq]
  exact (Profunctor.framedVComp_globular_left φ (ψ ≫ R.whiskerLeft₂IdIso.inv)).trans
    (Category.assoc φ ψ R.whiskerLeft₂IdIso.inv).symm

@[simp]
theorem natTransOfGlobular_id {C D : ProfDbl.{u}} (P : Profunctor.{u} C D) :
    natTransOfGlobular (cellId (D := ProfDbl.{u}) P) = 𝟙 P := by
  rw [← globularOfNatTrans_id, natTransOfGlobular_globularOfNatTrans]

@[simp]
theorem natTransOfGlobular_vcomp {C D : ProfDbl.{u}} {P Q R : Profunctor.{u} C D}
    (α : Globular (D := ProfDbl.{u}) P Q) (β : Globular (D := ProfDbl.{u}) Q R) :
    natTransOfGlobular
        (vcomp (D := ProfDbl.{u}) α β (Category.id_comp _) (Category.id_comp _)) =
      natTransOfGlobular α ≫ natTransOfGlobular β := by
  have hα := globularOfNatTrans_natTransOfGlobular α
  have hβ := globularOfNatTrans_natTransOfGlobular β
  conv_lhs => rw [← hα, ← hβ, globularOfNatTrans_comp, natTransOfGlobular_globularOfNatTrans]

@[simp]
theorem hcomp_globularOfNatTrans_cellId {C D E : ProfDbl.{u}}
    {P P' : Profunctor.{u} C D} (φ : P ⟶ P') (Q : Profunctor.{u} D E) :
    hcomp (D := ProfDbl.{u}) (globularOfNatTrans φ) (cellId (D := ProfDbl.{u}) Q) =
      globularOfNatTrans (Profunctor.whiskerRight Q φ) := by
  refine Profunctor.comp_hom_ext fun X Y d p q => ?_
  erw [Profunctor.framedHComp_app_app_ι, NatTrans.comp_app_app_apply,
    Profunctor.whiskerLeft₂IdIso_inv_app_app_apply, Profunctor.whiskerRight_app_app_ι,
    NatTrans.comp_app_app_apply, Profunctor.whiskerLeft₂IdIso_inv_app_app_apply,
    Profunctor.framedId_app_app_apply]
  rfl

@[simp]
theorem hcomp_cellId_globularOfNatTrans {C D E : ProfDbl.{u}}
    (P : Profunctor.{u} C D) {Q Q' : Profunctor.{u} D E} (ψ : Q ⟶ Q') :
    hcomp (D := ProfDbl.{u}) (cellId (D := ProfDbl.{u}) P) (globularOfNatTrans ψ) =
      globularOfNatTrans (P.whiskerLeft ψ) := by
  refine Profunctor.comp_hom_ext fun X Y d p q => ?_
  erw [Profunctor.framedHComp_app_app_ι, NatTrans.comp_app_app_apply,
    Profunctor.whiskerLeft₂IdIso_inv_app_app_apply, Profunctor.whiskerLeft_app_app_ι,
    NatTrans.comp_app_app_apply, Profunctor.whiskerLeft₂IdIso_inv_app_app_apply,
    Profunctor.framedId_app_app_apply]
  rfl

theorem natTransOfGlobular_whiskerLeft {C D E : ProfDbl.{u}}
    (P : Profunctor.{u} C D) {Q Q' : Profunctor.{u} D E} (ψ : Q ⟶ Q') :
    natTransOfGlobular
        (hcomp (D := ProfDbl.{u}) (cellId (D := ProfDbl.{u}) P) (globularOfNatTrans ψ)) =
      P.whiskerLeft ψ := by
  rw [hcomp_cellId_globularOfNatTrans, natTransOfGlobular_globularOfNatTrans]

theorem natTransOfGlobular_whiskerRight {C D E : ProfDbl.{u}}
    {P P' : Profunctor.{u} C D} (φ : P ⟶ P') (Q : Profunctor.{u} D E) :
    natTransOfGlobular
        (hcomp (D := ProfDbl.{u}) (globularOfNatTrans φ) (cellId (D := ProfDbl.{u}) Q)) =
      Profunctor.whiskerRight Q φ := by
  rw [hcomp_globularOfNatTrans_cellId, natTransOfGlobular_globularOfNatTrans]

end Globular

/-! ### Lawful `PseudoDoubleCategory` instance -/

section Lawful

private theorem profDbl_pentagon {A B C D E : ProfDbl.{u}}
    (P : Loose A B) (Q : Loose B C) (R : Loose C D) (S : Loose D E) :
    vcomp
        (vcomp (hcomp (associator P Q R) (cellId S)) (associator P (Q ⊙ R) S)
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId P) (associator Q R S)) (Category.id_comp _) (Category.id_comp _) =
      vcomp (associator (P ⊙ Q) R S) (associator P Q (R ⊙ S))
        (Category.id_comp _) (Category.id_comp _) := by
  have h1 : associator P Q R =
      globularOfNatTrans ((P : Profunctor.{u} A B).associator Q R).hom := rfl
  have h2 : associator P (Q ⊙ R) S =
      globularOfNatTrans ((P : Profunctor.{u} A B).associator (Profunctor.comp Q R) S).hom := rfl
  have h3 : associator Q R S =
      globularOfNatTrans ((Q : Profunctor.{u} B C).associator R S).hom := rfl
  have h4 : associator (P ⊙ Q) R S =
      globularOfNatTrans ((Profunctor.comp (P : Profunctor.{u} A B) Q).associator R S).hom := rfl
  have h5 : associator P Q (R ⊙ S) =
      globularOfNatTrans ((P : Profunctor.{u} A B).associator Q (Profunctor.comp R S)).hom := rfl
  rw [h1, h2, h3, h4, h5]
  simp only [hcomp_globularOfNatTrans_cellId, hcomp_cellId_globularOfNatTrans,
    globularOfNatTrans_comp, Category.assoc]
  exact congrArg globularOfNatTrans (Profunctor.pentagon P Q R S)

private theorem profDbl_triangle {A B C : ProfDbl.{u}} (P : Loose A B) (Q : Loose B C) :
    vcomp (associator P (looseId B) Q) (hcomp (cellId P) (leftUnitor Q))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (rightUnitor P) (cellId Q) := by
  have h1 : associator P (looseId B) Q =
      globularOfNatTrans ((P : Profunctor.{u} A B).associator (Profunctor.id (C := B)) Q).hom := rfl
  have h2 : leftUnitor Q = globularOfNatTrans (Q : Profunctor.{u} B C).leftUnitor.hom := rfl
  have h3 : rightUnitor P = globularOfNatTrans (P : Profunctor.{u} A B).rightUnitor.hom := rfl
  rw [h1, h2, h3]
  simp only [hcomp_cellId_globularOfNatTrans, hcomp_globularOfNatTrans_cellId,
    globularOfNatTrans_comp]
  exact congrArg globularOfNatTrans (Profunctor.triangle P Q)

/-- `ProfDbl.{u}` is a lawful pseudo double category. -/
instance instPseudoDoubleCategory : PseudoDoubleCategory.{u + 1, u, u + 1, u} ProfDbl.{u} where
  id_vcomp α := Profunctor.framedId_framedVComp α
  vcomp_id α := Profunctor.framedVComp_framedId α
  vcomp_assoc α β γ _ _ _ _ _ _ _ _ := Profunctor.framedVComp_assoc α β γ _ _ _ _ _ _ _ _
  unitCell_id C := Functor.profunctorUnitMap_id C
  unitCell_comp F G h := Functor.framedVComp_profunctorUnitMap (toFunctor F) (toFunctor G) _
    (congrArg toFunctor h)
  hcomp_cellId P Q := Profunctor.framedHComp_framedId P Q
  interchange α α' β β' _ _ _ := Profunctor.framedHComp_framedVComp α α' β β' _ _ _
  leftUnitor_vcomp_inv P := by
    change vcomp (globularOfNatTrans (P : Profunctor.{u} _ _).leftUnitor.hom)
      (globularOfNatTrans (P : Profunctor.{u} _ _).leftUnitor.inv) _ _ = _
    rw [globularOfNatTrans_comp, Iso.hom_inv_id, globularOfNatTrans_id]
    rfl
  leftUnitorInv_vcomp P := by
    change vcomp (globularOfNatTrans (P : Profunctor.{u} _ _).leftUnitor.inv)
      (globularOfNatTrans (P : Profunctor.{u} _ _).leftUnitor.hom) _ _ = _
    rw [globularOfNatTrans_comp, Iso.inv_hom_id, globularOfNatTrans_id]
  rightUnitor_vcomp_inv P := by
    change vcomp (globularOfNatTrans (P : Profunctor.{u} _ _).rightUnitor.hom)
      (globularOfNatTrans (P : Profunctor.{u} _ _).rightUnitor.inv) _ _ = _
    rw [globularOfNatTrans_comp, Iso.hom_inv_id, globularOfNatTrans_id]
    rfl
  rightUnitorInv_vcomp P := by
    change vcomp (globularOfNatTrans (P : Profunctor.{u} _ _).rightUnitor.inv)
      (globularOfNatTrans (P : Profunctor.{u} _ _).rightUnitor.hom) _ _ = _
    rw [globularOfNatTrans_comp, Iso.inv_hom_id, globularOfNatTrans_id]
  associator_vcomp_inv P Q R := by
    change vcomp (globularOfNatTrans ((P : Profunctor.{u} _ _).associator Q R).hom)
      (globularOfNatTrans ((P : Profunctor.{u} _ _).associator Q R).inv) _ _ = _
    rw [globularOfNatTrans_comp, Iso.hom_inv_id, globularOfNatTrans_id]
    rfl
  associatorInv_vcomp P Q R := by
    change vcomp (globularOfNatTrans ((P : Profunctor.{u} _ _).associator Q R).inv)
      (globularOfNatTrans ((P : Profunctor.{u} _ _).associator Q R).hom) _ _ = _
    rw [globularOfNatTrans_comp, Iso.inv_hom_id, globularOfNatTrans_id]
    rfl
  leftUnitor_naturality α := Profunctor.framedVComp_leftUnitor_naturality α
  rightUnitor_naturality α := Profunctor.framedVComp_rightUnitor_naturality α
  associator_naturality α β γ := Profunctor.framedVComp_associator_naturality α β γ
  pentagon P Q R S := by exact profDbl_pentagon P Q R S
  triangle P Q := by exact profDbl_triangle P Q

end Lawful

/-! ### Comparison with `ProfCat` -/

section ProfCatComparison

open Profunctor

/-- Underlying `PrelaxFunctor` of `toProfCat`. -/
@[expose]
def toProfCatPrelax : PrelaxFunctor (LooseBicat ProfDbl.{u}) ProfCat.{u, u} where
  obj C := ProfCat.of C.obj
  map {C D} P := (P : Profunctor.{u} C.obj D.obj)
  map₂ {C D} {P Q} α :=
    natTransOfGlobular (P := (P : Profunctor.{u} C.obj D.obj))
      (Q := (Q : Profunctor.{u} C.obj D.obj)) α
  map₂_id {a b} P := by
    dsimp only [CategoryStruct.id, Bicategory.homCategory, LooseHom.category]
    rw [Globular.id_def]
    exact natTransOfGlobular_id P
  map₂_comp {a b} {P Q R} α β := by
    dsimp only [CategoryStruct.comp, Bicategory.homCategory, LooseHom.category]
    rw [Globular.comp_def]
    exact natTransOfGlobular_vcomp α β

/-- The strict pseudofunctor from `LooseBicat ProfDbl.{u}` to Mathlib's `ProfCat.{u, u}`,
identifying objects via `ProfDbl.toCat` and globular cells with natural transformations of
profunctors. -/
@[expose]
def toProfCat : StrictPseudofunctor (LooseBicat ProfDbl.{u}) ProfCat.{u, u} :=
  StrictPseudofunctor.mk'
    { toPrelaxFunctor := toProfCatPrelax.{u}
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := fun {a b c} P {Q Q'} α => by
        have h := natTransOfGlobular_whiskerLeft (P : Profunctor.{u} _ _) (natTransOfGlobular α)
        rw [globularOfNatTrans_natTransOfGlobular] at h
        dsimp only [toProfCatPrelax, ProfCat.bicategory_whiskerLeft]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def]
        exact h
      map₂_whisker_right := fun {a b c} {P P'} α R => by
        have h := natTransOfGlobular_whiskerRight (natTransOfGlobular α) (R : Profunctor.{u} _ _)
        rw [globularOfNatTrans_natTransOfGlobular] at h
        dsimp only [toProfCatPrelax, ProfCat.bicategory_whiskerRight]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [LooseBicat.whiskerRight_def, Globular.whiskerRight_def]
        exact h
      map₂_left_unitor := fun {a b} P => by
        dsimp only [toProfCatPrelax, ProfCat.bicategory_leftUnitor]
        erw [eqToHom_refl, Category.id_comp, LooseBicat.leftUnitor_hom]
        exact natTransOfGlobular_globularOfNatTrans
          (P : Profunctor.{u} a.obj b.obj).leftUnitor.hom
      map₂_right_unitor := fun {a b} P => by
        dsimp only [toProfCatPrelax, ProfCat.bicategory_rightUnitor]
        erw [eqToHom_refl, Category.id_comp, LooseBicat.rightUnitor_hom]
        exact natTransOfGlobular_globularOfNatTrans
          (P : Profunctor.{u} a.obj b.obj).rightUnitor.hom
      map₂_associator := fun {a b c d} P Q R => by
        dsimp only [toProfCatPrelax, ProfCat.bicategory_associator]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
          LooseBicat.associator_hom]
        exact natTransOfGlobular_globularOfNatTrans
          ((P : Profunctor.{u} a.obj b.obj).associator Q R).hom }

/-- Underlying `PrelaxFunctor` of `ofProfCat`. -/
@[expose]
def ofProfCatPrelax : PrelaxFunctor ProfCat.{u, u} (LooseBicat ProfDbl.{u}) where
  obj C := ⟨of C⟩
  map {C D} P := (P : Profunctor.{u} (of C) (of D))
  map₂ {C D} {P Q} φ := @globularOfNatTrans (of C) (of D) P Q φ
  map₂_id {a b} P := by
    dsimp only [CategoryStruct.id, Bicategory.homCategory, LooseHom.category]
    rw [Globular.id_def]
    exact globularOfNatTrans_id (C := of a) (D := of b) P
  map₂_comp {a b} {P Q R} φ ψ := by
    dsimp only [CategoryStruct.comp, Bicategory.homCategory, LooseHom.category]
    rw [Globular.comp_def]
    exact (globularOfNatTrans_comp (C := of a) (D := of b) φ ψ).symm

/-- The strict pseudofunctor from Mathlib's `ProfCat.{u, u}` to `LooseBicat ProfDbl.{u}`. -/
@[expose]
def ofProfCat : StrictPseudofunctor ProfCat.{u, u} (LooseBicat ProfDbl.{u}) :=
  StrictPseudofunctor.mk'
    { toPrelaxFunctor := ofProfCatPrelax.{u}
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := fun {a b c} P {Q Q'} α => by
        dsimp only [ofProfCatPrelax, ProfCat.bicategory_whiskerLeft]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def]
        exact (hcomp_cellId_globularOfNatTrans (C := of a) (D := of b) (E := of c) P α).symm
      map₂_whisker_right := fun {a b c} {P P'} α R => by
        dsimp only [ofProfCatPrelax, ProfCat.bicategory_whiskerRight]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [LooseBicat.whiskerRight_def, Globular.whiskerRight_def]
        exact (hcomp_globularOfNatTrans_cellId (C := of a) (D := of b) (E := of c) α R).symm
      map₂_left_unitor := fun {a b} P => by
        dsimp only [ofProfCatPrelax, ProfCat.bicategory_leftUnitor]
        erw [eqToHom_refl, Category.id_comp, LooseBicat.leftUnitor_hom]
        rfl
      map₂_right_unitor := fun {a b} P => by
        dsimp only [ofProfCatPrelax, ProfCat.bicategory_rightUnitor]
        erw [eqToHom_refl, Category.id_comp, LooseBicat.rightUnitor_hom]
        rfl
      map₂_associator := fun {a b c d} P Q R => by
        dsimp only [ofProfCatPrelax, ProfCat.bicategory_associator]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
          LooseBicat.associator_hom]
        rfl }

@[simp]
theorem toProfCat_obj (C : LooseBicat ProfDbl.{u}) :
    (toProfCat.{u}).obj C = ProfCat.of C.obj := (rfl)

@[simp]
theorem toProfCat_map {C D : LooseBicat ProfDbl.{u}} (P : C ⟶ D) :
    (toProfCat.{u}).map P = (P : Profunctor.{u} C.obj D.obj) := (rfl)

@[simp]
theorem toProfCat_map₂ {C D : LooseBicat ProfDbl.{u}} {P Q : C ⟶ D} (α : P ⟶ Q) :
    (toProfCat.{u}).map₂ α =
      natTransOfGlobular (P := (P : Profunctor.{u} C.obj D.obj))
        (Q := (Q : Profunctor.{u} C.obj D.obj)) α :=
  (rfl)

@[simp]
theorem ofProfCat_obj (C : ProfCat.{u, u}) :
    (ofProfCat.{u}).obj C = ⟨of C⟩ := (rfl)

@[simp]
theorem ofProfCat_map {C D : ProfCat.{u, u}} (P : C ⟶ D) :
    (ofProfCat.{u}).map P = (P : Profunctor.{u} (of C) (of D)) := (rfl)

@[simp]
theorem ofProfCat_map₂ {C D : ProfCat.{u, u}} {P Q : C ⟶ D} (φ : P ⟶ Q) :
    (ofProfCat.{u}).map₂ φ = @globularOfNatTrans (of C) (of D) P Q φ :=
  (rfl)

/-- `toProfCat` followed by `ofProfCat` is strictly the identity strict pseudofunctor on
`LooseBicat ProfDbl.{u}`. -/
@[simp]
theorem toProfCat_comp_ofProfCat :
    toProfCat.{u}.comp ofProfCat.{u} = StrictPseudofunctor.id (LooseBicat ProfDbl.{u}) := by
  refine StrictPseudofunctor.hext (fun _ => rfl) (fun _ => HEq.rfl) (fun {C D P Q} α => ?_)
  exact heq_of_eq (globularOfNatTrans_natTransOfGlobular α)

/-- `ofProfCat` followed by `toProfCat` is strictly the identity strict pseudofunctor on
`ProfCat.{u, u}`. -/
@[simp]
theorem ofProfCat_comp_toProfCat :
    ofProfCat.{u}.comp toProfCat.{u} = StrictPseudofunctor.id ProfCat.{u, u} := by
  refine StrictPseudofunctor.hext (fun _ => rfl) (fun _ => HEq.rfl) (fun {C D P Q} φ => ?_)
  exact heq_of_eq (natTransOfGlobular_globularOfNatTrans (C := of C) (D := of D) φ)

/-- `toProfCat` is bijective on objects. -/
theorem bijective_toProfCat_obj : Function.Bijective (toProfCat.{u}).obj :=
  ⟨fun ⟨⟨⟨C, _⟩⟩⟩ ⟨⟨⟨D, _⟩⟩⟩ h => by
      cases h
      rfl,
    fun C => ⟨⟨of C⟩, rfl⟩⟩

/-- The globular hom-category `LooseHom C D` in `ProfDbl.{u}` is strictly isomorphic to the
hom-category `ProfCat.of C ⟶ ProfCat.of D` in Mathlib's `ProfCat.{u, u}`. -/
def looseHomIsoCat (C D : ProfDbl.{u}) :
    IsoCat (LooseHom C D) (ProfCat.of C ⟶ ProfCat.of D) where
  functor := toProfCat.mapFunctor ⟨C⟩ ⟨D⟩
  inverse := ofProfCat.mapFunctor (ProfCat.of C) (ProfCat.of D)
  unit_eq := Functor.hext (fun _ => rfl) fun _ _ α =>
    (heq_of_eq (globularOfNatTrans_natTransOfGlobular α)).symm
  counit_eq := Functor.hext (fun _ => rfl) fun _ _ φ =>
    heq_of_eq (natTransOfGlobular_globularOfNatTrans (C := of (ProfCat.of C))
      (D := of (ProfCat.of D)) φ)

@[simp]
theorem isIso_globularOfNatTrans_iff {C D : ProfDbl.{u}} {P Q : Profunctor.{u} C D} (φ : P ⟶ Q) :
    @IsIso (LooseHom C D) _ P Q (globularOfNatTrans φ) ↔ IsIso φ := by
  constructor
  · rintro ⟨⟨ψ, h1, h2⟩⟩
    refine ⟨⟨natTransOfGlobular ψ, ?_, ?_⟩⟩
    · erw [LooseHom.comp_def, LooseHom.id_def] at h1
      have h1' := congrArg natTransOfGlobular h1
      simpa [← vcomp_eq, ← cellId_eq, natTransOfGlobular_vcomp,
        natTransOfGlobular_globularOfNatTrans, natTransOfGlobular_id] using h1'
    · erw [LooseHom.comp_def, LooseHom.id_def] at h2
      have h2' := congrArg natTransOfGlobular h2
      simpa [← vcomp_eq, ← cellId_eq, natTransOfGlobular_vcomp,
        natTransOfGlobular_globularOfNatTrans, natTransOfGlobular_id] using h2'
  · rintro ⟨⟨ψ, h1, h2⟩⟩
    refine ⟨⟨globularOfNatTrans ψ, ?_, ?_⟩⟩
    · erw [LooseHom.comp_def, LooseHom.id_def, globularOfNatTrans_comp, h1, globularOfNatTrans_id]
    · erw [LooseHom.comp_def, LooseHom.id_def, globularOfNatTrans_comp, h2, globularOfNatTrans_id]

@[simp]
theorem isIso_natTransOfGlobular_iff {C D : ProfDbl.{u}} {P Q : Profunctor.{u} C D}
    (α : Globular (D := ProfDbl.{u}) P Q) :
    IsIso (natTransOfGlobular α) ↔ @IsIso (LooseHom C D) _ P Q α := by
  rw [← isIso_globularOfNatTrans_iff (natTransOfGlobular α),
    globularOfNatTrans_natTransOfGlobular]

end ProfCatComparison

/-! ### Unit-boundary cells and natural transformations -/

section UnitBoundary

/-- Cells between loose identities in `ProfDbl` with frames `(F, G)` correspond bijectively to
natural transformations `toFunctor G ⟶ toFunctor F`. -/
def unitBoundaryCellEquiv {C D : ProfDbl.{u}} (F G : C ⟶ D) :
    Cell (looseId C) (looseId D) F G ≃ (toFunctor G ⟶ toFunctor F) :=
  Functor.idHomWhiskerLeft₂Equiv (toFunctor F) (toFunctor G)

@[simp]
theorem unitBoundaryCellEquiv_apply_app {C D : ProfDbl.{u}} {F G : C ⟶ D}
    (α : Cell (looseId C) (looseId D) F G) (X : C) :
    (unitBoundaryCellEquiv F G α).app X = (α.app X).app (Opposite.op X) (𝟙 X) :=
  Functor.idHomWhiskerLeft₂Equiv_apply_app (toFunctor F) (toFunctor G) α X

@[simp]
theorem unitBoundaryCellEquiv_unitCell {C D : ProfDbl.{u}} (F : C ⟶ D) :
    unitBoundaryCellEquiv F F (unitCell F) = 𝟙 (toFunctor F) :=
  Functor.idHomWhiskerLeft₂Equiv_profunctorUnitMap (toFunctor F)

@[simp]
theorem unitBoundaryCellEquiv_vcomp {C D E : ProfDbl.{u}} {F G : C ⟶ D} {H K : D ⟶ E}
    (α : Cell (looseId C) (looseId D) F G) (β : Cell (looseId D) (looseId E) H K) :
    unitBoundaryCellEquiv (F ≫ H) (G ≫ K) (vcomp α β rfl rfl) =
      unitBoundaryCellEquiv F G α ◫ unitBoundaryCellEquiv H K β :=
  Functor.idHomWhiskerLeft₂Equiv_framedVComp α β

end UnitBoundary

/-! ### Non-flatness checks -/

section NonFlat

/-- For a monoid `M : Type`, the globular endomorphism monoid of `looseId (of (SingleObj M))`
in `ProfDbl.{0}` is isomorphic to `Submonoid.center M`. -/
noncomputable def singleObjIdEndMulEquiv (M : Type) [Monoid M] :
    End (C := LooseHom (of (SingleObj M)) (of (SingleObj M)))
        (looseId (of (SingleObj M)) : LooseHom (of (SingleObj M)) (of (SingleObj M))) ≃*
      Submonoid.center M :=
  MulEquiv.trans
    { toFun := fun α => ⟨natTransOfGlobular α.asHom⟩
      invFun := fun φ => ⟨globularOfNatTrans φ.asHom⟩
      left_inv := fun α => End.ext (globularOfNatTrans_natTransOfGlobular α.asHom)
      right_inv := fun φ => End.ext (natTransOfGlobular_globularOfNatTrans φ.asHom)
      map_mul' := fun α β => End.ext <| by
        simp only [End.mul_asHom]
        simp [LooseHom.comp_def] }
    (TauCeti.CategoryTheory.Profunctor.singleObjIdEndMulEquiv M)

/-- Whenever `M : Type` has nontrivial center, the globular endomorphisms of
`looseId (of (SingleObj M))` in `ProfDbl.{0}` do not form a subsingleton. -/
theorem not_subsingleton_globular_id_singleObj_of_nontrivial_center (M : Type) [Monoid M]
    [Nontrivial (Submonoid.center M)] :
    ¬ Subsingleton (Globular (looseId (of (SingleObj M))) (looseId (of (SingleObj M)))) := by
  intro h
  have hsub : Subsingleton
      (_root_.CategoryTheory.Profunctor.id (C := SingleObj M) ⟶
        _root_.CategoryTheory.Profunctor.id) :=
    (globularEquiv (looseId (of (SingleObj M)))
      (looseId (of (SingleObj M)))).symm.injective.subsingleton
  exact TauCeti.CategoryTheory.Profunctor.not_subsingleton_id_hom_singleObj_of_nontrivial_center
    M hsub

/-- The globular endomorphisms of `looseId (of (SingleObj (Multiplicative ℕ)))` in `ProfDbl.{0}`
do not form a subsingleton. -/
theorem not_subsingleton_globular_id_singleObj_multiplicative_nat :
    ¬ Subsingleton (Globular (looseId (of (SingleObj (Multiplicative ℕ))))
      (looseId (of (SingleObj (Multiplicative ℕ))))) := by
  intro h
  have hsub : Subsingleton
      (_root_.CategoryTheory.Profunctor.id (C := SingleObj (Multiplicative ℕ)) ⟶
        _root_.CategoryTheory.Profunctor.id) :=
    (globularEquiv (looseId (of (SingleObj (Multiplicative ℕ))))
      (looseId (of (SingleObj (Multiplicative ℕ))))).symm.injective.subsingleton
  exact TauCeti.CategoryTheory.Profunctor.not_subsingleton_id_hom_singleObj_multiplicative_nat hsub

/-- `ProfDbl.{u}` is not flat in any universe `u`. -/
theorem not_forall_subsingleton_cell :
    ¬ ∀ (C D C' D' : ProfDbl.{u}) (P : Loose C D) (Q : Loose C' D') (F : C ⟶ C') (G : D ⟶ D'),
      Subsingleton (Cell P Q F G) := by
  intro h
  let : Category.{u} (ULift.{u} (SingleObj (ULift.{u} (Multiplicative ℕ)))) :=
    uliftCategory (SingleObj (ULift.{u} (Multiplicative ℕ)))
  let C : ProfDbl.{u} := of (ULift.{u} (SingleObj (ULift.{u} (Multiplicative ℕ))))
  let z0 : CatCenter C :=
    ⟨{ app := fun _ => 𝟙 _
       naturality := fun _ _ _ => by simp }⟩
  let z1 : CatCenter C :=
    ⟨{ app := fun _ => ULift.up (Multiplicative.ofAdd 1)
       naturality := fun _ _ _ => ULift.ext (mul_comm _ _) }⟩
  have hsub := h C C C C (looseId C) (looseId C) (𝟙 C) (𝟙 C)
  have : Subsingleton (Profunctor.id (C := C) ⟶ Profunctor.id) :=
    (globularEquiv (Profunctor.id (C := C)) (Profunctor.id (C := C))).symm.injective.subsingleton
  let α0 : Profunctor.id (C := C) ⟶ Profunctor.id :=
    ((TauCeti.CategoryTheory.Profunctor.idEndMulEquiv C).symm z0).asHom
  let α1 : Profunctor.id (C := C) ⟶ Profunctor.id :=
    ((TauCeti.CategoryTheory.Profunctor.idEndMulEquiv C).symm z1).asHom
  have h01 : z0 = z1 := by
    apply (TauCeti.CategoryTheory.Profunctor.idEndMulEquiv C).symm.injective
    exact End.ext (Subsingleton.elim α0 α1)
  have h01' := congrArg (fun z : CatCenter C =>
    Multiplicative.toAdd (ULift.down (z.asHom.app (ULift.up (SingleObj.star _))))) h01
  change (0 : ℕ) = 1 at h01'
  omega

end NonFlat

end ProfDbl

end TauCeti
