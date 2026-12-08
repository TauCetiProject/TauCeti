/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Transformation.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Transformation.Oplax

/-!
# Pseudo tight transformations

A tight transformation `τ : PseudoTightTrans F G` between pseudo double functors
`F G : PseudoDoubleFunctor D E` is a prelax tight transformation between their underlying prelax
double functors that commutes with the unit and composition comparison isomorphisms `mapUnit` and
`mapComp`. Equivalently, it is a lax tight transformation `F.toLax ⟶ G.toLax`, or an oplax tight
transformation `F.toOplax ⟶ G.toOplax`.

## Main declarations

* `TauCeti.PseudoTightTrans`: tight transformations of pseudo double functors, extensionality,
  identity (`id`), vertical composition (`vcomp`), conversions (`toLax`, `ofLax`, `toLaxEquiv`,
  `toOplax`, `ofOplax`, `toOplaxEquiv`), and the `Category` instance on `PseudoDoubleFunctor D E`.
* `TauCeti.PseudoTightTrans.whiskerLeft`, `TauCeti.PseudoTightTrans.whiskerRight`,
  `TauCeti.PseudoTightTrans.hcomp`, and `TauCeti.PseudoTightTrans.hcomp_vcomp`: whiskering,
  horizontal composition, and the interchange law.
* `TauCeti.PseudoTightTrans.isIso_iff`, `TauCeti.PseudoTightTrans.isIso_iff_isIso_forgetToPrelax`,
  and `TauCeti.PseudoTightTrans.isIso_iff_isIso_toLooseArrowNatTrans`: isomorphism
  characterizations.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 6.15.
* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220, §§1, 7.
-/

public section

universe u₀ v₀ w₀ x₀ u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Pseudo tight transformations -/

/-- A tight transformation between pseudo double functors `F G : PseudoDoubleFunctor D E`:
a prelax tight transformation between the underlying prelax double functors compatible with the
unit and composition comparison isomorphisms `mapUnit` and `mapComp`. -/
structure PseudoTightTrans
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F G : PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E)
    extends PrelaxTightTrans F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor where
  /-- Compatibility with the unit comparison isomorphisms `(F.mapUnit a).hom` and
  `(G.mapUnit a).hom`. -/
  mapUnit_vcomp : ∀ a : D,
    PseudoDoubleCategoryStruct.vcomp (F.mapUnit a).hom (appLoose (looseId a))
        (Category.id_comp _) (Category.id_comp _) =
      PseudoDoubleCategoryStruct.vcomp (unitCell (app a)) (G.mapUnit a).hom
        (Category.comp_id _) (Category.comp_id _)
  /-- Compatibility with the composition comparison isomorphisms `(F.mapComp m n).hom` and
  `(G.mapComp m n).hom`. -/
  mapComp_vcomp : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
    PseudoDoubleCategoryStruct.vcomp (F.mapComp m n).hom (appLoose (m ⊙ n))
        (Category.id_comp _) (Category.id_comp _) =
      PseudoDoubleCategoryStruct.vcomp (hcomp (appLoose m) (appLoose n)) (G.mapComp m n).hom
        (Category.comp_id _) (Category.comp_id _)

namespace PseudoTightTrans

attribute [simp] mapUnit_vcomp mapComp_vcomp

section

variable {C : Type u₀} [Category.{v₀} C] [PseudoDoubleCategory.{u₀, v₀, w₀, x₀} C]
  {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

@[simp]
theorem vcomp_mapUnit_inv {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G) (a : D) :
    PseudoDoubleCategoryStruct.vcomp (τ.appLoose (looseId a)) (G.mapUnit a).inv
        (Category.comp_id _) (Category.comp_id _) =
      PseudoDoubleCategoryStruct.vcomp (F.mapUnit a).inv (unitCell (τ.app a))
        (Category.id_comp _) (Category.id_comp _) :=
  CellIso.inv_naturality (F.mapUnit a) (G.mapUnit a)
    (unitCell (τ.app a)) (τ.appLoose (looseId a)) (τ.mapUnit_vcomp a).symm

@[simp]
theorem vcomp_mapComp_inv {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G)
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    PseudoDoubleCategoryStruct.vcomp (τ.appLoose (m ⊙ n)) (G.mapComp m n).inv
        (Category.comp_id _) (Category.comp_id _) =
      PseudoDoubleCategoryStruct.vcomp (F.mapComp m n).inv
        (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
        (Category.id_comp _) (Category.id_comp _) :=
  CellIso.inv_naturality (F.mapComp m n) (G.mapComp m n)
    (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
    (τ.appLoose (m ⊙ n)) (τ.mapComp_vcomp m n).symm

/-- View a tight transformation of pseudo double functors as a lax tight transformation. -/
-- Exposed so `toLax_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def toLax {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G) :
    LaxTightTrans F.toLax G.toLax where
  toPrelaxTightTrans := τ.toPrelaxTightTrans
  mapUnit_vcomp := τ.mapUnit_vcomp
  mapComp_vcomp := τ.mapComp_vcomp

/-- View a lax tight transformation between underlying lax double functors as a tight
transformation of pseudo double functors. -/
-- Exposed so `ofLax_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def ofLax {F G : PseudoDoubleFunctor D E} (τ : LaxTightTrans F.toLax G.toLax) :
    PseudoTightTrans F G where
  toPrelaxTightTrans := τ.toPrelaxTightTrans
  mapUnit_vcomp := τ.mapUnit_vcomp
  mapComp_vcomp := τ.mapComp_vcomp

@[simp]
theorem toLax_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G) :
    τ.toLax.toPrelaxTightTrans = τ.toPrelaxTightTrans := (rfl)

@[simp]
theorem ofLax_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E}
    (τ : LaxTightTrans F.toLax G.toLax) :
    (ofLax τ).toPrelaxTightTrans = τ.toPrelaxTightTrans := (rfl)

/-- View a tight transformation of pseudo double functors as an oplax tight transformation. -/
-- Exposed so `toOplax_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def toOplax {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G) :
    OplaxTightTrans F.toOplax G.toOplax where
  toPrelaxTightTrans := τ.toPrelaxTightTrans
  vcomp_mapUnit := τ.vcomp_mapUnit_inv
  vcomp_mapComp := τ.vcomp_mapComp_inv

/-- View an oplax tight transformation between underlying oplax double functors as a tight
transformation of pseudo double functors. -/
-- Exposed so `ofOplax_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def ofOplax {F G : PseudoDoubleFunctor D E} (τ : OplaxTightTrans F.toOplax G.toOplax) :
    PseudoTightTrans F G where
  toPrelaxTightTrans := τ.toPrelaxTightTrans
  mapUnit_vcomp a :=
    (((G.mapUnit a).eq_vcomp_inv_iff
      (PseudoDoubleCategoryStruct.vcomp (F.mapUnit a).hom (τ.appLoose (looseId a))
        (Category.id_comp _) (Category.id_comp _))
      (unitCell (τ.app a))
      (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hf' := Category.comp_id _) (hg' := Category.comp_id _)).mp
      ((((F.mapUnit a).inv_vcomp_eq_iff
        (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (looseId a)) (G.mapUnit a).inv
          (Category.comp_id _) (Category.comp_id _))
        (unitCell (τ.app a))
        (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hf' := Category.id_comp _) (hg' := Category.id_comp _)).mp
        (τ.vcomp_mapUnit a).symm).trans
        (PseudoDoubleCategory.vcomp_assoc (F.mapUnit a).hom (τ.appLoose (looseId a))
          (G.mapUnit a).inv (Category.id_comp _) (Category.id_comp _)
          (Category.comp_id _) (Category.comp_id _)
          (Category.comp_id _) (Category.comp_id _)
          (Category.id_comp _) (Category.id_comp _)).symm)).symm
  mapComp_vcomp m n :=
    (((G.mapComp m n).eq_vcomp_inv_iff
      (PseudoDoubleCategoryStruct.vcomp (F.mapComp m n).hom (τ.appLoose (m ⊙ n))
        (Category.id_comp _) (Category.id_comp _))
      (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
      (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hf' := Category.comp_id _) (hg' := Category.comp_id _)).mp
      ((((F.mapComp m n).inv_vcomp_eq_iff
        (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (m ⊙ n)) (G.mapComp m n).inv
          (Category.comp_id _) (Category.comp_id _))
        (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
        (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hf' := Category.id_comp _) (hg' := Category.id_comp _)).mp
        (τ.vcomp_mapComp m n).symm).trans
        (PseudoDoubleCategory.vcomp_assoc (F.mapComp m n).hom (τ.appLoose (m ⊙ n))
          (G.mapComp m n).inv (Category.id_comp _) (Category.id_comp _)
          (Category.comp_id _) (Category.comp_id _)
          (Category.comp_id _) (Category.comp_id _)
          (Category.id_comp _) (Category.id_comp _)).symm)).symm

@[simp]
theorem toOplax_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G) :
    τ.toOplax.toPrelaxTightTrans = τ.toPrelaxTightTrans := (rfl)

@[simp]
theorem ofOplax_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E}
    (τ : OplaxTightTrans F.toOplax G.toOplax) :
    (ofOplax τ).toPrelaxTightTrans = τ.toPrelaxTightTrans := (rfl)

/-- Two tight transformations of pseudo double functors are equal when their underlying prelax
tight transformations agree. -/
@[ext]
theorem ext_toPrelax {F G : PseudoDoubleFunctor D E} {τ σ : PseudoTightTrans F G}
    (h : τ.toPrelaxTightTrans = σ.toPrelaxTightTrans) : τ = σ := by
  cases τ with | mk τpre _ _ =>
  cases σ with | mk σpre _ _ =>
  dsimp only at h
  subst h
  rfl

/-- Two tight transformations of pseudo double functors are equal when their underlying lax tight
transformations agree. -/
theorem ext_toLax {F G : PseudoDoubleFunctor D E} {τ σ : PseudoTightTrans F G}
    (h : τ.toLax = σ.toLax) : τ = σ :=
  ext_toPrelax (congrArg LaxTightTrans.toPrelaxTightTrans h)

/-- Two tight transformations of pseudo double functors are equal when their underlying oplax tight
transformations agree. -/
theorem ext_toOplax {F G : PseudoDoubleFunctor D E} {τ σ : PseudoTightTrans F G}
    (h : τ.toOplax = σ.toOplax) : τ = σ :=
  ext_toPrelax (congrArg OplaxTightTrans.toPrelaxTightTrans h)

@[simp]
theorem toLax_ofLax {F G : PseudoDoubleFunctor D E} (τ : LaxTightTrans F.toLax G.toLax) :
    (ofLax τ).toLax = τ :=
  LaxTightTrans.ext_toPrelax rfl

@[simp]
theorem ofLax_toLax {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G) :
    ofLax τ.toLax = τ :=
  ext_toPrelax rfl

@[simp]
theorem toOplax_ofOplax {F G : PseudoDoubleFunctor D E} (τ : OplaxTightTrans F.toOplax G.toOplax) :
    (ofOplax τ).toOplax = τ :=
  OplaxTightTrans.ext_toPrelax rfl

@[simp]
theorem ofOplax_toOplax {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G) :
    ofOplax τ.toOplax = τ :=
  ext_toPrelax rfl

/-- Equivalence between tight transformations of pseudo double functors and lax tight
transformations between their underlying lax double functors. -/
def toLaxEquiv (F G : PseudoDoubleFunctor D E) :
    PseudoTightTrans F G ≃ LaxTightTrans F.toLax G.toLax where
  toFun := toLax
  invFun := ofLax
  left_inv := ofLax_toLax
  right_inv := toLax_ofLax

/-- Equivalence between tight transformations of pseudo double functors and oplax tight
transformations between their underlying oplax double functors. -/
def toOplaxEquiv (F G : PseudoDoubleFunctor D E) :
    PseudoTightTrans F G ≃ OplaxTightTrans F.toOplax G.toOplax where
  toFun := toOplax
  invFun := ofOplax
  left_inv := ofOplax_toOplax
  right_inv := toOplax_ofOplax

/-- Two tight transformations of pseudo double functors are equal when their tight components are
equal and their loose component cells are heterogeneously equal. -/
theorem ext' {F G : PseudoDoubleFunctor D E} {τ σ : PseudoTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b), HEq (τ.appLoose m) (σ.appLoose m)) :
    τ = σ :=
  ext_toPrelax (PrelaxTightTrans.ext' happ hloose)

/-- Two tight transformations of pseudo double functors are equal when their tight components
agree and their loose component cells agree after frame transport. -/
@[ext (iff := false)]
theorem ext {F G : PseudoDoubleFunctor D E} {τ σ : PseudoTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b),
      (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  ext_toPrelax (PrelaxTightTrans.ext happ hloose)

variable (F : PseudoDoubleFunctor D E)

/-- The identity tight transformation on a pseudo double functor. -/
-- Exposed so `id_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def id : PseudoTightTrans F F where
  toPrelaxTightTrans := PrelaxTightTrans.id F.toPrelaxDoubleFunctor
  mapUnit_vcomp a := (LaxTightTrans.id F.toLax).mapUnit_vcomp a
  mapComp_vcomp m n := (LaxTightTrans.id F.toLax).mapComp_vcomp m n

@[simp]
theorem id_toPrelaxTightTrans :
    (id F).toPrelaxTightTrans = PrelaxTightTrans.id F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem id_toLax :
    (id F).toLax = LaxTightTrans.id F.toLax :=
  LaxTightTrans.ext_toPrelax rfl

@[simp]
theorem id_toOplax :
    (id F).toOplax = OplaxTightTrans.id F.toOplax :=
  OplaxTightTrans.ext_toPrelax rfl

variable {F} {G H : PseudoDoubleFunctor D E}

/-- Vertical composition of tight transformations of pseudo double functors. -/
-- Exposed so `vcomp_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def vcomp (τ : PseudoTightTrans F G) (σ : PseudoTightTrans G H) :
    PseudoTightTrans F H where
  toPrelaxTightTrans := τ.toPrelaxTightTrans.vcomp σ.toPrelaxTightTrans
  mapUnit_vcomp a := (τ.toLax.vcomp σ.toLax).mapUnit_vcomp a
  mapComp_vcomp m n := (τ.toLax.vcomp σ.toLax).mapComp_vcomp m n

@[simp]
theorem vcomp_toPrelaxTightTrans (τ : PseudoTightTrans F G) (σ : PseudoTightTrans G H) :
    (τ.vcomp σ).toPrelaxTightTrans = τ.toPrelaxTightTrans.vcomp σ.toPrelaxTightTrans := (rfl)

@[simp]
theorem vcomp_toLax (τ : PseudoTightTrans F G) (σ : PseudoTightTrans G H) :
    (τ.vcomp σ).toLax = τ.toLax.vcomp σ.toLax :=
  LaxTightTrans.ext_toPrelax rfl

@[simp]
theorem vcomp_toOplax (τ : PseudoTightTrans F G) (σ : PseudoTightTrans G H) :
    (τ.vcomp σ).toOplax = τ.toOplax.vcomp σ.toOplax :=
  OplaxTightTrans.ext_toPrelax rfl

end

end PseudoTightTrans

namespace PseudoDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- The category of pseudo double functors `D ⥤ E` and tight transformations. -/
instance instCategory :
    Category.{max u₁ v₂ w₁ x₂} (PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E) where
  Hom F G := PseudoTightTrans F G
  id F := PseudoTightTrans.id F
  comp τ σ := PseudoTightTrans.vcomp τ σ
  id_comp {X Y} τ := PseudoTightTrans.ext_toPrelax
    (Category.id_comp (X := X.toPrelaxDoubleFunctor) (Y := Y.toPrelaxDoubleFunctor)
      τ.toPrelaxTightTrans)
  comp_id {X Y} τ := PseudoTightTrans.ext_toPrelax
    (Category.comp_id (X := X.toPrelaxDoubleFunctor) (Y := Y.toPrelaxDoubleFunctor)
      τ.toPrelaxTightTrans)
  assoc τ σ ρ := PseudoTightTrans.ext_toPrelax
    (PrelaxTightTrans.vcomp_assoc τ.toPrelaxTightTrans σ.toPrelaxTightTrans ρ.toPrelaxTightTrans)

/-- Two morphisms of pseudo double functors are equal when their tight components agree and
their loose component cells agree after frame transport. -/
@[ext (iff := false)]
theorem hom_ext {F G : PseudoDoubleFunctor D E} {τ σ : F ⟶ G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b),
      (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  PseudoTightTrans.ext happ hloose

@[simp]
theorem id_toPrelaxTightTrans (F : PseudoDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toPrelaxTightTrans = 𝟙 F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem comp_toPrelaxTightTrans {F G H : PseudoDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toPrelaxTightTrans = τ.toPrelaxTightTrans.vcomp σ.toPrelaxTightTrans := (rfl)

@[simp]
theorem hom_id_toLax (F : PseudoDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toLax = 𝟙 F.toLax :=
  LaxTightTrans.ext_toPrelax rfl

@[simp]
theorem hom_comp_toLax {F G H : PseudoDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toLax = τ.toLax.vcomp σ.toLax :=
  LaxTightTrans.ext_toPrelax rfl

@[simp]
theorem hom_id_toOplax (F : PseudoDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toOplax = 𝟙 F.toOplax :=
  OplaxTightTrans.ext_toPrelax rfl

@[simp]
theorem hom_comp_toOplax {F G H : PseudoDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toOplax = τ.toOplax.vcomp σ.toOplax :=
  OplaxTightTrans.ext_toPrelax rfl

theorem id_app (F : PseudoDoubleFunctor D E) (a : D) :
    (𝟙 F : F ⟶ F).app a = 𝟙 (F.obj a) := (rfl)

@[simp]
theorem id_appLoose (F : PseudoDoubleFunctor D E) {a b : D} (m : Loose a b) :
    (𝟙 F : F ⟶ F).appLoose m = cellId (F.mapLoose m) := (rfl)

theorem comp_app {F G H : PseudoDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) (a : D) :
    (τ ≫ σ).app a = τ.app a ≫ σ.app a := (rfl)

@[simp]
theorem comp_appLoose {F G H : PseudoDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H)
    {a b : D} (m : Loose a b) :
    (τ ≫ σ).appLoose m =
      PseudoDoubleCategoryStruct.vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl := (rfl)

variable (D E)

/-- The forgetful functor from pseudo double functors to prelax double functors. -/
-- Exposed so `obj` and `map` reduce in dependent types of `forgetToPrelax_map`.
@[expose] def forgetToPrelax :
    PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E where
  obj F := F.toPrelaxDoubleFunctor
  map τ := τ.toPrelaxTightTrans

@[simp]
theorem forgetToPrelax_obj (F : PseudoDoubleFunctor D E) :
    (forgetToPrelax D E).obj F = F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem forgetToPrelax_map {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    (forgetToPrelax D E).map τ = τ.toPrelaxTightTrans := (rfl)

instance : (forgetToPrelax D E).Faithful where
  map_injective h := PseudoTightTrans.ext_toPrelax h

/-- The forgetful functor from pseudo double functors to lax double functors. -/
-- Exposed so `obj` and `map` reduce in dependent types of `forgetToLax_map`.
@[expose] def forgetToLax :
    PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      LaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E where
  obj F := F.toLax
  map τ := τ.toLax

@[simp]
theorem forgetToLax_obj (F : PseudoDoubleFunctor D E) :
    (forgetToLax D E).obj F = F.toLax := (rfl)

@[simp]
theorem forgetToLax_map {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    (forgetToLax D E).map τ = τ.toLax := (rfl)

instance : (forgetToLax D E).Faithful where
  map_injective h := PseudoTightTrans.ext_toLax h

/-- The forgetful functor from pseudo double functors to oplax double functors. -/
-- Exposed so `obj` and `map` reduce in dependent types of `forgetToOplax_map`.
@[expose] def forgetToOplax :
    PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      OplaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E where
  obj F := F.toOplax
  map τ := τ.toOplax

@[simp]
theorem forgetToOplax_obj (F : PseudoDoubleFunctor D E) :
    (forgetToOplax D E).obj F = F.toOplax := (rfl)

@[simp]
theorem forgetToOplax_map {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    (forgetToOplax D E).map τ = τ.toOplax := (rfl)

instance : (forgetToOplax D E).Faithful where
  map_injective h := PseudoTightTrans.ext_toOplax h

end

end PseudoDoubleFunctor

namespace PseudoTightTrans

section Whisker

variable {C : Type u₀} [Category.{v₀} C] [PseudoDoubleCategory.{u₀, v₀, w₀, x₀} C]
  {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-- Left whiskering of a tight transformation of pseudo double functors by a pseudo double
functor. -/
-- Exposed so `whiskerLeft_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def whiskerLeft (H : PseudoDoubleFunctor C D) {F G : PseudoDoubleFunctor D E}
    (τ : PseudoTightTrans F G) : PseudoTightTrans (H.comp F) (H.comp G) where
  toPrelaxTightTrans := PrelaxTightTrans.whiskerLeft H.toPrelaxDoubleFunctor τ.toPrelaxTightTrans
  mapUnit_vcomp c := by
    have h := (LaxTightTrans.whiskerLeft H.toLax τ.toLax).mapUnit_vcomp c
    dsimp only [LaxTightTrans.whiskerLeft, PrelaxTightTrans.whiskerLeft,
      LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, PseudoDoubleFunctor.toLax,
      PseudoTightTrans.toLax, PseudoDoubleFunctor.comp] at h ⊢
    simpa only [PseudoDoubleFunctor.comp_mapUnit, CellIso.trans_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def] using h
  mapComp_vcomp m n := by
    have h := (LaxTightTrans.whiskerLeft H.toLax τ.toLax).mapComp_vcomp m n
    dsimp only [LaxTightTrans.whiskerLeft, PrelaxTightTrans.whiskerLeft,
      LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, PseudoDoubleFunctor.toLax,
      PseudoTightTrans.toLax, PseudoDoubleFunctor.comp] at h ⊢
    simpa only [PseudoDoubleFunctor.comp_mapComp, CellIso.trans_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def] using h

@[simp]
theorem whiskerLeft_toPrelaxTightTrans (H : PseudoDoubleFunctor C D)
    {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G) :
    (whiskerLeft H τ).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerLeft H.toPrelaxDoubleFunctor τ.toPrelaxTightTrans := (rfl)

@[simp]
theorem whiskerLeft_id (H : PseudoDoubleFunctor C D) (F : PseudoDoubleFunctor D E) :
    whiskerLeft H (id F) = id (H.comp F) :=
  ext_toPrelax (PrelaxTightTrans.whiskerLeft_id _ _)

@[simp]
theorem whiskerLeft_vcomp (H : PseudoDoubleFunctor C D) {F₁ F₂ F₃ : PseudoDoubleFunctor D E}
    (τ : PseudoTightTrans F₁ F₂) (σ : PseudoTightTrans F₂ F₃) :
    whiskerLeft H (τ.vcomp σ) = (whiskerLeft H τ).vcomp (whiskerLeft H σ) :=
  ext_toPrelax (PrelaxTightTrans.whiskerLeft_vcomp _ _ _)

/-- Right whiskering of a tight transformation of pseudo double functors by a pseudo double
functor. -/
-- Exposed so `whiskerRight_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def whiskerRight {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G)
    (H : PseudoDoubleFunctor E K) : PseudoTightTrans (F.comp H) (G.comp H) where
  toPrelaxTightTrans := PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor
  mapUnit_vcomp a := by
    have h := (LaxTightTrans.whiskerRight τ.toLax H.toLax).mapUnit_vcomp a
    dsimp only [LaxTightTrans.whiskerRight, PrelaxTightTrans.whiskerRight,
      LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, PseudoDoubleFunctor.toLax,
      PseudoTightTrans.toLax, PseudoDoubleFunctor.comp] at h ⊢
    simpa only [PseudoDoubleFunctor.comp_mapUnit, CellIso.trans_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def] using h
  mapComp_vcomp m n := by
    have h := (LaxTightTrans.whiskerRight τ.toLax H.toLax).mapComp_vcomp m n
    dsimp only [LaxTightTrans.whiskerRight, PrelaxTightTrans.whiskerRight,
      LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, PseudoDoubleFunctor.toLax,
      PseudoTightTrans.toLax, PseudoDoubleFunctor.comp] at h ⊢
    simpa only [PseudoDoubleFunctor.comp_mapComp, CellIso.trans_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def] using h

@[simp]
theorem whiskerRight_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E}
    (τ : PseudoTightTrans F G) (H : PseudoDoubleFunctor E K) :
    (whiskerRight τ H).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem whiskerRight_id (F : PseudoDoubleFunctor D E) (H : PseudoDoubleFunctor E K) :
    whiskerRight (id F) H = id (F.comp H) :=
  ext_toPrelax (PrelaxTightTrans.whiskerRight_id _ _)

@[simp]
theorem whiskerRight_vcomp {F₁ F₂ F₃ : PseudoDoubleFunctor D E}
    (τ : PseudoTightTrans F₁ F₂) (σ : PseudoTightTrans F₂ F₃) (H : PseudoDoubleFunctor E K) :
    whiskerRight (τ.vcomp σ) H = (whiskerRight τ H).vcomp (whiskerRight σ H) :=
  ext_toPrelax (PrelaxTightTrans.whiskerRight_vcomp _ _ _)

/-- Whiskering on the left and on the right of two tight transformations commute up to vertical
composition. -/
theorem whisker_exchange {F₁ G₁ : PseudoDoubleFunctor D E} {F₂ G₂ : PseudoDoubleFunctor E K}
    (τ : PseudoTightTrans F₁ G₁) (σ : PseudoTightTrans F₂ G₂) :
    (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ) =
      (whiskerLeft F₁ σ).vcomp (whiskerRight τ G₂) :=
  ext_toPrelax (PrelaxTightTrans.whisker_exchange τ.toPrelaxTightTrans σ.toPrelaxTightTrans)

/-- Horizontal composition of tight transformations of pseudo double functors. -/
-- Exposed so `hcomp_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def hcomp {F₁ G₁ : PseudoDoubleFunctor D E} {F₂ G₂ : PseudoDoubleFunctor E K}
    (τ : PseudoTightTrans F₁ G₁) (σ : PseudoTightTrans F₂ G₂) :
    PseudoTightTrans (F₁.comp F₂) (G₁.comp G₂) :=
  (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ)

@[simp]
theorem hcomp_toPrelaxTightTrans {F₁ G₁ : PseudoDoubleFunctor D E}
    {F₂ G₂ : PseudoDoubleFunctor E K} (τ : PseudoTightTrans F₁ G₁) (σ : PseudoTightTrans F₂ G₂) :
    (hcomp τ σ).toPrelaxTightTrans =
      PrelaxTightTrans.hcomp τ.toPrelaxTightTrans σ.toPrelaxTightTrans := (rfl)

@[simp]
theorem hcomp_id (F₁ : PseudoDoubleFunctor D E) (F₂ : PseudoDoubleFunctor E K) :
    hcomp (id F₁) (id F₂) = id (F₁.comp F₂) :=
  ext_toPrelax (PrelaxTightTrans.hcomp_id _ _)

/-- Interchange law between vertical and horizontal composition of tight transformations of pseudo
double functors. -/
theorem hcomp_vcomp {F₁ G₁ H₁ : PseudoDoubleFunctor D E} {F₂ G₂ H₂ : PseudoDoubleFunctor E K}
    (τ₁ : PseudoTightTrans F₁ G₁) (τ₂ : PseudoTightTrans G₁ H₁)
    (σ₁ : PseudoTightTrans F₂ G₂) (σ₂ : PseudoTightTrans G₂ H₂) :
    hcomp (τ₁.vcomp τ₂) (σ₁.vcomp σ₂) = (hcomp τ₁ σ₁).vcomp (hcomp τ₂ σ₂) :=
  ext_toPrelax (PrelaxTightTrans.hcomp_vcomp _ _ _ _)

end Whisker

/-! ### Characterization of isomorphisms -/

section Iso

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {F G : PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E}

instance isIso_app (τ : F ⟶ G) [IsIso τ] (a : D) : IsIso (τ.app a) :=
  inferInstanceAs (IsIso (((PseudoDoubleFunctor.forgetToPrelax D E).map τ).app a))

instance isIsoCell_appLoose (τ : F ⟶ G) [IsIso τ] {a b : D} (m : Loose a b) :
    IsIsoCell (τ.appLoose m) :=
  inferInstanceAs (IsIsoCell (((PseudoDoubleFunctor.forgetToPrelax D E).map τ).appLoose m))

/-- Construct the inverse tight transformation from pointwise invertible tight and loose
components. -/
-- Exposed so `invOfComponents_toPrelaxTightTrans` computes in dependent cell types.
@[expose] noncomputable def invOfComponents (τ : PseudoTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    PseudoTightTrans G F where
  toPrelaxTightTrans := τ.toPrelaxTightTrans.invOfComponents
  mapUnit_vcomp a := by
    have _ : ∀ a : D, IsIso (τ.toLax.app a) := fun a => inferInstanceAs (IsIso (τ.app a))
    have _ : ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.toLax.appLoose m) := fun {a b} m =>
      inferInstanceAs (IsIsoCell (τ.appLoose m))
    exact τ.toLax.invOfComponents.mapUnit_vcomp a
  mapComp_vcomp m n := by
    have _ : ∀ a : D, IsIso (τ.toLax.app a) := fun a => inferInstanceAs (IsIso (τ.app a))
    have _ : ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.toLax.appLoose m) := fun {a b} m =>
      inferInstanceAs (IsIsoCell (τ.appLoose m))
    exact τ.toLax.invOfComponents.mapComp_vcomp m n

@[simp]
theorem invOfComponents_toPrelaxTightTrans (τ : PseudoTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    τ.invOfComponents.toPrelaxTightTrans = τ.toPrelaxTightTrans.invOfComponents := (rfl)

@[simp]
theorem vcomp_invOfComponents (τ : PseudoTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    τ.vcomp τ.invOfComponents = id F :=
  ext_toPrelax (PrelaxTightTrans.vcomp_invOfComponents τ.toPrelaxTightTrans)

@[simp]
theorem invOfComponents_vcomp (τ : PseudoTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    τ.invOfComponents.vcomp τ = id G :=
  ext_toPrelax (PrelaxTightTrans.invOfComponents_vcomp τ.toPrelaxTightTrans)

/-- A tight transformation of pseudo double functors is an isomorphism if all its tight components
are isomorphisms and all its loose component cells are invertible. -/
theorem isIso_of_components (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    IsIso τ :=
  ⟨⟨τ.invOfComponents, vcomp_invOfComponents τ, invOfComponents_vcomp τ⟩⟩

/-- A tight transformation of pseudo double functors is an isomorphism iff its image under the
forgetful functor to prelax double functors is an isomorphism. -/
theorem isIso_iff_isIso_forgetToPrelax (τ : F ⟶ G) :
    IsIso τ ↔ IsIso ((PseudoDoubleFunctor.forgetToPrelax D E).map τ) := by
  refine ⟨fun _ => (PseudoDoubleFunctor.forgetToPrelax D E).map_isIso τ, fun _ => ?_⟩
  have _ : ∀ a : D, IsIso (τ.app a) := fun a =>
    PrelaxTightTrans.isIso_app ((PseudoDoubleFunctor.forgetToPrelax D E).map τ) a
  have _ : ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m) := fun {a b} m =>
    PrelaxTightTrans.isIsoCell_appLoose ((PseudoDoubleFunctor.forgetToPrelax D E).map τ) m
  exact isIso_of_components τ

/-- A tight transformation of pseudo double functors is an isomorphism iff its image under the
forgetful functor to lax double functors is an isomorphism. -/
theorem isIso_iff_isIso_forgetToLax (τ : F ⟶ G) :
    IsIso τ ↔ IsIso ((PseudoDoubleFunctor.forgetToLax D E).map τ) :=
  (isIso_iff_isIso_forgetToPrelax τ).trans
    (LaxTightTrans.isIso_iff_isIso_forgetToPrelax
      ((PseudoDoubleFunctor.forgetToLax D E).map τ)).symm

/-- A tight transformation of pseudo double functors is an isomorphism iff its image under the
forgetful functor to oplax double functors is an isomorphism. -/
theorem isIso_iff_isIso_forgetToOplax (τ : F ⟶ G) :
    IsIso τ ↔ IsIso ((PseudoDoubleFunctor.forgetToOplax D E).map τ) :=
  (isIso_iff_isIso_forgetToPrelax τ).trans
    (OplaxTightTrans.isIso_iff_isIso_forgetToPrelax
      ((PseudoDoubleFunctor.forgetToOplax D E).map τ)).symm

/-- A tight transformation of pseudo double functors is an isomorphism iff all its tight components
are isomorphisms and all its loose component cells are invertible. -/
theorem isIso_iff (τ : F ⟶ G) :
    IsIso τ ↔
      (∀ a : D, IsIso (τ.app a)) ∧
      ∀ {a b : D} (m : Loose a b) [IsIso (τ.app a)] [IsIso (τ.app b)], IsIsoCell (τ.appLoose m) :=
  (isIso_iff_isIso_forgetToPrelax τ).trans
    (PrelaxTightTrans.isIso_iff ((PseudoDoubleFunctor.forgetToPrelax D E).map τ))

/-- A tight transformation of pseudo double functors is an isomorphism iff its induced natural
transformation on categories of loose arrows is a natural isomorphism. -/
theorem isIso_iff_isIso_toLooseArrowNatTrans (τ : F ⟶ G) :
    IsIso τ ↔ IsIso τ.toLooseArrowNatTrans :=
  (isIso_iff_isIso_forgetToPrelax τ).trans
    (PrelaxTightTrans.isIso_iff_isIso_toLooseArrowNatTrans
      ((PseudoDoubleFunctor.forgetToPrelax D E).map τ))

@[simp]
theorem inv_app (τ : F ⟶ G) [IsIso τ] (a : D) :
    (inv τ).app a = inv (τ.app a) := by
  have h := PrelaxTightTrans.inv_app ((PseudoDoubleFunctor.forgetToPrelax D E).map τ) a
  rw [← (PseudoDoubleFunctor.forgetToPrelax D E).map_inv τ] at h
  exact h

@[simp]
theorem inv_appLoose_cast (τ : F ⟶ G) [IsIso τ] {a b : D} (m : Loose a b) :
    ((inv τ).appLoose m).cast (inv_app τ a) (inv_app τ b) = invCell (τ.appLoose m) := by
  have hinv : inv ((PseudoDoubleFunctor.forgetToPrelax D E).map τ) =
      (PseudoDoubleFunctor.forgetToPrelax D E).map (inv τ) :=
    ((PseudoDoubleFunctor.forgetToPrelax D E).map_inv τ).symm
  have hcongr : ∀ φ : (PseudoDoubleFunctor.forgetToPrelax D E).obj G ⟶
      (PseudoDoubleFunctor.forgetToPrelax D E).obj F,
      φ = (PseudoDoubleFunctor.forgetToPrelax D E).map (inv τ) →
        HEq ((inv τ).appLoose m) (φ.appLoose m) := by
    rintro φ rfl
    rfl
  exact eq_of_heq <| (Cell.cast_heq _ _ _).trans <|
    (hcongr _ hinv).trans <|
    (Cell.cast_heq _ (PrelaxTightTrans.inv_app _ a) (PrelaxTightTrans.inv_app _ b)).symm.trans <|
    heq_of_eq (PrelaxTightTrans.inv_appLoose_cast
      ((PseudoDoubleFunctor.forgetToPrelax D E).map τ) m)

end Iso

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

instance : (PseudoDoubleFunctor.forgetToPrelax D E).ReflectsIsomorphisms where
  reflects τ _ := (isIso_iff_isIso_forgetToPrelax τ).mpr inferInstance

instance : (PseudoDoubleFunctor.forgetToLax D E).ReflectsIsomorphisms where
  reflects τ _ := (isIso_iff_isIso_forgetToLax τ).mpr inferInstance

instance : (PseudoDoubleFunctor.forgetToOplax D E).ReflectsIsomorphisms where
  reflects τ _ := (isIso_iff_isIso_forgetToOplax τ).mpr inferInstance

end

end PseudoTightTrans

end TauCeti
