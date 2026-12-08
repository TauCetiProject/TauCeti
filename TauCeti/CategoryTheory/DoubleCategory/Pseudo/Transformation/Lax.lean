/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Transformation.Prelax

/-!
# Lax tight transformations

A lax tight transformation `τ : LaxTightTrans F G` between lax double functors
`F G : LaxDoubleFunctor D E` is a prelax tight transformation between their underlying prelax
double functors that commutes with the unit and composition comparison cells `mapUnit` and
`mapComp`.

## Main declarations

* `TauCeti.LaxTightTrans`: lax tight transformations, extensionality (`ext_toPrelax`, `ext`,
  `ext'`), identity (`id`), vertical composition (`vcomp`), and the `Category` instance on
  `LaxDoubleFunctor D E`.
* `TauCeti.LaxTightTrans.whiskerLeft`, `TauCeti.LaxTightTrans.whiskerRight`,
  `TauCeti.LaxTightTrans.hcomp`, and `TauCeti.LaxTightTrans.hcomp_vcomp`: whiskering, horizontal
  composition, and the interchange law.
* `TauCeti.LaxTightTrans.isIso_iff`, `TauCeti.LaxTightTrans.isIso_iff_isIso_forgetToPrelax`, and
  `TauCeti.LaxTightTrans.isIso_iff_isIso_toLooseArrowNatTrans`: isomorphism characterizations for
  lax tight transformations.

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

/-! ### Lax tight transformations -/

/-- A lax tight transformation between lax double functors `F G : LaxDoubleFunctor D E`:
a prelax tight transformation between the underlying prelax double functors compatible with
`mapUnit` and `mapComp`. -/
structure LaxTightTrans
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F G : LaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E)
    extends PrelaxTightTrans F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor where
  /-- Compatibility with the unit comparison cells `mapUnit`. -/
  mapUnit_vcomp : ∀ a : D,
    PseudoDoubleCategoryStruct.vcomp (F.mapUnit a) (appLoose (looseId a))
        (Category.id_comp _) (Category.id_comp _) =
      PseudoDoubleCategoryStruct.vcomp (unitCell (app a)) (G.mapUnit a)
        (Category.comp_id _) (Category.comp_id _)
  /-- Compatibility with the composition comparison cells `mapComp`. -/
  mapComp_vcomp : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
    PseudoDoubleCategoryStruct.vcomp (F.mapComp m n) (appLoose (m ⊙ n))
        (Category.id_comp _) (Category.id_comp _) =
      PseudoDoubleCategoryStruct.vcomp (hcomp (appLoose m) (appLoose n)) (G.mapComp m n)
        (Category.comp_id _) (Category.comp_id _)

namespace LaxTightTrans

attribute [simp] mapUnit_vcomp mapComp_vcomp

section

variable {C : Type u₀} [Category.{v₀} C] [PseudoDoubleCategory.{u₀, v₀, w₀, x₀} C]
  {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-- Two lax tight transformations are equal when their underlying prelax tight transformations
agree. -/
@[ext]
theorem ext_toPrelax {F G : LaxDoubleFunctor D E} {τ σ : LaxTightTrans F G}
    (h : τ.toPrelaxTightTrans = σ.toPrelaxTightTrans) : τ = σ := by
  cases τ with | mk τpre _ _ =>
  cases σ with | mk σpre _ _ =>
  dsimp only at h
  subst h
  rfl

/-- Two lax tight transformations are equal when their tight components are equal and their loose
component cells are heterogeneously equal. -/
theorem ext' {F G : LaxDoubleFunctor D E} {τ σ : LaxTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b), HEq (τ.appLoose m) (σ.appLoose m)) :
    τ = σ :=
  ext_toPrelax (PrelaxTightTrans.ext' happ hloose)

/-- Two lax tight transformations are equal when their tight components agree and their loose
component cells agree after frame transport. -/
@[ext (iff := false)]
theorem ext {F G : LaxDoubleFunctor D E} {τ σ : LaxTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b),
      (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  ext_toPrelax (PrelaxTightTrans.ext happ hloose)

variable (F : LaxDoubleFunctor D E)

/-- The identity lax tight transformation on a lax double functor. -/
-- Exposed so `id_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def id : LaxTightTrans F F where
  toPrelaxTightTrans := PrelaxTightTrans.id F.toPrelaxDoubleFunctor
  mapUnit_vcomp a := by
    dsimp only [PrelaxTightTrans.id, NatTrans.id]
    rw [PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.unitCell_id,
      PseudoDoubleCategory.id_vcomp]
  mapComp_vcomp m n := by
    dsimp only [PrelaxTightTrans.id, NatTrans.id]
    rw [PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.hcomp_cellId,
      PseudoDoubleCategory.id_vcomp]

@[simp]
theorem id_toPrelaxTightTrans :
    (id F).toPrelaxTightTrans = PrelaxTightTrans.id F.toPrelaxDoubleFunctor := (rfl)

variable {F} {G H : LaxDoubleFunctor D E}

/-- Vertical composition of lax tight transformations. -/
-- Exposed so `vcomp_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def vcomp (τ : LaxTightTrans F G) (σ : LaxTightTrans G H) : LaxTightTrans F H where
  toPrelaxTightTrans := τ.toPrelaxTightTrans.vcomp σ.toPrelaxTightTrans
  mapUnit_vcomp a := by
    calc PseudoDoubleCategoryStruct.vcomp (F.mapUnit a)
          (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (looseId a)) (σ.appLoose (looseId a))
            rfl rfl)
          (Category.id_comp _) (Category.id_comp _)
        = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (F.mapUnit a) (τ.appLoose (looseId a))
              (Category.id_comp _) (Category.id_comp _))
            (σ.appLoose (looseId a)) rfl rfl :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (unitCell (τ.app a)) (G.mapUnit a)
              (Category.comp_id _) (Category.comp_id _))
            (σ.appLoose (looseId a)) rfl rfl := by
          rw [τ.mapUnit_vcomp a]
      _ = PseudoDoubleCategoryStruct.vcomp (unitCell (τ.app a))
            (PseudoDoubleCategoryStruct.vcomp (G.mapUnit a) (σ.appLoose (looseId a))
              (Category.id_comp _) (Category.id_comp _))
            rfl rfl :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (unitCell (τ.app a))
            (PseudoDoubleCategoryStruct.vcomp (unitCell (σ.app a)) (H.mapUnit a)
              (Category.comp_id _) (Category.comp_id _))
            rfl rfl := by
          rw [σ.mapUnit_vcomp a]
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (unitCell (τ.app a)) (unitCell (σ.app a)) rfl rfl)
            (H.mapUnit a) (Category.comp_id _) (Category.comp_id _) :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = PseudoDoubleCategoryStruct.vcomp (unitCell (τ.app a ≫ σ.app a)) (H.mapUnit a)
            (Category.comp_id _) (Category.comp_id _) := by
          rw [PseudoDoubleCategory.unitCell_comp (τ.app a) (σ.app a) rfl]
  mapComp_vcomp {a b c} m n := by
    calc PseudoDoubleCategoryStruct.vcomp (F.mapComp m n)
          (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (m ⊙ n)) (σ.appLoose (m ⊙ n)) rfl rfl)
          (Category.id_comp _) (Category.id_comp _)
        = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (F.mapComp m n) (τ.appLoose (m ⊙ n))
              (Category.id_comp _) (Category.id_comp _))
            (σ.appLoose (m ⊙ n)) rfl rfl :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (hcomp (τ.appLoose m) (τ.appLoose n)) (G.mapComp m n)
              (Category.comp_id _) (Category.comp_id _))
            (σ.appLoose (m ⊙ n)) rfl rfl := by
          rw [τ.mapComp_vcomp m n]
      _ = PseudoDoubleCategoryStruct.vcomp (hcomp (τ.appLoose m) (τ.appLoose n))
            (PseudoDoubleCategoryStruct.vcomp (G.mapComp m n) (σ.appLoose (m ⊙ n))
              (Category.id_comp _) (Category.id_comp _))
            rfl rfl :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (hcomp (τ.appLoose m) (τ.appLoose n))
            (PseudoDoubleCategoryStruct.vcomp (hcomp (σ.appLoose m) (σ.appLoose n)) (H.mapComp m n)
              (Category.comp_id _) (Category.comp_id _))
            rfl rfl := by
          rw [σ.mapComp_vcomp m n]
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (hcomp (τ.appLoose m) (τ.appLoose n))
              (hcomp (σ.appLoose m) (σ.appLoose n)) rfl rfl)
            (H.mapComp m n) (Category.comp_id _) (Category.comp_id _) :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = PseudoDoubleCategoryStruct.vcomp
            (hcomp (PseudoDoubleCategoryStruct.vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl)
              (PseudoDoubleCategoryStruct.vcomp (τ.appLoose n) (σ.appLoose n) rfl rfl))
            (H.mapComp m n) (Category.comp_id _) (Category.comp_id _) := by
          rw [PseudoDoubleCategory.interchange]

@[simp]
theorem vcomp_toPrelaxTightTrans (τ : LaxTightTrans F G) (σ : LaxTightTrans G H) :
    (τ.vcomp σ).toPrelaxTightTrans = τ.toPrelaxTightTrans.vcomp σ.toPrelaxTightTrans := (rfl)

end

end LaxTightTrans

namespace LaxDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- The category of lax double functors `D ⥤ E` and lax tight transformations. -/
instance instCategory :
    Category.{max u₁ v₂ w₁ x₂} (LaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E) where
  Hom F G := LaxTightTrans F G
  id F := LaxTightTrans.id F
  comp τ σ := LaxTightTrans.vcomp τ σ
  id_comp {X Y} τ := LaxTightTrans.ext_toPrelax
    (Category.id_comp (X := X.toPrelaxDoubleFunctor) (Y := Y.toPrelaxDoubleFunctor)
      τ.toPrelaxTightTrans)
  comp_id {X Y} τ := LaxTightTrans.ext_toPrelax
    (Category.comp_id (X := X.toPrelaxDoubleFunctor) (Y := Y.toPrelaxDoubleFunctor)
      τ.toPrelaxTightTrans)
  assoc τ σ ρ := LaxTightTrans.ext_toPrelax
    (PrelaxTightTrans.vcomp_assoc τ.toPrelaxTightTrans σ.toPrelaxTightTrans ρ.toPrelaxTightTrans)

/-- Two morphisms of lax double functors are equal when their tight components agree and their
loose component cells agree after frame transport. -/
@[ext (iff := false)]
theorem hom_ext {F G : LaxDoubleFunctor D E} {τ σ : F ⟶ G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b),
      (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  LaxTightTrans.ext happ hloose

@[simp]
theorem id_toPrelaxTightTrans (F : LaxDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toPrelaxTightTrans = 𝟙 F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem comp_toPrelaxTightTrans {F G H : LaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toPrelaxTightTrans = τ.toPrelaxTightTrans.vcomp σ.toPrelaxTightTrans := (rfl)

theorem id_app (F : LaxDoubleFunctor D E) (a : D) :
    (𝟙 F : F ⟶ F).app a = 𝟙 (F.obj a) := (rfl)

@[simp]
theorem id_appLoose (F : LaxDoubleFunctor D E) {a b : D} (m : Loose a b) :
    (𝟙 F : F ⟶ F).appLoose m = cellId (F.mapLoose m) := (rfl)

theorem comp_app {F G H : LaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) (a : D) :
    (τ ≫ σ).app a = τ.app a ≫ σ.app a := (rfl)

@[simp]
theorem comp_appLoose {F G H : LaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H)
    {a b : D} (m : Loose a b) :
    (τ ≫ σ).appLoose m =
      PseudoDoubleCategoryStruct.vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl := (rfl)

variable (D E)

/-- The forgetful functor from lax double functors to prelax double functors. -/
-- Exposed so `obj` and `map` reduce in dependent types of `forgetToPrelax_map`.
@[expose] def forgetToPrelax :
    LaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E where
  obj F := F.toPrelaxDoubleFunctor
  map τ := τ.toPrelaxTightTrans

@[simp]
theorem forgetToPrelax_obj (F : LaxDoubleFunctor D E) :
    (forgetToPrelax D E).obj F = F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem forgetToPrelax_map {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) :
    (forgetToPrelax D E).map τ = τ.toPrelaxTightTrans := (rfl)

instance : (forgetToPrelax D E).Faithful where
  map_injective h := LaxTightTrans.ext_toPrelax h

end

end LaxDoubleFunctor

namespace LaxTightTrans

section Whisker

variable {C : Type u₀} [Category.{v₀} C] [PseudoDoubleCategory.{u₀, v₀, w₀, x₀} C]
  {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-- Left whiskering of a lax tight transformation by a lax double functor. -/
-- Exposed so `whiskerLeft_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def whiskerLeft (H : LaxDoubleFunctor C D) {F G : LaxDoubleFunctor D E}
    (τ : LaxTightTrans F G) : LaxTightTrans (H.comp F) (H.comp G) where
  toPrelaxTightTrans := PrelaxTightTrans.whiskerLeft H.toPrelaxDoubleFunctor τ.toPrelaxTightTrans
  mapUnit_vcomp c := by
    calc PseudoDoubleCategoryStruct.vcomp
          (Globular.comp (F.mapUnit (H.obj c)) (F.mapGlobular (H.mapUnit c)))
          (τ.appLoose (H.mapLoose (looseId c))) (Category.id_comp _) (Category.id_comp _)
        = PseudoDoubleCategoryStruct.vcomp (F.mapUnit (H.obj c))
            (PseudoDoubleCategoryStruct.vcomp (F.mapGlobular (H.mapUnit c))
              (τ.appLoose (H.mapLoose (looseId c))) (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _) :=
          Globular.comp_vcomp _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (F.mapUnit (H.obj c))
            (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (looseId (H.obj c)))
              (G.mapGlobular (H.mapUnit c)) (Category.comp_id _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [τ.toPrelaxTightTrans.naturality_globular (H.mapUnit c)]
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (F.mapUnit (H.obj c))
              (τ.appLoose (looseId (H.obj c))) (Category.id_comp _) (Category.id_comp _))
            (G.mapGlobular (H.mapUnit c)) (Category.comp_id _) (Category.comp_id _) :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (unitCell (τ.app (H.obj c))) (G.mapUnit (H.obj c))
              (Category.comp_id _) (Category.comp_id _))
            (G.mapGlobular (H.mapUnit c)) (Category.comp_id _) (Category.comp_id _) := by
          rw [τ.mapUnit_vcomp (H.obj c)]
      _ = PseudoDoubleCategoryStruct.vcomp (unitCell (τ.app (H.obj c)))
            (Globular.comp (G.mapUnit (H.obj c)) (G.mapGlobular (H.mapUnit c)))
            (Category.comp_id _) (Category.comp_id _) := by
          rw [← Globular.vcomp_comp]
  mapComp_vcomp {a b c} m n := by
    calc PseudoDoubleCategoryStruct.vcomp
          (Globular.comp (F.mapComp (H.mapLoose m) (H.mapLoose n))
            (F.mapGlobular (H.mapComp m n)))
          (τ.appLoose (H.mapLoose (m ⊙ n))) (Category.id_comp _) (Category.id_comp _)
        = PseudoDoubleCategoryStruct.vcomp (F.mapComp (H.mapLoose m) (H.mapLoose n))
            (PseudoDoubleCategoryStruct.vcomp (F.mapGlobular (H.mapComp m n))
              (τ.appLoose (H.mapLoose (m ⊙ n))) (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _) :=
          Globular.comp_vcomp _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (F.mapComp (H.mapLoose m) (H.mapLoose n))
            (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (H.mapLoose m ⊙ H.mapLoose n))
              (G.mapGlobular (H.mapComp m n)) (Category.comp_id _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [τ.toPrelaxTightTrans.naturality_globular (H.mapComp m n)]
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (F.mapComp (H.mapLoose m) (H.mapLoose n))
              (τ.appLoose (H.mapLoose m ⊙ H.mapLoose n))
              (Category.id_comp _) (Category.id_comp _))
            (G.mapGlobular (H.mapComp m n)) (Category.comp_id _) (Category.comp_id _) :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp
              (hcomp (τ.appLoose (H.mapLoose m)) (τ.appLoose (H.mapLoose n)))
              (G.mapComp (H.mapLoose m) (H.mapLoose n))
              (Category.comp_id _) (Category.comp_id _))
            (G.mapGlobular (H.mapComp m n)) (Category.comp_id _) (Category.comp_id _) := by
          rw [τ.mapComp_vcomp (H.mapLoose m) (H.mapLoose n)]
      _ = PseudoDoubleCategoryStruct.vcomp
            (hcomp (τ.appLoose (H.mapLoose m)) (τ.appLoose (H.mapLoose n)))
            (Globular.comp (G.mapComp (H.mapLoose m) (H.mapLoose n))
              (G.mapGlobular (H.mapComp m n)))
            (Category.comp_id _) (Category.comp_id _) := by
          rw [← Globular.vcomp_comp]

@[simp]
theorem whiskerLeft_toPrelaxTightTrans (H : LaxDoubleFunctor C D) {F G : LaxDoubleFunctor D E}
    (τ : LaxTightTrans F G) :
    (whiskerLeft H τ).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerLeft H.toPrelaxDoubleFunctor τ.toPrelaxTightTrans := (rfl)

@[simp]
theorem whiskerLeft_id (H : LaxDoubleFunctor C D) (F : LaxDoubleFunctor D E) :
    whiskerLeft H (id F) = id (H.comp F) :=
  ext_toPrelax (PrelaxTightTrans.whiskerLeft_id _ _)

@[simp]
theorem whiskerLeft_vcomp (H : LaxDoubleFunctor C D) {F₁ F₂ F₃ : LaxDoubleFunctor D E}
    (τ : LaxTightTrans F₁ F₂) (σ : LaxTightTrans F₂ F₃) :
    whiskerLeft H (τ.vcomp σ) = (whiskerLeft H τ).vcomp (whiskerLeft H σ) :=
  ext_toPrelax (PrelaxTightTrans.whiskerLeft_vcomp _ _ _)

/-- Right whiskering of a lax tight transformation by a lax double functor. -/
-- Exposed so `whiskerRight_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def whiskerRight {F G : LaxDoubleFunctor D E} (τ : LaxTightTrans F G)
    (H : LaxDoubleFunctor E K) : LaxTightTrans (F.comp H) (G.comp H) where
  toPrelaxTightTrans := PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor
  mapUnit_vcomp a := by
    calc PseudoDoubleCategoryStruct.vcomp
          (Globular.comp (H.mapUnit (F.obj a)) (H.mapGlobular (F.mapUnit a)))
          (H.mapCell (τ.appLoose (looseId a))) (Category.id_comp _) (Category.id_comp _)
        = PseudoDoubleCategoryStruct.vcomp (H.mapUnit (F.obj a))
            (PseudoDoubleCategoryStruct.vcomp (H.mapGlobular (F.mapUnit a))
              (H.mapCell (τ.appLoose (looseId a))) (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _) :=
          Globular.comp_vcomp _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (H.mapUnit (F.obj a))
            (H.mapCell (PseudoDoubleCategoryStruct.vcomp (F.mapUnit a) (τ.appLoose (looseId a))
              (Category.id_comp _) (Category.id_comp _)))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [H.mapGlobular_vcomp]
      _ = PseudoDoubleCategoryStruct.vcomp (H.mapUnit (F.obj a))
            (H.mapCell (PseudoDoubleCategoryStruct.vcomp (unitCell (τ.app a)) (G.mapUnit a)
              (Category.comp_id _) (Category.comp_id _)))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [τ.mapUnit_vcomp a]
      _ = PseudoDoubleCategoryStruct.vcomp (H.mapUnit (F.obj a))
            (PseudoDoubleCategoryStruct.vcomp (H.mapCell (unitCell (τ.app a)))
              (H.mapGlobular (G.mapUnit a)) (Category.comp_id _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [← H.vcomp_mapGlobular]
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (H.mapUnit (F.obj a))
              (H.mapCell (unitCell (τ.app a))) (Category.id_comp _) (Category.id_comp _))
            (H.mapGlobular (G.mapUnit a)) (Category.comp_id _) (Category.comp_id _) :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (unitCell (H.map (τ.app a))) (H.mapUnit (G.obj a))
              (Category.comp_id _) (Category.comp_id _))
            (H.mapGlobular (G.mapUnit a)) (Category.comp_id _) (Category.comp_id _) := by
          rw [← H.mapUnit_naturality (τ.app a)]
      _ = PseudoDoubleCategoryStruct.vcomp (unitCell (H.map (τ.app a)))
            (Globular.comp (H.mapUnit (G.obj a)) (H.mapGlobular (G.mapUnit a)))
            (Category.comp_id _) (Category.comp_id _) := by
          rw [← Globular.vcomp_comp]
  mapComp_vcomp {a b c} m n := by
    calc PseudoDoubleCategoryStruct.vcomp
          (Globular.comp (H.mapComp (F.mapLoose m) (F.mapLoose n))
            (H.mapGlobular (F.mapComp m n)))
          (H.mapCell (τ.appLoose (m ⊙ n))) (Category.id_comp _) (Category.id_comp _)
        = PseudoDoubleCategoryStruct.vcomp (H.mapComp (F.mapLoose m) (F.mapLoose n))
            (PseudoDoubleCategoryStruct.vcomp (H.mapGlobular (F.mapComp m n))
              (H.mapCell (τ.appLoose (m ⊙ n))) (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _) :=
          Globular.comp_vcomp _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (H.mapComp (F.mapLoose m) (F.mapLoose n))
            (H.mapCell (PseudoDoubleCategoryStruct.vcomp (F.mapComp m n) (τ.appLoose (m ⊙ n))
              (Category.id_comp _) (Category.id_comp _)))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [H.mapGlobular_vcomp]
      _ = PseudoDoubleCategoryStruct.vcomp (H.mapComp (F.mapLoose m) (F.mapLoose n))
            (H.mapCell (PseudoDoubleCategoryStruct.vcomp
              (hcomp (τ.appLoose m) (τ.appLoose n)) (G.mapComp m n)
              (Category.comp_id _) (Category.comp_id _)))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [τ.mapComp_vcomp m n]
      _ = PseudoDoubleCategoryStruct.vcomp (H.mapComp (F.mapLoose m) (F.mapLoose n))
            (PseudoDoubleCategoryStruct.vcomp (H.mapCell (hcomp (τ.appLoose m) (τ.appLoose n)))
              (H.mapGlobular (G.mapComp m n)) (Category.comp_id _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [← H.vcomp_mapGlobular]
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (H.mapComp (F.mapLoose m) (F.mapLoose n))
              (H.mapCell (hcomp (τ.appLoose m) (τ.appLoose n)))
              (Category.id_comp _) (Category.id_comp _))
            (H.mapGlobular (G.mapComp m n)) (Category.comp_id _) (Category.comp_id _) :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp
              (hcomp (H.mapCell (τ.appLoose m)) (H.mapCell (τ.appLoose n)))
              (H.mapComp (G.mapLoose m) (G.mapLoose n))
              (Category.comp_id _) (Category.comp_id _))
            (H.mapGlobular (G.mapComp m n)) (Category.comp_id _) (Category.comp_id _) := by
          rw [← H.mapComp_naturality (τ.appLoose m) (τ.appLoose n)]
      _ = PseudoDoubleCategoryStruct.vcomp
            (hcomp (H.mapCell (τ.appLoose m)) (H.mapCell (τ.appLoose n)))
            (Globular.comp (H.mapComp (G.mapLoose m) (G.mapLoose n))
              (H.mapGlobular (G.mapComp m n)))
            (Category.comp_id _) (Category.comp_id _) := by
          rw [← Globular.vcomp_comp]

@[simp]
theorem whiskerRight_toPrelaxTightTrans {F G : LaxDoubleFunctor D E} (τ : LaxTightTrans F G)
    (H : LaxDoubleFunctor E K) :
    (whiskerRight τ H).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem whiskerRight_id (F : LaxDoubleFunctor D E) (H : LaxDoubleFunctor E K) :
    whiskerRight (id F) H = id (F.comp H) :=
  ext_toPrelax (PrelaxTightTrans.whiskerRight_id _ _)

@[simp]
theorem whiskerRight_vcomp {F₁ F₂ F₃ : LaxDoubleFunctor D E}
    (τ : LaxTightTrans F₁ F₂) (σ : LaxTightTrans F₂ F₃) (H : LaxDoubleFunctor E K) :
    whiskerRight (τ.vcomp σ) H = (whiskerRight τ H).vcomp (whiskerRight σ H) :=
  ext_toPrelax (PrelaxTightTrans.whiskerRight_vcomp _ _ _)

/-- Whiskering exchange law for lax tight transformations. -/
theorem whisker_exchange {F₁ G₁ : LaxDoubleFunctor D E} {F₂ G₂ : LaxDoubleFunctor E K}
    (τ : LaxTightTrans F₁ G₁) (σ : LaxTightTrans F₂ G₂) :
    (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ) =
      (whiskerLeft F₁ σ).vcomp (whiskerRight τ G₂) :=
  ext_toPrelax (PrelaxTightTrans.whisker_exchange _ _)

/-- Horizontal composition of lax tight transformations. -/
-- Exposed so `hcomp_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def hcomp {F₁ G₁ : LaxDoubleFunctor D E} {F₂ G₂ : LaxDoubleFunctor E K}
    (τ : LaxTightTrans F₁ G₁) (σ : LaxTightTrans F₂ G₂) :
    LaxTightTrans (F₁.comp F₂) (G₁.comp G₂) :=
  (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ)

theorem hcomp_def {F₁ G₁ : LaxDoubleFunctor D E} {F₂ G₂ : LaxDoubleFunctor E K}
    (τ : LaxTightTrans F₁ G₁) (σ : LaxTightTrans F₂ G₂) :
    hcomp τ σ = (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ) := (rfl)

@[simp]
theorem hcomp_toPrelaxTightTrans {F₁ G₁ : LaxDoubleFunctor D E} {F₂ G₂ : LaxDoubleFunctor E K}
    (τ : LaxTightTrans F₁ G₁) (σ : LaxTightTrans F₂ G₂) :
    (hcomp τ σ).toPrelaxTightTrans =
      PrelaxTightTrans.hcomp τ.toPrelaxTightTrans σ.toPrelaxTightTrans := (rfl)

@[simp]
theorem hcomp_id (F₁ : LaxDoubleFunctor D E) (F₂ : LaxDoubleFunctor E K) :
    hcomp (id F₁) (id F₂) = id (F₁.comp F₂) :=
  ext_toPrelax (PrelaxTightTrans.hcomp_id _ _)

/-- The interchange law between horizontal and vertical composition of lax tight
transformations. -/
theorem hcomp_vcomp {F₁ G₁ H₁ : LaxDoubleFunctor D E} {F₂ G₂ H₂ : LaxDoubleFunctor E K}
    (τ₁ : LaxTightTrans F₁ G₁) (τ₂ : LaxTightTrans G₁ H₁)
    (σ₁ : LaxTightTrans F₂ G₂) (σ₂ : LaxTightTrans G₂ H₂) :
    hcomp (τ₁.vcomp τ₂) (σ₁.vcomp σ₂) = (hcomp τ₁ σ₁).vcomp (hcomp τ₂ σ₂) :=
  ext_toPrelax (PrelaxTightTrans.hcomp_vcomp _ _ _ _)

end Whisker

/-! ### Characterization of isomorphisms -/

section Iso

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {F G : LaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E}

instance isIso_app (τ : F ⟶ G) [IsIso τ] (a : D) : IsIso (τ.app a) :=
  inferInstanceAs (IsIso (((LaxDoubleFunctor.forgetToPrelax D E).map τ).app a))

instance isIsoCell_appLoose (τ : F ⟶ G) [IsIso τ] {a b : D} (m : Loose a b) :
    IsIsoCell (τ.appLoose m) :=
  inferInstanceAs (IsIsoCell (((LaxDoubleFunctor.forgetToPrelax D E).map τ).appLoose m))

/-- Construct the inverse lax tight transformation from pointwise invertible tight and loose
components. -/
-- Exposed so `invOfComponents_toPrelaxTightTrans` computes in dependent cell types.
@[expose] noncomputable def invOfComponents (τ : LaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    LaxTightTrans G F where
  toPrelaxTightTrans := τ.toPrelaxTightTrans.invOfComponents
  mapUnit_vcomp a := by
    simp only [PrelaxTightTrans.invOfComponents_appLoose]
    rw [← IsIsoCell.toCellIso_inv (τ.appLoose (looseId a)), eq_comm]
    refine ((IsIsoCell.toCellIso (τ.appLoose (looseId a))).eq_vcomp_inv_iff _ _
      (hf := by simp) (hg := by simp) (hf' := by simp) (hg' := by simp)).mpr ?_
    simp only [IsIsoCell.toCellIso_hom]
    calc PseudoDoubleCategoryStruct.vcomp
          (PseudoDoubleCategoryStruct.vcomp (unitCell (inv (τ.app a))) (F.mapUnit a)
            (Category.comp_id _) (Category.comp_id _))
          (τ.appLoose (looseId a)) (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)
        = PseudoDoubleCategoryStruct.vcomp (unitCell (inv (τ.app a)))
            (PseudoDoubleCategoryStruct.vcomp (F.mapUnit a) (τ.appLoose (looseId a))
              (Category.id_comp _) (Category.id_comp _))
            (IsIso.inv_hom_id _) (IsIso.inv_hom_id _) :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (unitCell (inv (τ.app a)))
            (PseudoDoubleCategoryStruct.vcomp (unitCell (τ.app a)) (G.mapUnit a)
              (Category.comp_id _) (Category.comp_id _))
            (IsIso.inv_hom_id _) (IsIso.inv_hom_id _) := by
          rw [τ.mapUnit_vcomp a]
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (unitCell (inv (τ.app a))) (unitCell (τ.app a))
              (IsIso.inv_hom_id _) (IsIso.inv_hom_id _))
            (G.mapUnit a) (Category.id_comp _) (Category.id_comp _) :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = G.mapUnit a := by
          rw [PseudoDoubleCategory.unitCell_comp (inv (τ.app a)) (τ.app a) (IsIso.inv_hom_id _),
            PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp]
  mapComp_vcomp {a b c} m n := by
    simp only [PrelaxTightTrans.invOfComponents_appLoose]
    rw [← IsIsoCell.toCellIso_inv (τ.appLoose (m ⊙ n)), eq_comm]
    refine ((IsIsoCell.toCellIso (τ.appLoose (m ⊙ n))).eq_vcomp_inv_iff _ _
      (hf := by simp) (hg := by simp) (hf' := by simp) (hg' := by simp)).mpr ?_
    simp only [IsIsoCell.toCellIso_hom]
    calc PseudoDoubleCategoryStruct.vcomp
          (PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.hcomp
              (invCell (τ.appLoose m)) (invCell (τ.appLoose n)))
            (F.mapComp m n) (Category.comp_id _) (Category.comp_id _))
          (τ.appLoose (m ⊙ n)) (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)
        = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.hcomp
              (invCell (τ.appLoose m)) (invCell (τ.appLoose n)))
            (PseudoDoubleCategoryStruct.vcomp (F.mapComp m n) (τ.appLoose (m ⊙ n))
              (Category.id_comp _) (Category.id_comp _))
            (IsIso.inv_hom_id _) (IsIso.inv_hom_id _) :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.hcomp
              (invCell (τ.appLoose m)) (invCell (τ.appLoose n)))
            (PseudoDoubleCategoryStruct.vcomp
              (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
              (G.mapComp m n) (Category.comp_id _) (Category.comp_id _))
            (IsIso.inv_hom_id _) (IsIso.inv_hom_id _) := by
          rw [τ.mapComp_vcomp m n]
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp
              (PseudoDoubleCategoryStruct.hcomp
                (invCell (τ.appLoose m)) (invCell (τ.appLoose n)))
              (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
              (IsIso.inv_hom_id _) (IsIso.inv_hom_id _))
            (G.mapComp m n) (Category.id_comp _) (Category.id_comp _) :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = G.mapComp m n := by
          rw [← PseudoDoubleCategory.interchange _ _ _ _
            (IsIso.inv_hom_id (τ.app a)) (IsIso.inv_hom_id (τ.app b))
            (IsIso.inv_hom_id (τ.app c)),
            invCell_vcomp (τ.appLoose m), invCell_vcomp (τ.appLoose n),
            PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.id_vcomp]

@[simp]
theorem invOfComponents_toPrelaxTightTrans (τ : LaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    τ.invOfComponents.toPrelaxTightTrans = τ.toPrelaxTightTrans.invOfComponents := (rfl)

@[simp]
theorem vcomp_invOfComponents (τ : LaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    τ.vcomp τ.invOfComponents = id F :=
  ext_toPrelax (PrelaxTightTrans.vcomp_invOfComponents τ.toPrelaxTightTrans)

@[simp]
theorem invOfComponents_vcomp (τ : LaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    τ.invOfComponents.vcomp τ = id G :=
  ext_toPrelax (PrelaxTightTrans.invOfComponents_vcomp τ.toPrelaxTightTrans)

/-- A lax tight transformation is an isomorphism if all its tight components are isomorphisms and
all its loose component cells are invertible. -/
theorem isIso_of_components (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    IsIso τ :=
  ⟨⟨τ.invOfComponents, vcomp_invOfComponents τ, invOfComponents_vcomp τ⟩⟩

/-- A lax tight transformation is an isomorphism iff its image under the forgetful functor to
prelax double functors is an isomorphism. -/
theorem isIso_iff_isIso_forgetToPrelax (τ : F ⟶ G) :
    IsIso τ ↔ IsIso ((LaxDoubleFunctor.forgetToPrelax D E).map τ) := by
  refine ⟨fun _ => (LaxDoubleFunctor.forgetToPrelax D E).map_isIso τ, fun _ => ?_⟩
  have _ : ∀ a : D, IsIso (τ.app a) := fun a =>
    PrelaxTightTrans.isIso_app ((LaxDoubleFunctor.forgetToPrelax D E).map τ) a
  have _ : ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m) := fun {a b} m =>
    PrelaxTightTrans.isIsoCell_appLoose ((LaxDoubleFunctor.forgetToPrelax D E).map τ) m
  exact isIso_of_components τ

/-- A lax tight transformation is an isomorphism iff all its tight components are isomorphisms and
all its loose component cells are invertible. -/
theorem isIso_iff (τ : F ⟶ G) :
    IsIso τ ↔
      (∀ a : D, IsIso (τ.app a)) ∧
      ∀ {a b : D} (m : Loose a b) [IsIso (τ.app a)] [IsIso (τ.app b)], IsIsoCell (τ.appLoose m) :=
  (isIso_iff_isIso_forgetToPrelax τ).trans
    (PrelaxTightTrans.isIso_iff ((LaxDoubleFunctor.forgetToPrelax D E).map τ))

/-- A lax tight transformation is an isomorphism iff its induced natural transformation on
categories of loose arrows is a natural isomorphism. -/
theorem isIso_iff_isIso_toLooseArrowNatTrans (τ : F ⟶ G) :
    IsIso τ ↔ IsIso τ.toLooseArrowNatTrans :=
  (isIso_iff_isIso_forgetToPrelax τ).trans
    (PrelaxTightTrans.isIso_iff_isIso_toLooseArrowNatTrans
      ((LaxDoubleFunctor.forgetToPrelax D E).map τ))

@[simp]
theorem inv_app (τ : F ⟶ G) [IsIso τ] (a : D) :
    (inv τ).app a = inv (τ.app a) := by
  have h := PrelaxTightTrans.inv_app ((LaxDoubleFunctor.forgetToPrelax D E).map τ) a
  rw [← (LaxDoubleFunctor.forgetToPrelax D E).map_inv τ] at h
  exact h

@[simp]
theorem inv_appLoose_cast (τ : F ⟶ G) [IsIso τ] {a b : D} (m : Loose a b) :
    ((inv τ).appLoose m).cast (inv_app τ a) (inv_app τ b) = invCell (τ.appLoose m) := by
  have hinv : inv ((LaxDoubleFunctor.forgetToPrelax D E).map τ) =
      (LaxDoubleFunctor.forgetToPrelax D E).map (inv τ) :=
    ((LaxDoubleFunctor.forgetToPrelax D E).map_inv τ).symm
  have hcongr : ∀ φ : (LaxDoubleFunctor.forgetToPrelax D E).obj G ⟶
      (LaxDoubleFunctor.forgetToPrelax D E).obj F,
      φ = (LaxDoubleFunctor.forgetToPrelax D E).map (inv τ) →
        HEq ((inv τ).appLoose m) (φ.appLoose m) := by
    rintro φ rfl
    rfl
  exact eq_of_heq <| (Cell.cast_heq _ _ _).trans <|
    (hcongr _ hinv).trans <|
    (Cell.cast_heq _ (PrelaxTightTrans.inv_app _ a) (PrelaxTightTrans.inv_app _ b)).symm.trans <|
    heq_of_eq (PrelaxTightTrans.inv_appLoose_cast
      ((LaxDoubleFunctor.forgetToPrelax D E).map τ) m)

end Iso

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

instance : (LaxDoubleFunctor.forgetToPrelax D E).ReflectsIsomorphisms where
  reflects τ _ := (isIso_iff_isIso_forgetToPrelax τ).mpr inferInstance

end

end LaxTightTrans

end TauCeti
