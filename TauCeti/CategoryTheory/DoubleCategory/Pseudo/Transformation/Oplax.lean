/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Transformation.Prelax

/-!
# Oplax tight transformations

An oplax tight transformation `τ : OplaxTightTrans F G` between oplax double functors
`F G : OplaxDoubleFunctor D E` is a prelax tight transformation between their underlying prelax
double functors that commutes with the oplax unit and composition comparison cells `mapUnit` and
`mapComp`.

## Main declarations

* `TauCeti.OplaxTightTrans`: oplax tight transformations, extensionality (`ext_toPrelax`, `ext`,
  `ext'`), identity (`id`), vertical composition (`vcomp`), and the `Category` instance on
  `OplaxDoubleFunctor D E`.
* `TauCeti.OplaxTightTrans.whiskerLeft`, `TauCeti.OplaxTightTrans.whiskerRight`,
  `TauCeti.OplaxTightTrans.hcomp`, and `TauCeti.OplaxTightTrans.hcomp_vcomp`: whiskering, horizontal
  composition, and the interchange law.
* `TauCeti.OplaxTightTrans.isIso_iff`, `TauCeti.OplaxTightTrans.isIso_iff_isIso_forgetToPrelax`,
  and `TauCeti.OplaxTightTrans.isIso_iff_isIso_toLooseArrowNatTrans`: isomorphism characterizations
  for oplax tight transformations.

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

/-! ### Oplax tight transformations -/

/-- An oplax tight transformation between oplax double functors `F G : OplaxDoubleFunctor D E`:
a prelax tight transformation between the underlying prelax double functors compatible with
`mapUnit` and `mapComp`. -/
structure OplaxTightTrans
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F G : OplaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E)
    extends PrelaxTightTrans F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor where
  /-- Compatibility with the oplax unit comparison cells `mapUnit`. -/
  vcomp_mapUnit : ∀ a : D,
    PseudoDoubleCategoryStruct.vcomp (appLoose (looseId a)) (G.mapUnit a)
        (Category.comp_id _) (Category.comp_id _) =
      PseudoDoubleCategoryStruct.vcomp (F.mapUnit a) (unitCell (app a))
        (Category.id_comp _) (Category.id_comp _)
  /-- Compatibility with the oplax composition comparison cells `mapComp`. -/
  vcomp_mapComp : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
    PseudoDoubleCategoryStruct.vcomp (appLoose (m ⊙ n)) (G.mapComp m n)
        (Category.comp_id _) (Category.comp_id _) =
      PseudoDoubleCategoryStruct.vcomp (F.mapComp m n)
        (PseudoDoubleCategoryStruct.hcomp (appLoose m) (appLoose n))
        (Category.id_comp _) (Category.id_comp _)

namespace OplaxTightTrans

attribute [simp] vcomp_mapUnit vcomp_mapComp

section

variable {C : Type u₀} [Category.{v₀} C] [PseudoDoubleCategory.{u₀, v₀, w₀, x₀} C]
  {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-- Two oplax tight transformations are equal when their underlying prelax tight transformations
agree. -/
@[ext]
theorem ext_toPrelax {F G : OplaxDoubleFunctor D E} {τ σ : OplaxTightTrans F G}
    (h : τ.toPrelaxTightTrans = σ.toPrelaxTightTrans) : τ = σ := by
  cases τ with | mk τpre _ _ =>
  cases σ with | mk σpre _ _ =>
  dsimp only at h
  subst h
  rfl

/-- Two oplax tight transformations are equal when their tight components are equal and their
loose component cells are heterogeneously equal. -/
theorem ext' {F G : OplaxDoubleFunctor D E} {τ σ : OplaxTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b), HEq (τ.appLoose m) (σ.appLoose m)) :
    τ = σ :=
  ext_toPrelax (PrelaxTightTrans.ext' happ hloose)

/-- Two oplax tight transformations are equal when their tight components agree and their loose
component cells agree after frame transport. -/
@[ext (iff := false)]
theorem ext {F G : OplaxDoubleFunctor D E} {τ σ : OplaxTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b),
      (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  ext_toPrelax (PrelaxTightTrans.ext happ hloose)

variable (F : OplaxDoubleFunctor D E)

/-- The identity oplax tight transformation on an oplax double functor. -/
-- Exposed so `id_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def id : OplaxTightTrans F F where
  toPrelaxTightTrans := PrelaxTightTrans.id F.toPrelaxDoubleFunctor
  vcomp_mapUnit a := by
    dsimp only [PrelaxTightTrans.id, NatTrans.id]
    rw [PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.unitCell_id,
      PseudoDoubleCategory.vcomp_id]
  vcomp_mapComp m n := by
    dsimp only [PrelaxTightTrans.id, NatTrans.id]
    rw [PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.hcomp_cellId,
      PseudoDoubleCategory.vcomp_id]

@[simp]
theorem id_toPrelaxTightTrans :
    (id F).toPrelaxTightTrans = PrelaxTightTrans.id F.toPrelaxDoubleFunctor := (rfl)

variable {F} {G H : OplaxDoubleFunctor D E}

/-- Vertical composition of oplax tight transformations. -/
-- Exposed so `vcomp_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def vcomp (τ : OplaxTightTrans F G) (σ : OplaxTightTrans G H) :
    OplaxTightTrans F H where
  toPrelaxTightTrans := τ.toPrelaxTightTrans.vcomp σ.toPrelaxTightTrans
  vcomp_mapUnit a := by
    calc PseudoDoubleCategoryStruct.vcomp
          (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (looseId a)) (σ.appLoose (looseId a))
            rfl rfl)
          (H.mapUnit a) (Category.comp_id _) (Category.comp_id _)
        = PseudoDoubleCategoryStruct.vcomp (τ.appLoose (looseId a))
            (PseudoDoubleCategoryStruct.vcomp (σ.appLoose (looseId a)) (H.mapUnit a)
              (Category.comp_id _) (Category.comp_id _))
            rfl rfl :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (τ.appLoose (looseId a))
            (PseudoDoubleCategoryStruct.vcomp (G.mapUnit a) (unitCell (σ.app a))
              (Category.id_comp _) (Category.id_comp _))
            rfl rfl := by
          rw [σ.vcomp_mapUnit a]
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (looseId a)) (G.mapUnit a)
              (Category.comp_id _) (Category.comp_id _))
            (unitCell (σ.app a)) rfl rfl :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (F.mapUnit a) (unitCell (τ.app a))
              (Category.id_comp _) (Category.id_comp _))
            (unitCell (σ.app a)) rfl rfl := by
          rw [τ.vcomp_mapUnit a]
      _ = PseudoDoubleCategoryStruct.vcomp (F.mapUnit a)
            (PseudoDoubleCategoryStruct.vcomp (unitCell (τ.app a)) (unitCell (σ.app a)) rfl rfl)
            (Category.id_comp _) (Category.id_comp _) :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (F.mapUnit a) (unitCell (τ.app a ≫ σ.app a))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [PseudoDoubleCategory.unitCell_comp (τ.app a) (σ.app a) rfl]
  vcomp_mapComp {a b c} m n := by
    calc PseudoDoubleCategoryStruct.vcomp
          (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (m ⊙ n)) (σ.appLoose (m ⊙ n)) rfl rfl)
          (H.mapComp m n) (Category.comp_id _) (Category.comp_id _)
        = PseudoDoubleCategoryStruct.vcomp (τ.appLoose (m ⊙ n))
            (PseudoDoubleCategoryStruct.vcomp (σ.appLoose (m ⊙ n)) (H.mapComp m n)
              (Category.comp_id _) (Category.comp_id _))
            rfl rfl :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (τ.appLoose (m ⊙ n))
            (PseudoDoubleCategoryStruct.vcomp (G.mapComp m n)
              (PseudoDoubleCategoryStruct.hcomp (σ.appLoose m) (σ.appLoose n))
              (Category.id_comp _) (Category.id_comp _))
            rfl rfl := by
          rw [σ.vcomp_mapComp m n]
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (m ⊙ n)) (G.mapComp m n)
              (Category.comp_id _) (Category.comp_id _))
            (PseudoDoubleCategoryStruct.hcomp (σ.appLoose m) (σ.appLoose n)) rfl rfl :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (F.mapComp m n)
              (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
              (Category.id_comp _) (Category.id_comp _))
            (PseudoDoubleCategoryStruct.hcomp (σ.appLoose m) (σ.appLoose n)) rfl rfl := by
          rw [τ.vcomp_mapComp m n]
      _ = PseudoDoubleCategoryStruct.vcomp (F.mapComp m n)
            (PseudoDoubleCategoryStruct.vcomp
              (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
              (PseudoDoubleCategoryStruct.hcomp (σ.appLoose m) (σ.appLoose n)) rfl rfl)
            (Category.id_comp _) (Category.id_comp _) :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (F.mapComp m n)
            (PseudoDoubleCategoryStruct.hcomp
              (PseudoDoubleCategoryStruct.vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl)
              (PseudoDoubleCategoryStruct.vcomp (τ.appLoose n) (σ.appLoose n) rfl rfl))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [PseudoDoubleCategory.interchange]

@[simp]
theorem vcomp_toPrelaxTightTrans (τ : OplaxTightTrans F G) (σ : OplaxTightTrans G H) :
    (τ.vcomp σ).toPrelaxTightTrans = τ.toPrelaxTightTrans.vcomp σ.toPrelaxTightTrans := (rfl)

end

end OplaxTightTrans

namespace OplaxDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- The category of oplax double functors `D ⥤ E` and oplax tight transformations. -/
instance instCategory :
    Category.{max u₁ v₂ w₁ x₂} (OplaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E) where
  Hom F G := OplaxTightTrans F G
  id F := OplaxTightTrans.id F
  comp τ σ := OplaxTightTrans.vcomp τ σ
  id_comp {X Y} τ := OplaxTightTrans.ext_toPrelax
    (Category.id_comp (X := X.toPrelaxDoubleFunctor) (Y := Y.toPrelaxDoubleFunctor)
      τ.toPrelaxTightTrans)
  comp_id {X Y} τ := OplaxTightTrans.ext_toPrelax
    (Category.comp_id (X := X.toPrelaxDoubleFunctor) (Y := Y.toPrelaxDoubleFunctor)
      τ.toPrelaxTightTrans)
  assoc τ σ ρ := OplaxTightTrans.ext_toPrelax
    (PrelaxTightTrans.vcomp_assoc τ.toPrelaxTightTrans σ.toPrelaxTightTrans ρ.toPrelaxTightTrans)

/-- Two morphisms of oplax double functors are equal when their tight components agree and their
loose component cells agree after frame transport. -/
@[ext (iff := false)]
theorem hom_ext {F G : OplaxDoubleFunctor D E} {τ σ : F ⟶ G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b),
      (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  OplaxTightTrans.ext happ hloose

@[simp]
theorem id_toPrelaxTightTrans (F : OplaxDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toPrelaxTightTrans = 𝟙 F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem comp_toPrelaxTightTrans {F G H : OplaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toPrelaxTightTrans = τ.toPrelaxTightTrans.vcomp σ.toPrelaxTightTrans := (rfl)

theorem id_app (F : OplaxDoubleFunctor D E) (a : D) :
    (𝟙 F : F ⟶ F).app a = 𝟙 (F.obj a) := (rfl)

@[simp]
theorem id_appLoose (F : OplaxDoubleFunctor D E) {a b : D} (m : Loose a b) :
    (𝟙 F : F ⟶ F).appLoose m = cellId (F.mapLoose m) := (rfl)

theorem comp_app {F G H : OplaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) (a : D) :
    (τ ≫ σ).app a = τ.app a ≫ σ.app a := (rfl)

@[simp]
theorem comp_appLoose {F G H : OplaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H)
    {a b : D} (m : Loose a b) :
    (τ ≫ σ).appLoose m =
      PseudoDoubleCategoryStruct.vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl := (rfl)

variable (D E)

/-- The forgetful functor from oplax double functors to prelax double functors. -/
-- Exposed so `obj` and `map` reduce in dependent types of `forgetToPrelax_map`.
@[expose] def forgetToPrelax :
    OplaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E where
  obj F := F.toPrelaxDoubleFunctor
  map τ := τ.toPrelaxTightTrans

@[simp]
theorem forgetToPrelax_obj (F : OplaxDoubleFunctor D E) :
    (forgetToPrelax D E).obj F = F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem forgetToPrelax_map {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G) :
    (forgetToPrelax D E).map τ = τ.toPrelaxTightTrans := (rfl)

instance : (forgetToPrelax D E).Faithful where
  map_injective h := OplaxTightTrans.ext_toPrelax h

end

end OplaxDoubleFunctor

namespace OplaxTightTrans

section Whisker

variable {C : Type u₀} [Category.{v₀} C] [PseudoDoubleCategory.{u₀, v₀, w₀, x₀} C]
  {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-- Left whiskering of an oplax tight transformation by an oplax double functor. -/
-- Exposed so `whiskerLeft_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def whiskerLeft (H : OplaxDoubleFunctor C D) {F G : OplaxDoubleFunctor D E}
    (τ : OplaxTightTrans F G) : OplaxTightTrans (H.comp F) (H.comp G) where
  toPrelaxTightTrans := PrelaxTightTrans.whiskerLeft H.toPrelaxDoubleFunctor τ.toPrelaxTightTrans
  vcomp_mapUnit c := by
    calc PseudoDoubleCategoryStruct.vcomp (τ.appLoose (H.mapLoose (looseId c)))
          (Globular.comp (G.mapGlobular (H.mapUnit c)) (G.mapUnit (H.obj c)))
          (Category.comp_id _) (Category.comp_id _)
        = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (H.mapLoose (looseId c)))
              (G.mapGlobular (H.mapUnit c)) (Category.comp_id _) (Category.comp_id _))
            (G.mapUnit (H.obj c)) (Category.comp_id _) (Category.comp_id _) :=
          Globular.vcomp_comp _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (F.mapGlobular (H.mapUnit c))
              (τ.appLoose (looseId (H.obj c))) (Category.id_comp _) (Category.id_comp _))
            (G.mapUnit (H.obj c)) (Category.comp_id _) (Category.comp_id _) := by
          rw [← τ.toPrelaxTightTrans.naturality_globular (H.mapUnit c)]
      _ = PseudoDoubleCategoryStruct.vcomp (F.mapGlobular (H.mapUnit c))
            (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (looseId (H.obj c)))
              (G.mapUnit (H.obj c)) (Category.comp_id _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _) :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (F.mapGlobular (H.mapUnit c))
            (PseudoDoubleCategoryStruct.vcomp (F.mapUnit (H.obj c)) (unitCell (τ.app (H.obj c)))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [τ.vcomp_mapUnit (H.obj c)]
      _ = PseudoDoubleCategoryStruct.vcomp
            (Globular.comp (F.mapGlobular (H.mapUnit c)) (F.mapUnit (H.obj c)))
            (unitCell (τ.app (H.obj c))) (Category.id_comp _) (Category.id_comp _) := by
          rw [← Globular.comp_vcomp]
  vcomp_mapComp {a b c} m n := by
    calc PseudoDoubleCategoryStruct.vcomp (τ.appLoose (H.mapLoose (m ⊙ n)))
          (Globular.comp (G.mapGlobular (H.mapComp m n))
            (G.mapComp (H.mapLoose m) (H.mapLoose n)))
          (Category.comp_id _) (Category.comp_id _)
        = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (H.mapLoose (m ⊙ n)))
              (G.mapGlobular (H.mapComp m n)) (Category.comp_id _) (Category.comp_id _))
            (G.mapComp (H.mapLoose m) (H.mapLoose n))
            (Category.comp_id _) (Category.comp_id _) :=
          Globular.vcomp_comp _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (F.mapGlobular (H.mapComp m n))
              (τ.appLoose (H.mapLoose m ⊙ H.mapLoose n))
              (Category.id_comp _) (Category.id_comp _))
            (G.mapComp (H.mapLoose m) (H.mapLoose n))
            (Category.comp_id _) (Category.comp_id _) := by
          rw [← τ.toPrelaxTightTrans.naturality_globular (H.mapComp m n)]
      _ = PseudoDoubleCategoryStruct.vcomp (F.mapGlobular (H.mapComp m n))
            (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (H.mapLoose m ⊙ H.mapLoose n))
              (G.mapComp (H.mapLoose m) (H.mapLoose n))
              (Category.comp_id _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _) :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (F.mapGlobular (H.mapComp m n))
            (PseudoDoubleCategoryStruct.vcomp (F.mapComp (H.mapLoose m) (H.mapLoose n))
              (PseudoDoubleCategoryStruct.hcomp
                (τ.appLoose (H.mapLoose m)) (τ.appLoose (H.mapLoose n)))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [τ.vcomp_mapComp (H.mapLoose m) (H.mapLoose n)]
      _ = PseudoDoubleCategoryStruct.vcomp
            (Globular.comp (F.mapGlobular (H.mapComp m n))
              (F.mapComp (H.mapLoose m) (H.mapLoose n)))
            (PseudoDoubleCategoryStruct.hcomp
              (τ.appLoose (H.mapLoose m)) (τ.appLoose (H.mapLoose n)))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [← Globular.comp_vcomp]

@[simp]
theorem whiskerLeft_toPrelaxTightTrans (H : OplaxDoubleFunctor C D) {F G : OplaxDoubleFunctor D E}
    (τ : OplaxTightTrans F G) :
    (whiskerLeft H τ).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerLeft H.toPrelaxDoubleFunctor τ.toPrelaxTightTrans := (rfl)

@[simp]
theorem whiskerLeft_id (H : OplaxDoubleFunctor C D) (F : OplaxDoubleFunctor D E) :
    whiskerLeft H (id F) = id (H.comp F) :=
  ext_toPrelax (PrelaxTightTrans.whiskerLeft_id _ _)

@[simp]
theorem whiskerLeft_vcomp (H : OplaxDoubleFunctor C D) {F₁ F₂ F₃ : OplaxDoubleFunctor D E}
    (τ : OplaxTightTrans F₁ F₂) (σ : OplaxTightTrans F₂ F₃) :
    whiskerLeft H (τ.vcomp σ) = (whiskerLeft H τ).vcomp (whiskerLeft H σ) :=
  ext_toPrelax (PrelaxTightTrans.whiskerLeft_vcomp _ _ _)

/-- Right whiskering of an oplax tight transformation by an oplax double functor. -/
-- Exposed so `whiskerRight_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def whiskerRight {F G : OplaxDoubleFunctor D E} (τ : OplaxTightTrans F G)
    (H : OplaxDoubleFunctor E K) : OplaxTightTrans (F.comp H) (G.comp H) where
  toPrelaxTightTrans := PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor
  vcomp_mapUnit a := by
    calc PseudoDoubleCategoryStruct.vcomp (H.mapCell (τ.appLoose (looseId a)))
          (Globular.comp (H.mapGlobular (G.mapUnit a)) (H.mapUnit (G.obj a)))
          (Category.comp_id _) (Category.comp_id _)
        = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (H.mapCell (τ.appLoose (looseId a)))
              (H.mapGlobular (G.mapUnit a)) (Category.comp_id _) (Category.comp_id _))
            (H.mapUnit (G.obj a)) (Category.comp_id _) (Category.comp_id _) :=
          Globular.vcomp_comp _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp
            (H.mapCell (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (looseId a)) (G.mapUnit a)
              (Category.comp_id _) (Category.comp_id _)))
            (H.mapUnit (G.obj a)) (Category.comp_id _) (Category.comp_id _) := by
          rw [H.vcomp_mapGlobular]
      _ = PseudoDoubleCategoryStruct.vcomp
            (H.mapCell (PseudoDoubleCategoryStruct.vcomp (F.mapUnit a) (unitCell (τ.app a))
              (Category.id_comp _) (Category.id_comp _)))
            (H.mapUnit (G.obj a)) (Category.comp_id _) (Category.comp_id _) := by
          rw [τ.vcomp_mapUnit a]
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (H.mapGlobular (F.mapUnit a))
              (H.mapCell (unitCell (τ.app a))) (Category.id_comp _) (Category.id_comp _))
            (H.mapUnit (G.obj a)) (Category.comp_id _) (Category.comp_id _) := by
          rw [← H.mapGlobular_vcomp]
      _ = PseudoDoubleCategoryStruct.vcomp (H.mapGlobular (F.mapUnit a))
            (PseudoDoubleCategoryStruct.vcomp (H.mapCell (unitCell (τ.app a)))
              (H.mapUnit (G.obj a)) (Category.comp_id _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _) :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp (H.mapGlobular (F.mapUnit a))
            (PseudoDoubleCategoryStruct.vcomp (H.mapUnit (F.obj a)) (unitCell (H.map (τ.app a)))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [H.mapUnit_naturality (τ.app a)]
      _ = PseudoDoubleCategoryStruct.vcomp
            (Globular.comp (H.mapGlobular (F.mapUnit a)) (H.mapUnit (F.obj a)))
            (unitCell (H.map (τ.app a))) (Category.id_comp _) (Category.id_comp _) := by
          rw [← Globular.comp_vcomp]
  vcomp_mapComp {a b c} m n := by
    calc PseudoDoubleCategoryStruct.vcomp (H.mapCell (τ.appLoose (m ⊙ n)))
          (Globular.comp (H.mapGlobular (G.mapComp m n))
            (H.mapComp (G.mapLoose m) (G.mapLoose n)))
          (Category.comp_id _) (Category.comp_id _)
        = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (H.mapCell (τ.appLoose (m ⊙ n)))
              (H.mapGlobular (G.mapComp m n)) (Category.comp_id _) (Category.comp_id _))
            (H.mapComp (G.mapLoose m) (G.mapLoose n))
            (Category.comp_id _) (Category.comp_id _) :=
          Globular.vcomp_comp _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (H.mapGlobular (F.mapComp m n))
              (H.mapCell (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n)))
              (Category.id_comp _) (Category.id_comp _))
            (H.mapComp (G.mapLoose m) (G.mapLoose n))
            (Category.comp_id _) (Category.comp_id _) := by
          rw [H.vcomp_mapGlobular, τ.vcomp_mapComp m n, ← H.mapGlobular_vcomp]
      _ = PseudoDoubleCategoryStruct.vcomp (H.mapGlobular (F.mapComp m n))
            (PseudoDoubleCategoryStruct.vcomp
              (H.mapCell (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n)))
              (H.mapComp (G.mapLoose m) (G.mapLoose n))
              (Category.comp_id _) (Category.comp_id _))
            (Category.id_comp _) (Category.id_comp _) :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = PseudoDoubleCategoryStruct.vcomp
            (Globular.comp (H.mapGlobular (F.mapComp m n))
              (H.mapComp (F.mapLoose m) (F.mapLoose n)))
            (PseudoDoubleCategoryStruct.hcomp
              (H.mapCell (τ.appLoose m)) (H.mapCell (τ.appLoose n)))
            (Category.id_comp _) (Category.id_comp _) := by
          rw [H.mapComp_naturality (τ.appLoose m) (τ.appLoose n), ← Globular.comp_vcomp]

@[simp]
theorem whiskerRight_toPrelaxTightTrans {F G : OplaxDoubleFunctor D E} (τ : OplaxTightTrans F G)
    (H : OplaxDoubleFunctor E K) :
    (whiskerRight τ H).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem whiskerRight_id (F : OplaxDoubleFunctor D E) (H : OplaxDoubleFunctor E K) :
    whiskerRight (id F) H = id (F.comp H) :=
  ext_toPrelax (PrelaxTightTrans.whiskerRight_id _ _)

@[simp]
theorem whiskerRight_vcomp {F₁ F₂ F₃ : OplaxDoubleFunctor D E}
    (τ : OplaxTightTrans F₁ F₂) (σ : OplaxTightTrans F₂ F₃) (H : OplaxDoubleFunctor E K) :
    whiskerRight (τ.vcomp σ) H = (whiskerRight τ H).vcomp (whiskerRight σ H) :=
  ext_toPrelax (PrelaxTightTrans.whiskerRight_vcomp _ _ _)

/-- Whiskering exchange law for oplax tight transformations. -/
theorem whisker_exchange {F₁ G₁ : OplaxDoubleFunctor D E} {F₂ G₂ : OplaxDoubleFunctor E K}
    (τ : OplaxTightTrans F₁ G₁) (σ : OplaxTightTrans F₂ G₂) :
    (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ) =
      (whiskerLeft F₁ σ).vcomp (whiskerRight τ G₂) :=
  ext_toPrelax (PrelaxTightTrans.whisker_exchange _ _)

/-- Horizontal composition of oplax tight transformations. -/
-- Exposed so `hcomp_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def hcomp {F₁ G₁ : OplaxDoubleFunctor D E} {F₂ G₂ : OplaxDoubleFunctor E K}
    (τ : OplaxTightTrans F₁ G₁) (σ : OplaxTightTrans F₂ G₂) :
    OplaxTightTrans (F₁.comp F₂) (G₁.comp G₂) :=
  (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ)

theorem hcomp_def {F₁ G₁ : OplaxDoubleFunctor D E} {F₂ G₂ : OplaxDoubleFunctor E K}
    (τ : OplaxTightTrans F₁ G₁) (σ : OplaxTightTrans F₂ G₂) :
    hcomp τ σ = (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ) := (rfl)

@[simp]
theorem hcomp_toPrelaxTightTrans {F₁ G₁ : OplaxDoubleFunctor D E} {F₂ G₂ : OplaxDoubleFunctor E K}
    (τ : OplaxTightTrans F₁ G₁) (σ : OplaxTightTrans F₂ G₂) :
    (hcomp τ σ).toPrelaxTightTrans =
      PrelaxTightTrans.hcomp τ.toPrelaxTightTrans σ.toPrelaxTightTrans := (rfl)

@[simp]
theorem hcomp_id (F₁ : OplaxDoubleFunctor D E) (F₂ : OplaxDoubleFunctor E K) :
    hcomp (id F₁) (id F₂) = id (F₁.comp F₂) :=
  ext_toPrelax (PrelaxTightTrans.hcomp_id _ _)

/-- The interchange law between horizontal and vertical composition of oplax tight
transformations. -/
theorem hcomp_vcomp {F₁ G₁ H₁ : OplaxDoubleFunctor D E} {F₂ G₂ H₂ : OplaxDoubleFunctor E K}
    (τ₁ : OplaxTightTrans F₁ G₁) (τ₂ : OplaxTightTrans G₁ H₁)
    (σ₁ : OplaxTightTrans F₂ G₂) (σ₂ : OplaxTightTrans G₂ H₂) :
    hcomp (τ₁.vcomp τ₂) (σ₁.vcomp σ₂) = (hcomp τ₁ σ₁).vcomp (hcomp τ₂ σ₂) :=
  ext_toPrelax (PrelaxTightTrans.hcomp_vcomp _ _ _ _)

end Whisker

/-! ### Characterization of isomorphisms -/

section Iso

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {F G : OplaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E}

instance isIso_app (τ : F ⟶ G) [IsIso τ] (a : D) : IsIso (τ.app a) :=
  inferInstanceAs (IsIso (((OplaxDoubleFunctor.forgetToPrelax D E).map τ).app a))

instance isIsoCell_appLoose (τ : F ⟶ G) [IsIso τ] {a b : D} (m : Loose a b) :
    IsIsoCell (τ.appLoose m) :=
  inferInstanceAs (IsIsoCell (((OplaxDoubleFunctor.forgetToPrelax D E).map τ).appLoose m))

/-- Construct the inverse oplax tight transformation from pointwise invertible tight and loose
components. -/
-- Exposed so `invOfComponents_toPrelaxTightTrans` computes in dependent cell types.
@[expose] noncomputable def invOfComponents (τ : OplaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    OplaxTightTrans G F where
  toPrelaxTightTrans := τ.toPrelaxTightTrans.invOfComponents
  vcomp_mapUnit a := by
    simp only [PrelaxTightTrans.invOfComponents_appLoose]
    rw [← IsIsoCell.toCellIso_inv (τ.appLoose (looseId a))]
    refine ((IsIsoCell.toCellIso (τ.appLoose (looseId a))).inv_vcomp_eq_iff _ _
      (hf := by simp) (hg := by simp)
      (hf' := Category.comp_id _) (hg' := Category.comp_id _)).mpr ?_
    simp only [IsIsoCell.toCellIso_hom]
    rw [eq_comm]
    calc PseudoDoubleCategoryStruct.vcomp (τ.appLoose (looseId a))
          (PseudoDoubleCategoryStruct.vcomp (G.mapUnit a) (unitCell (inv (τ.app a)))
            (Category.id_comp _) (Category.id_comp _))
          (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)
        = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (looseId a)) (G.mapUnit a)
              (Category.comp_id _) (Category.comp_id _))
            (unitCell (inv (τ.app a))) (IsIso.hom_inv_id _) (IsIso.hom_inv_id _) :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (F.mapUnit a) (unitCell (τ.app a))
              (Category.id_comp _) (Category.id_comp _))
            (unitCell (inv (τ.app a))) (IsIso.hom_inv_id _) (IsIso.hom_inv_id _) := by
          rw [τ.vcomp_mapUnit a]
      _ = PseudoDoubleCategoryStruct.vcomp (F.mapUnit a)
            (PseudoDoubleCategoryStruct.vcomp (unitCell (τ.app a)) (unitCell (inv (τ.app a)))
              (IsIso.hom_inv_id _) (IsIso.hom_inv_id _))
            (Category.comp_id _) (Category.comp_id _) :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = F.mapUnit a := by
          rw [PseudoDoubleCategory.unitCell_comp (τ.app a) (inv (τ.app a)) (IsIso.hom_inv_id _),
            PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id]
  vcomp_mapComp {a b c} m n := by
    simp only [PrelaxTightTrans.invOfComponents_appLoose]
    rw [← IsIsoCell.toCellIso_inv (τ.appLoose (m ⊙ n))]
    refine ((IsIsoCell.toCellIso (τ.appLoose (m ⊙ n))).inv_vcomp_eq_iff _ _
      (hf := by simp) (hg := by simp)
      (hf' := Category.comp_id _) (hg' := Category.comp_id _)).mpr ?_
    simp only [IsIsoCell.toCellIso_hom]
    rw [eq_comm]
    calc PseudoDoubleCategoryStruct.vcomp (τ.appLoose (m ⊙ n))
          (PseudoDoubleCategoryStruct.vcomp (G.mapComp m n)
            (PseudoDoubleCategoryStruct.hcomp
              (invCell (τ.appLoose m)) (invCell (τ.appLoose n)))
            (Category.id_comp _) (Category.id_comp _))
          (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)
        = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (τ.appLoose (m ⊙ n)) (G.mapComp m n)
              (Category.comp_id _) (Category.comp_id _))
            (PseudoDoubleCategoryStruct.hcomp
              (invCell (τ.appLoose m)) (invCell (τ.appLoose n)))
            (IsIso.hom_inv_id _) (IsIso.hom_inv_id _) :=
          (PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _).symm
      _ = PseudoDoubleCategoryStruct.vcomp
            (PseudoDoubleCategoryStruct.vcomp (F.mapComp m n)
              (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
              (Category.id_comp _) (Category.id_comp _))
            (PseudoDoubleCategoryStruct.hcomp
              (invCell (τ.appLoose m)) (invCell (τ.appLoose n)))
            (IsIso.hom_inv_id _) (IsIso.hom_inv_id _) := by
          rw [τ.vcomp_mapComp m n]
      _ = PseudoDoubleCategoryStruct.vcomp (F.mapComp m n)
            (PseudoDoubleCategoryStruct.vcomp
              (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
              (PseudoDoubleCategoryStruct.hcomp
                (invCell (τ.appLoose m)) (invCell (τ.appLoose n)))
              (IsIso.hom_inv_id _) (IsIso.hom_inv_id _))
            (Category.comp_id _) (Category.comp_id _) :=
          PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _
      _ = F.mapComp m n := by
          rw [← PseudoDoubleCategory.interchange _ _ _ _
            (IsIso.hom_inv_id (τ.app a)) (IsIso.hom_inv_id (τ.app b))
            (IsIso.hom_inv_id (τ.app c)),
            vcomp_invCell (τ.appLoose m), vcomp_invCell (τ.appLoose n),
            PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.vcomp_id]

@[simp]
theorem invOfComponents_toPrelaxTightTrans (τ : OplaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    τ.invOfComponents.toPrelaxTightTrans = τ.toPrelaxTightTrans.invOfComponents := (rfl)

@[simp]
theorem vcomp_invOfComponents (τ : OplaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    τ.vcomp τ.invOfComponents = id F :=
  ext_toPrelax (PrelaxTightTrans.vcomp_invOfComponents τ.toPrelaxTightTrans)

@[simp]
theorem invOfComponents_vcomp (τ : OplaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    τ.invOfComponents.vcomp τ = id G :=
  ext_toPrelax (PrelaxTightTrans.invOfComponents_vcomp τ.toPrelaxTightTrans)

/-- An oplax tight transformation is an isomorphism if all its tight components are isomorphisms
and all its loose component cells are invertible. -/
theorem isIso_of_components (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    IsIso τ :=
  ⟨⟨τ.invOfComponents, vcomp_invOfComponents τ, invOfComponents_vcomp τ⟩⟩

/-- An oplax tight transformation is an isomorphism iff its image under the forgetful functor to
prelax double functors is an isomorphism. -/
theorem isIso_iff_isIso_forgetToPrelax (τ : F ⟶ G) :
    IsIso τ ↔ IsIso ((OplaxDoubleFunctor.forgetToPrelax D E).map τ) := by
  refine ⟨fun _ => (OplaxDoubleFunctor.forgetToPrelax D E).map_isIso τ, fun _ => ?_⟩
  have _ : ∀ a : D, IsIso (τ.app a) := fun a =>
    PrelaxTightTrans.isIso_app ((OplaxDoubleFunctor.forgetToPrelax D E).map τ) a
  have _ : ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m) := fun {a b} m =>
    PrelaxTightTrans.isIsoCell_appLoose ((OplaxDoubleFunctor.forgetToPrelax D E).map τ) m
  exact isIso_of_components τ

/-- An oplax tight transformation is an isomorphism iff all its tight components are isomorphisms
and all its loose component cells are invertible. -/
theorem isIso_iff (τ : F ⟶ G) :
    IsIso τ ↔
      (∀ a : D, IsIso (τ.app a)) ∧
      ∀ {a b : D} (m : Loose a b) [IsIso (τ.app a)] [IsIso (τ.app b)], IsIsoCell (τ.appLoose m) :=
  (isIso_iff_isIso_forgetToPrelax τ).trans
    (PrelaxTightTrans.isIso_iff ((OplaxDoubleFunctor.forgetToPrelax D E).map τ))

/-- An oplax tight transformation is an isomorphism iff its induced natural transformation on
categories of loose arrows is a natural isomorphism. -/
theorem isIso_iff_isIso_toLooseArrowNatTrans (τ : F ⟶ G) :
    IsIso τ ↔ IsIso τ.toLooseArrowNatTrans :=
  (isIso_iff_isIso_forgetToPrelax τ).trans
    (PrelaxTightTrans.isIso_iff_isIso_toLooseArrowNatTrans
      ((OplaxDoubleFunctor.forgetToPrelax D E).map τ))

@[simp]
theorem inv_app (τ : F ⟶ G) [IsIso τ] (a : D) :
    (inv τ).app a = inv (τ.app a) := by
  have h := PrelaxTightTrans.inv_app ((OplaxDoubleFunctor.forgetToPrelax D E).map τ) a
  rw [← (OplaxDoubleFunctor.forgetToPrelax D E).map_inv τ] at h
  exact h

@[simp]
theorem inv_appLoose_cast (τ : F ⟶ G) [IsIso τ] {a b : D} (m : Loose a b) :
    ((inv τ).appLoose m).cast (inv_app τ a) (inv_app τ b) = invCell (τ.appLoose m) := by
  have hinv : inv ((OplaxDoubleFunctor.forgetToPrelax D E).map τ) =
      (OplaxDoubleFunctor.forgetToPrelax D E).map (inv τ) :=
    ((OplaxDoubleFunctor.forgetToPrelax D E).map_inv τ).symm
  have hcongr : ∀ φ : (OplaxDoubleFunctor.forgetToPrelax D E).obj G ⟶
      (OplaxDoubleFunctor.forgetToPrelax D E).obj F,
      φ = (OplaxDoubleFunctor.forgetToPrelax D E).map (inv τ) →
        HEq ((inv τ).appLoose m) (φ.appLoose m) := by
    rintro φ rfl
    rfl
  exact eq_of_heq <| (Cell.cast_heq _ _ _).trans <|
    (hcongr _ hinv).trans <|
    (Cell.cast_heq _ (PrelaxTightTrans.inv_app _ a) (PrelaxTightTrans.inv_app _ b)).symm.trans <|
    heq_of_eq (PrelaxTightTrans.inv_appLoose_cast
      ((OplaxDoubleFunctor.forgetToPrelax D E).map τ) m)

end Iso

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

instance : (OplaxDoubleFunctor.forgetToPrelax D E).ReflectsIsomorphisms where
  reflects τ _ := (isIso_iff_isIso_forgetToPrelax τ).mpr inferInstance

end

end OplaxTightTrans

end TauCeti
