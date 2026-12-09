/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prelax
public import Mathlib.CategoryTheory.Whiskering

/-!
# Prelax tight transformations

A prelax tight transformation `τ : PrelaxTightTrans F G` between prelax double functors
`F G : PrelaxDoubleFunctor D E` consists of a natural transformation
`toNatTrans : F.toFunctor ⟶ G.toFunctor` on the underlying tight functors together with, for every
loose arrow `m : Loose a b`, a cell
`appLoose m : Cell (F.mapLoose m) (G.mapLoose m) (app a) (app b)` that is natural with respect
to all cells of `D`.

## Main declarations

* `TauCeti.PrelaxTightTrans`: prelax tight transformations, extensionality (`ext`, `ext'`),
  identity (`id`), vertical composition (`vcomp`), and the `Category` instance on
  `PrelaxDoubleFunctor D E`.
* `TauCeti.PrelaxTightTrans.whiskerLeft`, `TauCeti.PrelaxTightTrans.whiskerRight`,
  `TauCeti.PrelaxTightTrans.hcomp`, and `TauCeti.PrelaxTightTrans.hcomp_vcomp`: whiskering,
  horizontal composition, and the interchange law.
* `TauCeti.PrelaxTightTrans.toLooseArrowNatTrans`, `TauCeti.PrelaxDoubleFunctor.forgetToTight`, and
  `TauCeti.PrelaxDoubleFunctor.toLooseArrowFunctor`: the induced natural transformation between the
  functors on categories of loose arrows and the corresponding functors from
  `PrelaxDoubleFunctor D E`.
* `TauCeti.PrelaxTightTrans.isIso_iff` and
  `TauCeti.PrelaxTightTrans.isIso_iff_isIso_toLooseArrowNatTrans`: a tight transformation is an
  isomorphism iff every tight component `τ.app a` is an isomorphism and every loose component
  `τ.appLoose m` is an invertible cell, equivalently iff `τ.toLooseArrowNatTrans` is a natural
  isomorphism.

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

/-! ### Prelax tight transformations -/

/-- A prelax tight transformation between prelax double functors `F G : PrelaxDoubleFunctor D E`:
a natural transformation on the underlying tight functors equipped with natural cell components
`appLoose m : Cell (F.mapLoose m) (G.mapLoose m) (app a) (app b)` for every loose arrow
`m : Loose a b`. -/
structure PrelaxTightTrans
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F G : PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E)
    extends NatTrans F.toFunctor G.toFunctor where
  /-- Component cell on a loose arrow. -/
  appLoose : ∀ {a b : D} (m : Loose a b), Cell (F.mapLoose m) (G.mapLoose m) (app a) (app b)
  /-- Naturality against arbitrary cells of `D`. -/
  naturality_cell : ∀ {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g),
    vcomp (F.mapCell α) (appLoose n) (naturality f) (naturality g) =
      vcomp (appLoose m) (G.mapCell α) rfl rfl

namespace PrelaxTightTrans

attribute [simp] naturality_cell

section

variable {C : Type u₀} [Category.{v₀} C] [PseudoDoubleCategory.{u₀, v₀, w₀, x₀} C]
  {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-- Two prelax tight transformations are equal when their tight components are equal and their
loose component cells are heterogeneously equal. -/
theorem ext' {F G : PrelaxDoubleFunctor D E} {τ σ : PrelaxTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b), HEq (τ.appLoose m) (σ.appLoose m)) :
    τ = σ := by
  cases τ with | mk τ₀ τloose _ =>
  cases σ with | mk σ₀ σloose _ =>
  have h0 : τ₀ = σ₀ := NatTrans.ext (funext happ)
  subst h0
  have hl : @τloose = @σloose := by
    funext a b m
    exact eq_of_heq (hloose m)
  subst hl
  rfl

/-- Two prelax tight transformations are equal when their tight components agree and their loose
component cells agree after frame transport. -/
@[ext (iff := false)]
theorem ext {F G : PrelaxDoubleFunctor D E} {τ σ : PrelaxTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b),
      (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  ext' happ (fun m => (Cell.cast_eq_iff_heq (τ.appLoose m) (σ.appLoose m)
    (happ _) (happ _)).mp (hloose m))

theorem congr_appLoose {F G : PrelaxDoubleFunctor D E} {τ σ : PrelaxTightTrans F G}
    (h : τ = σ) {a b : D} (m : Loose a b) :
    (τ.appLoose m).cast (NatTrans.congr_app (congrArg PrelaxTightTrans.toNatTrans h) a)
      (NatTrans.congr_app (congrArg PrelaxTightTrans.toNatTrans h) b) = σ.appLoose m := by
  subst h
  exact Cell.cast_rfl _

/-- Naturality of a prelax tight transformation against globular cells. -/
theorem naturality_globular {F G : PrelaxDoubleFunctor D E} (τ : PrelaxTightTrans F G)
    {a b : D} {m n : Loose a b} (α : Globular m n) :
    PseudoDoubleCategoryStruct.vcomp (F.mapGlobular α) (τ.appLoose n)
        (Category.id_comp _) (Category.id_comp _) =
      PseudoDoubleCategoryStruct.vcomp (τ.appLoose m) (G.mapGlobular α)
        (Category.comp_id _) (Category.comp_id _) := by
  have h := congrArg (Cell.cast (f' := τ.app a) (g' := τ.app b) · (by simp) (by simp))
    (τ.naturality_cell α)
  simpa only [PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_left,
    PseudoDoubleCategory.vcomp_cast_right, PseudoDoubleCategory.cast_vcomp] using h

variable (F : PrelaxDoubleFunctor D E)

/-- The identity prelax tight transformation on a prelax double functor. -/
-- Exposed so `id_app` and `id_appLoose` compute in dependent cell types.
@[expose] def id : PrelaxTightTrans F F where
  toNatTrans := NatTrans.id F.toFunctor
  appLoose m := cellId (F.mapLoose m)
  naturality_cell α := by
    apply (Cell.cast_inj (Category.id_comp _) (Category.id_comp _)).mp
    simp only [PseudoDoubleCategory.cast_vcomp]
    exact (PseudoDoubleCategory.vcomp_id (F.mapCell α)).trans
      (PseudoDoubleCategory.id_vcomp (F.mapCell α)).symm

@[simp]
theorem id_toNatTrans :
    ((id F).toNatTrans : F.toFunctor ⟶ F.toFunctor) = 𝟙 F.toFunctor := (rfl)

theorem id_app (a : D) : (id F).app a = 𝟙 (F.obj a) := (rfl)

@[simp]
theorem id_appLoose {a b : D} (m : Loose a b) : (id F).appLoose m = cellId (F.mapLoose m) := (rfl)

variable {F} {G H : PrelaxDoubleFunctor D E}

/-- Vertical composition of prelax tight transformations. -/
-- Exposed so `vcomp_app` and `vcomp_appLoose` compute in dependent cell types.
@[expose] def vcomp (τ : PrelaxTightTrans F G) (σ : PrelaxTightTrans G H) :
    PrelaxTightTrans F H where
  toNatTrans := NatTrans.vcomp τ.toNatTrans σ.toNatTrans
  appLoose m := PseudoDoubleCategoryStruct.vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl
  naturality_cell α :=
    PseudoDoubleCategory.vcomp_vcomp_eq_vcomp_vcomp (τ.naturality_cell α) (σ.naturality_cell α)

@[simp]
theorem vcomp_toNatTrans (τ : PrelaxTightTrans F G) (σ : PrelaxTightTrans G H) :
    (τ.vcomp σ).toNatTrans = NatTrans.vcomp τ.toNatTrans σ.toNatTrans := (rfl)

theorem vcomp_app (τ : PrelaxTightTrans F G) (σ : PrelaxTightTrans G H) (a : D) :
    (τ.vcomp σ).app a = τ.app a ≫ σ.app a := (rfl)

@[simp]
theorem vcomp_appLoose (τ : PrelaxTightTrans F G) (σ : PrelaxTightTrans G H)
    {a b : D} (m : Loose a b) :
    (τ.vcomp σ).appLoose m =
      PseudoDoubleCategoryStruct.vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl := (rfl)

theorem vcomp_assoc {I : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F G) (σ : PrelaxTightTrans G H) (ρ : PrelaxTightTrans H I) :
    (τ.vcomp σ).vcomp ρ = τ.vcomp (σ.vcomp ρ) :=
  ext' (fun a => Category.assoc (τ.app a) (σ.app a) (ρ.app a)) fun m =>
    (PseudoDoubleCategory.vcomp_heq_vcomp
      (PseudoDoubleCategoryStruct.vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl) (ρ.appLoose m)
      rfl rfl (Category.assoc _ _ _) (Category.assoc _ _ _)).trans <|
      heq_of_eq <| PseudoDoubleCategory.vcomp_assoc (τ.appLoose m) (σ.appLoose m) (ρ.appLoose m)
        (hf₁₂ := rfl) (hg₁₂ := rfl) (hf₂₃ := rfl) (hg₂₃ := rfl)
        (hf := Category.assoc _ _ _) (hg := Category.assoc _ _ _) (hf' := rfl) (hg' := rfl)

end

end PrelaxTightTrans

namespace PrelaxDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- The category of prelax double functors `D ⥤ E` and prelax tight transformations. -/
instance instCategory :
    Category.{max u₁ v₂ w₁ x₂} (PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E) where
  Hom F G := PrelaxTightTrans F G
  id F := PrelaxTightTrans.id F
  comp τ σ := PrelaxTightTrans.vcomp τ σ
  id_comp τ := PrelaxTightTrans.ext' (fun a => Category.id_comp (τ.app a)) fun m =>
    (PseudoDoubleCategory.vcomp_heq_vcomp (cellId _) (τ.appLoose m)
      rfl rfl (Category.id_comp _) (Category.id_comp _)).trans
      (heq_of_eq (PseudoDoubleCategory.id_vcomp (τ.appLoose m)))
  comp_id τ := PrelaxTightTrans.ext' (fun a => Category.comp_id (τ.app a)) fun m =>
    (PseudoDoubleCategory.vcomp_heq_vcomp (τ.appLoose m) (cellId _)
      rfl rfl (Category.comp_id _) (Category.comp_id _)).trans
      (heq_of_eq (PseudoDoubleCategory.vcomp_id (τ.appLoose m)))
  assoc τ σ ρ := PrelaxTightTrans.vcomp_assoc τ σ ρ

/-- Two morphisms of prelax double functors are equal when their tight components agree and their
loose component cells agree after frame transport. -/
@[ext (iff := false)]
theorem hom_ext {F G : PrelaxDoubleFunctor D E} {τ σ : F ⟶ G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b),
      (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  PrelaxTightTrans.ext happ hloose

@[simp]
theorem id_toNatTrans (F : PrelaxDoubleFunctor D E) :
    ((𝟙 F : F ⟶ F).toNatTrans : F.toFunctor ⟶ F.toFunctor) = 𝟙 F.toFunctor := (rfl)

theorem id_app (F : PrelaxDoubleFunctor D E) (a : D) :
    (𝟙 F : F ⟶ F).app a = 𝟙 (F.obj a) := (rfl)

@[simp]
theorem id_appLoose (F : PrelaxDoubleFunctor D E) {a b : D} (m : Loose a b) :
    (𝟙 F : F ⟶ F).appLoose m = cellId (F.mapLoose m) := (rfl)

@[simp]
theorem comp_toNatTrans {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toNatTrans = NatTrans.vcomp τ.toNatTrans σ.toNatTrans := (rfl)

theorem comp_app {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) (a : D) :
    (τ ≫ σ).app a = τ.app a ≫ σ.app a := (rfl)

@[simp]
theorem comp_appLoose {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H)
    {a b : D} (m : Loose a b) :
    (τ ≫ σ).appLoose m =
      PseudoDoubleCategoryStruct.vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl := (rfl)

end

end PrelaxDoubleFunctor

namespace PrelaxTightTrans

section Whisker

variable {C : Type u₀} [Category.{v₀} C] [PseudoDoubleCategory.{u₀, v₀, w₀, x₀} C]
  {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-- Left whiskering of a prelax tight transformation by a prelax double functor. -/
-- Exposed so `whiskerLeft_app` and `whiskerLeft_appLoose` compute in dependent cell types.
@[expose] def whiskerLeft (H : PrelaxDoubleFunctor C D) {F G : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F G) : PrelaxTightTrans (H.comp F) (H.comp G) where
  toNatTrans := CategoryTheory.Functor.whiskerLeft H.toFunctor
    (τ.toNatTrans : F.toFunctor ⟶ G.toFunctor)
  appLoose m := τ.appLoose (H.mapLoose m)
  naturality_cell α := τ.naturality_cell (H.mapCell α)

@[simp]
theorem whiskerLeft_toNatTrans (H : PrelaxDoubleFunctor C D) {F G : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F G) :
    ((whiskerLeft H τ).toNatTrans : (H.comp F).toFunctor ⟶ (H.comp G).toFunctor) =
      CategoryTheory.Functor.whiskerLeft H.toFunctor
        (τ.toNatTrans : F.toFunctor ⟶ G.toFunctor) := (rfl)

theorem whiskerLeft_app (H : PrelaxDoubleFunctor C D) {F G : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F G) (c : C) :
    (whiskerLeft H τ).app c = τ.app (H.obj c) := (rfl)

@[simp]
theorem whiskerLeft_appLoose (H : PrelaxDoubleFunctor C D) {F G : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F G) {a b : C} (m : Loose a b) :
    (whiskerLeft H τ).appLoose m = τ.appLoose (H.mapLoose m) := (rfl)

@[simp]
theorem whiskerLeft_id (H : PrelaxDoubleFunctor C D) (F : PrelaxDoubleFunctor D E) :
    whiskerLeft H (id F) = id (H.comp F) :=
  ext (fun _ => rfl) fun _ => Cell.cast_rfl _

@[simp]
theorem whiskerLeft_vcomp (H : PrelaxDoubleFunctor C D) {F₁ F₂ F₃ : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F₁ F₂) (σ : PrelaxTightTrans F₂ F₃) :
    whiskerLeft H (τ.vcomp σ) = (whiskerLeft H τ).vcomp (whiskerLeft H σ) :=
  ext (fun _ => rfl) fun _ => Cell.cast_rfl _

/-- Right whiskering of a prelax tight transformation by a prelax double functor. -/
-- Exposed so `whiskerRight_app` and `whiskerRight_appLoose` compute in dependent cell types.
@[expose] def whiskerRight {F G : PrelaxDoubleFunctor D E} (τ : PrelaxTightTrans F G)
    (H : PrelaxDoubleFunctor E K) : PrelaxTightTrans (F.comp H) (G.comp H) where
  toNatTrans := CategoryTheory.Functor.whiskerRight
    (τ.toNatTrans : F.toFunctor ⟶ G.toFunctor) H.toFunctor
  appLoose m := H.mapCell (τ.appLoose m)
  naturality_cell {a b c d m n f g} α := by
    have h := (H.mapCell_vcomp (F.mapCell α) (τ.appLoose n)
      (τ.naturality f) (τ.naturality g)).symm.trans
      ((congrArg H.mapCell (τ.naturality_cell α)).trans
        (H.mapCell_vcomp (τ.appLoose m) (G.mapCell α) rfl rfl))
    have hcast := congrArg (Cell.cast · (H.map_comp (τ.app a) (G.map f))
      (H.map_comp (τ.app b) (G.map g))) h
    simp only [PseudoDoubleCategory.cast_vcomp] at hcast
    exact hcast

@[simp]
theorem whiskerRight_toNatTrans {F G : PrelaxDoubleFunctor D E} (τ : PrelaxTightTrans F G)
    (H : PrelaxDoubleFunctor E K) :
    ((whiskerRight τ H).toNatTrans : (F.comp H).toFunctor ⟶ (G.comp H).toFunctor) =
      CategoryTheory.Functor.whiskerRight
        (τ.toNatTrans : F.toFunctor ⟶ G.toFunctor) H.toFunctor := (rfl)

theorem whiskerRight_app {F G : PrelaxDoubleFunctor D E} (τ : PrelaxTightTrans F G)
    (H : PrelaxDoubleFunctor E K) (a : D) :
    (whiskerRight τ H).app a = H.map (τ.app a) := (rfl)

@[simp]
theorem whiskerRight_appLoose {F G : PrelaxDoubleFunctor D E} (τ : PrelaxTightTrans F G)
    (H : PrelaxDoubleFunctor E K) {a b : D} (m : Loose a b) :
    (whiskerRight τ H).appLoose m = H.mapCell (τ.appLoose m) := (rfl)

@[simp]
theorem whiskerRight_id (F : PrelaxDoubleFunctor D E) (H : PrelaxDoubleFunctor E K) :
    whiskerRight (id F) H = id (F.comp H) :=
  ext' (fun a => H.map_id (F.obj a)) fun m =>
    (heq_of_eq (H.mapCell_id (F.mapLoose m))).trans
      (Cell.cast_heq (cellId (H.mapLoose (F.mapLoose m))) _ _)

@[simp]
theorem whiskerRight_vcomp {F₁ F₂ F₃ : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F₁ F₂) (σ : PrelaxTightTrans F₂ F₃) (H : PrelaxDoubleFunctor E K) :
    whiskerRight (τ.vcomp σ) H = (whiskerRight τ H).vcomp (whiskerRight σ H) :=
  ext' (fun a => H.map_comp (τ.app a) (σ.app a)) fun m =>
    (heq_of_eq (H.mapCell_vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl)).trans
      (PseudoDoubleCategory.vcomp_heq_vcomp (H.mapCell (τ.appLoose m)) (H.mapCell (σ.appLoose m))
        _ _ rfl rfl)

/-- Whiskering exchange law for prelax tight transformations. -/
theorem whisker_exchange {F₁ G₁ : PrelaxDoubleFunctor D E} {F₂ G₂ : PrelaxDoubleFunctor E K}
    (τ : PrelaxTightTrans F₁ G₁) (σ : PrelaxTightTrans F₂ G₂) :
    (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ) =
      (whiskerLeft F₁ σ).vcomp (whiskerRight τ G₂) :=
  ext' (fun a => σ.naturality (τ.app a)) fun m =>
    (PseudoDoubleCategory.vcomp_heq_vcomp (F₂.mapCell (τ.appLoose m))
      (σ.appLoose (G₁.mapLoose m)) rfl rfl (σ.naturality (τ.app _))
      (σ.naturality (τ.app _))).trans
      (heq_of_eq (σ.naturality_cell (τ.appLoose m)))

/-- Horizontal composition of prelax tight transformations. -/
-- Exposed so `hcomp_app` and `hcomp_appLoose` compute in dependent cell types.
@[expose] def hcomp {F₁ G₁ : PrelaxDoubleFunctor D E} {F₂ G₂ : PrelaxDoubleFunctor E K}
    (τ : PrelaxTightTrans F₁ G₁) (σ : PrelaxTightTrans F₂ G₂) :
    PrelaxTightTrans (F₁.comp F₂) (G₁.comp G₂) :=
  (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ)

theorem hcomp_def {F₁ G₁ : PrelaxDoubleFunctor D E} {F₂ G₂ : PrelaxDoubleFunctor E K}
    (τ : PrelaxTightTrans F₁ G₁) (σ : PrelaxTightTrans F₂ G₂) :
    hcomp τ σ = (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ) := (rfl)

theorem hcomp_app {F₁ G₁ : PrelaxDoubleFunctor D E} {F₂ G₂ : PrelaxDoubleFunctor E K}
    (τ : PrelaxTightTrans F₁ G₁) (σ : PrelaxTightTrans F₂ G₂) (a : D) :
    (hcomp τ σ).app a = F₂.map (τ.app a) ≫ σ.app (G₁.obj a) := (rfl)

@[simp]
theorem hcomp_toNatTrans {F₁ G₁ : PrelaxDoubleFunctor D E} {F₂ G₂ : PrelaxDoubleFunctor E K}
    (τ : PrelaxTightTrans F₁ G₁) (σ : PrelaxTightTrans F₂ G₂) :
    ((hcomp τ σ).toNatTrans : (F₁.comp F₂).toFunctor ⟶ (G₁.comp G₂).toFunctor) =
      (τ.toNatTrans : F₁.toFunctor ⟶ G₁.toFunctor) ◫
        (σ.toNatTrans : F₂.toFunctor ⟶ G₂.toFunctor) :=
  NatTrans.ext (funext fun a => by
    rw [NatTrans.hcomp_app]
    exact (hcomp_app τ σ a).trans (σ.naturality (τ.app a)))

@[simp]
theorem hcomp_appLoose {F₁ G₁ : PrelaxDoubleFunctor D E} {F₂ G₂ : PrelaxDoubleFunctor E K}
    (τ : PrelaxTightTrans F₁ G₁) (σ : PrelaxTightTrans F₂ G₂) {a b : D} (m : Loose a b) :
    (hcomp τ σ).appLoose m =
      PseudoDoubleCategoryStruct.vcomp
        (F₂.mapCell (τ.appLoose m)) (σ.appLoose (G₁.mapLoose m)) rfl rfl := (rfl)

@[simp]
theorem hcomp_id (F₁ : PrelaxDoubleFunctor D E) (F₂ : PrelaxDoubleFunctor E K) :
    hcomp (id F₁) (id F₂) = id (F₁.comp F₂) := by
  rw [hcomp_def, whiskerRight_id, whiskerLeft_id]
  exact Category.id_comp (𝟙 (F₁.comp F₂))

/-- The interchange law between horizontal and vertical composition of prelax tight
transformations. -/
theorem hcomp_vcomp {F₁ G₁ H₁ : PrelaxDoubleFunctor D E} {F₂ G₂ H₂ : PrelaxDoubleFunctor E K}
    (τ₁ : PrelaxTightTrans F₁ G₁) (τ₂ : PrelaxTightTrans G₁ H₁)
    (σ₁ : PrelaxTightTrans F₂ G₂) (σ₂ : PrelaxTightTrans G₂ H₂) :
    hcomp (τ₁.vcomp τ₂) (σ₁.vcomp σ₂) = (hcomp τ₁ σ₁).vcomp (hcomp τ₂ σ₂) := by
  rw [hcomp_def, hcomp_def, hcomp_def, whiskerRight_vcomp, whiskerLeft_vcomp]
  calc ((whiskerRight τ₁ F₂).vcomp (whiskerRight τ₂ F₂)).vcomp
        ((whiskerLeft H₁ σ₁).vcomp (whiskerLeft H₁ σ₂))
      = (whiskerRight τ₁ F₂).vcomp
          (((whiskerRight τ₂ F₂).vcomp (whiskerLeft H₁ σ₁)).vcomp (whiskerLeft H₁ σ₂)) := by
        rw [vcomp_assoc, ← vcomp_assoc (whiskerRight τ₂ F₂)]
    _ = (whiskerRight τ₁ F₂).vcomp
          (((whiskerLeft G₁ σ₁).vcomp (whiskerRight τ₂ G₂)).vcomp (whiskerLeft H₁ σ₂)) := by
        rw [whisker_exchange τ₂ σ₁]
    _ = ((whiskerRight τ₁ F₂).vcomp (whiskerLeft G₁ σ₁)).vcomp
          ((whiskerRight τ₂ G₂).vcomp (whiskerLeft H₁ σ₂)) := by
        rw [vcomp_assoc (whiskerLeft G₁ σ₁), ← vcomp_assoc]

end Whisker

/-! ### Induced natural transformation on loose arrows -/

section LooseArrow

variable {C : Type u₀} [Category.{v₀} C] [PseudoDoubleCategory.{u₀, v₀, w₀, x₀} C]
  {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-- The natural transformation `F.mapLooseArrow ⟶ G.mapLooseArrow` between the induced functors
on categories of loose arrows. -/
def toLooseArrowNatTrans {F G : PrelaxDoubleFunctor D E} (τ : PrelaxTightTrans F G) :
    F.mapLooseArrow ⟶ G.mapLooseArrow where
  app X := ⟨τ.app X.src, τ.app X.tgt, τ.appLoose X.loose⟩
  naturality _ _ φ :=
    LooseArrow.Hom.ext' (τ.naturality φ.left) (τ.naturality φ.right) <| by
      rw [LooseArrow.comp_cell, LooseArrow.comp_cell]
      exact (PseudoDoubleCategory.vcomp_heq_vcomp (F.mapCell φ.cell) (τ.appLoose _)
        rfl rfl (τ.naturality φ.left) (τ.naturality φ.right)).trans
        (heq_of_eq (τ.naturality_cell φ.cell))

@[simp]
theorem toLooseArrowNatTrans_app {F G : PrelaxDoubleFunctor D E} (τ : PrelaxTightTrans F G)
    (X : LooseArrow D) :
    τ.toLooseArrowNatTrans.app X = ⟨τ.app X.src, τ.app X.tgt, τ.appLoose X.loose⟩ := (rfl)

@[simp]
theorem id_toLooseArrowNatTrans (F : PrelaxDoubleFunctor D E) :
    (id F).toLooseArrowNatTrans = 𝟙 F.mapLooseArrow :=
  NatTrans.ext (funext fun _ => rfl)

@[simp]
theorem vcomp_toLooseArrowNatTrans {F G H : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F G) (σ : PrelaxTightTrans G H) :
    (τ.vcomp σ).toLooseArrowNatTrans = τ.toLooseArrowNatTrans ≫ σ.toLooseArrowNatTrans :=
  NatTrans.ext (funext fun _ => rfl)

@[simp]
theorem whiskerLeft_toLooseArrowNatTrans (H : PrelaxDoubleFunctor C D)
    {F G : PrelaxDoubleFunctor D E} (τ : PrelaxTightTrans F G) :
    (whiskerLeft H τ).toLooseArrowNatTrans =
      CategoryTheory.Functor.whiskerLeft H.mapLooseArrow τ.toLooseArrowNatTrans :=
  NatTrans.ext (funext fun _ => rfl)

@[simp]
theorem whiskerRight_toLooseArrowNatTrans {F G : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F G) (H : PrelaxDoubleFunctor E K) :
    (whiskerRight τ H).toLooseArrowNatTrans =
      CategoryTheory.Functor.whiskerRight τ.toLooseArrowNatTrans H.mapLooseArrow :=
  NatTrans.ext (funext fun _ => rfl)

@[simp]
theorem hcomp_toLooseArrowNatTrans {F₁ G₁ : PrelaxDoubleFunctor D E}
    {F₂ G₂ : PrelaxDoubleFunctor E K} (τ : PrelaxTightTrans F₁ G₁)
    (σ : PrelaxTightTrans F₂ G₂) :
    (hcomp τ σ).toLooseArrowNatTrans = τ.toLooseArrowNatTrans ◫ σ.toLooseArrowNatTrans :=
  NatTrans.ext (funext fun X => by
    rw [hcomp_def, whisker_exchange]
    simp)

theorem whiskerRight_toLooseArrowNatTrans_src {F G : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F G) :
    CategoryTheory.Functor.whiskerRight τ.toLooseArrowNatTrans (PseudoDoubleCategory.src E) =
      CategoryTheory.Functor.whiskerLeft (PseudoDoubleCategory.src D)
        (τ.toNatTrans : F.toFunctor ⟶ G.toFunctor) :=
  NatTrans.ext (funext fun _ => rfl)

theorem whiskerRight_toLooseArrowNatTrans_tgt {F G : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F G) :
    CategoryTheory.Functor.whiskerRight τ.toLooseArrowNatTrans (PseudoDoubleCategory.tgt E) =
      CategoryTheory.Functor.whiskerLeft (PseudoDoubleCategory.tgt D)
        (τ.toNatTrans : F.toFunctor ⟶ G.toFunctor) :=
  NatTrans.ext (funext fun _ => rfl)

end LooseArrow

end PrelaxTightTrans

namespace PrelaxDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

@[simp]
theorem id_toLooseArrowNatTrans (F : PrelaxDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toLooseArrowNatTrans = 𝟙 F.mapLooseArrow :=
  PrelaxTightTrans.id_toLooseArrowNatTrans F

@[simp]
theorem comp_toLooseArrowNatTrans {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toLooseArrowNatTrans = τ.toLooseArrowNatTrans ≫ σ.toLooseArrowNatTrans :=
  PrelaxTightTrans.vcomp_toLooseArrowNatTrans τ σ

end

section Functors

variable (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  (E : Type u₂) [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- The forgetful functor taking a prelax double functor to its underlying functor on tight
categories. -/
-- Exposed so `obj` and `map` reduce in dependent types of `forgetToTight_map`, `isIso_app`,
-- and `inv_app`.
@[expose] def forgetToTight :
    PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤ (D ⥤ E) where
  obj F := F.toFunctor
  map τ := τ.toNatTrans

@[simp]
theorem forgetToTight_obj (F : PrelaxDoubleFunctor D E) :
    (forgetToTight D E).obj F = F.toFunctor := (rfl)

@[simp]
theorem forgetToTight_map {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    (forgetToTight D E).map τ = (τ.toNatTrans : F.toFunctor ⟶ G.toFunctor) := (rfl)

/-- The functor taking a prelax double functor to the induced functor on categories of loose
arrows. -/
-- Exposed so `obj` and `map` reduce in dependent types of `toLooseArrowFunctor_map` and
-- `isIso_toLooseArrowNatTrans`.
@[expose] def toLooseArrowFunctor :
    PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤ (LooseArrow D ⥤ LooseArrow E) where
  obj F := F.mapLooseArrow
  map τ := τ.toLooseArrowNatTrans

@[simp]
theorem toLooseArrowFunctor_obj (F : PrelaxDoubleFunctor D E) :
    (toLooseArrowFunctor D E).obj F = F.mapLooseArrow := (rfl)

@[simp]
theorem toLooseArrowFunctor_map {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    (toLooseArrowFunctor D E).map τ = τ.toLooseArrowNatTrans := (rfl)

instance : (toLooseArrowFunctor D E).Faithful where
  map_injective h :=
    PrelaxTightTrans.ext'
      (fun a => congrArg LooseArrow.Hom.left (NatTrans.congr_app h ⟨a, a, looseId a⟩))
      (fun m => congr_arg_heq LooseArrow.Hom.cell (NatTrans.congr_app h ⟨_, _, m⟩))

end Functors

end PrelaxDoubleFunctor

/-! ### Characterization of isomorphisms -/

namespace PrelaxTightTrans

section Iso

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {F G : PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E}

instance isIso_app (τ : F ⟶ G) [IsIso τ] (a : D) : IsIso (τ.app a) :=
  inferInstanceAs (IsIso (((PrelaxDoubleFunctor.forgetToTight D E).map τ).app a))

instance isIso_toLooseArrowNatTrans (τ : F ⟶ G) [IsIso τ] : IsIso τ.toLooseArrowNatTrans :=
  (PrelaxDoubleFunctor.toLooseArrowFunctor D E).map_isIso τ

instance isIsoCell_appLoose (τ : F ⟶ G) [IsIso τ] {a b : D} (m : Loose a b) :
    IsIsoCell (τ.appLoose m) :=
  inferInstanceAs (IsIsoCell (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩).cell)

/-- Construct the inverse prelax tight transformation from pointwise invertible tight and loose
components. -/
-- Exposed so `invOfComponents_app` and `invOfComponents_appLoose` compute in dependent cell types.
@[expose] noncomputable def invOfComponents (τ : PrelaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    PrelaxTightTrans G F where
  app a := inv (τ.app a)
  naturality f := by simp
  appLoose m := invCell (τ.appLoose m)
  naturality_cell {a b c d m n f g} α := by
    rw [← IsIsoCell.toCellIso_inv (τ.appLoose m), ← IsIsoCell.toCellIso_inv (τ.appLoose n)]
    have hnat := τ.naturality_cell α
    rw [← IsIsoCell.toCellIso_hom (τ.appLoose m), ← IsIsoCell.toCellIso_hom (τ.appLoose n)] at hnat
    exact CellIso.vcomp_inv_eq_inv_vcomp (IsIsoCell.toCellIso (τ.appLoose m))
      (IsIsoCell.toCellIso (τ.appLoose n)) hnat
      (hk₁ := by simp) (hk₂ := by simp) (hk₁' := rfl) (hk₂' := rfl)

@[simp]
theorem invOfComponents_app (τ : PrelaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] (a : D) :
    τ.invOfComponents.app a = inv (τ.app a) := (rfl)

@[simp]
theorem invOfComponents_appLoose (τ : PrelaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)]
    {a b : D} (m : Loose a b) :
    τ.invOfComponents.appLoose m = invCell (τ.appLoose m) := (rfl)

@[simp]
theorem vcomp_invOfComponents (τ : PrelaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    τ.vcomp τ.invOfComponents = id F :=
  ext' (fun a => IsIso.hom_inv_id (τ.app a)) fun {a b} m =>
    (PseudoDoubleCategory.vcomp_heq_vcomp (τ.appLoose m) (invCell (τ.appLoose m))
      rfl rfl (IsIso.hom_inv_id (τ.app a)) (IsIso.hom_inv_id (τ.app b))).trans
      (heq_of_eq (vcomp_invCell (τ.appLoose m)))

@[simp]
theorem invOfComponents_vcomp (τ : PrelaxTightTrans F G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    τ.invOfComponents.vcomp τ = id G :=
  ext' (fun a => IsIso.inv_hom_id (τ.app a)) fun {a b} m =>
    (PseudoDoubleCategory.vcomp_heq_vcomp (invCell (τ.appLoose m)) (τ.appLoose m)
      rfl rfl (IsIso.inv_hom_id (τ.app a)) (IsIso.inv_hom_id (τ.app b))).trans
      (heq_of_eq (invCell_vcomp (τ.appLoose m)))

/-- A prelax tight transformation is an isomorphism if all its tight components are isomorphisms
and all its loose component cells are invertible. -/
theorem isIso_of_components (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    IsIso τ :=
  ⟨⟨τ.invOfComponents, vcomp_invOfComponents τ, invOfComponents_vcomp τ⟩⟩

/-- A prelax tight transformation is an isomorphism iff all its tight components are isomorphisms
and all its loose component cells are invertible. -/
theorem isIso_iff (τ : F ⟶ G) :
    IsIso τ ↔
      (∀ a : D, IsIso (τ.app a)) ∧
      ∀ {a b : D} (m : Loose a b) [IsIso (τ.app a)] [IsIso (τ.app b)], IsIsoCell (τ.appLoose m) :=
  ⟨fun _ => ⟨fun _ => inferInstance, fun _ => inferInstance⟩,
    fun ⟨_, _⟩ => isIso_of_components τ⟩

/-- A prelax tight transformation is an isomorphism iff its induced natural transformation on
categories of loose arrows is a natural isomorphism. -/
theorem isIso_iff_isIso_toLooseArrowNatTrans (τ : F ⟶ G) :
    IsIso τ ↔ IsIso τ.toLooseArrowNatTrans := by
  refine ⟨fun _ => inferInstance, fun _ => ?_⟩
  have _ : ∀ a : D, IsIso (τ.app a) := fun a =>
    inferInstanceAs (IsIso (τ.toLooseArrowNatTrans.app ⟨a, a, looseId a⟩).left)
  have _ : ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m) := fun {a b} m =>
    inferInstanceAs (IsIsoCell (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩).cell)
  exact isIso_of_components τ

@[simp]
theorem inv_app (τ : F ⟶ G) [IsIso τ] (a : D) :
    (inv τ).app a = inv (τ.app a) := by
  have h : ((PrelaxDoubleFunctor.forgetToTight D E).map (inv τ)).app a =
      (inv ((PrelaxDoubleFunctor.forgetToTight D E).map τ)).app a := by
    rw [Functor.map_inv]
  rw [NatIso.isIso_inv_app ((PrelaxDoubleFunctor.forgetToTight D E).map τ) a] at h
  exact h

@[simp]
theorem inv_appLoose_cast (τ : F ⟶ G) [IsIso τ] {a b : D} (m : Loose a b) :
    ((inv τ).appLoose m).cast (inv_app τ a) (inv_app τ b) = invCell (τ.appLoose m) := by
  have h : (inv τ).toLooseArrowNatTrans.app ⟨a, b, m⟩ =
      inv (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩) :=
    (NatTrans.congr_app ((PrelaxDoubleFunctor.toLooseArrowFunctor D E).map_inv τ) ⟨a, b, m⟩).trans
      (NatIso.isIso_inv_app τ.toLooseArrowNatTrans ⟨a, b, m⟩)
  have hc := congrArg (Cell.cast ·
      (LooseArrow.inv_left (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩))
      (LooseArrow.inv_right (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩)))
    (LooseArrow.cell_cast_eq_of_eq h)
  rw [Cell.cast_cast, LooseArrow.inv_cell_cast] at hc
  exact hc

end Iso

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

instance : (PrelaxDoubleFunctor.toLooseArrowFunctor D E).ReflectsIsomorphisms where
  reflects τ h := (isIso_iff_isIso_toLooseArrowNatTrans τ).mpr h

/-- A morphism `τ` whose image under `Φ : 𝒜 ⥤ PrelaxDoubleFunctor D E` is an isomorphism is itself
an isomorphism whenever pointwise invertibility of `(Φ.map τ).app` and `(Φ.map τ).appLoose`
suffices. -/
theorem isIso_of_isIso_map {𝒜 : Type u₀} [Category.{v₀} 𝒜]
    (Φ : 𝒜 ⥤ PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E)
    {X Y : 𝒜} (τ : X ⟶ Y) [IsIso (Φ.map τ)]
    (h : (∀ a : D, IsIso ((Φ.map τ).app a)) →
      (∀ {a b : D} (m : Loose a b), IsIsoCell ((Φ.map τ).appLoose m)) → IsIso τ) :
    IsIso τ :=
  h (fun a => isIso_app (Φ.map τ) a) (fun m => isIsoCell_appLoose (Φ.map τ) m)

/-- For any functor `Φ : 𝒜 ⥤ PrelaxDoubleFunctor D E` and isomorphism `τ` in `𝒜`, the tight
component of `Φ.map (inv τ)` is the inverse of the tight component of `Φ.map τ`. -/
theorem map_inv_app {𝒜 : Type u₀} [Category.{v₀} 𝒜]
    (Φ : 𝒜 ⥤ PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E)
    {X Y : 𝒜} (τ : X ⟶ Y) [IsIso τ] (a : D) :
    (Φ.map (inv τ)).app a = inv ((Φ.map τ).app a) := by
  rw [Φ.map_inv, inv_app]

/-- For any functor `Φ : 𝒜 ⥤ PrelaxDoubleFunctor D E` and isomorphism `τ` in `𝒜`, the loose
component of `Φ.map (inv τ)` casts to the inverse cell of the loose component of `Φ.map τ`. -/
theorem map_inv_appLoose_cast {𝒜 : Type u₀} [Category.{v₀} 𝒜]
    (Φ : 𝒜 ⥤ PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E)
    {X Y : 𝒜} (τ : X ⟶ Y) [IsIso τ] {a b : D} (m : Loose a b) :
    ((Φ.map (inv τ)).appLoose m).cast (map_inv_app Φ τ a) (map_inv_app Φ τ b) =
      invCell ((Φ.map τ).appLoose m) := by
  have hc := congrArg (Cell.cast · (inv_app (Φ.map τ) a) (inv_app (Φ.map τ) b))
    (congr_appLoose (Φ.map_inv τ) m)
  rw [Cell.cast_cast, inv_appLoose_cast] at hc
  exact hc

end

end PrelaxTightTrans

end TauCeti
