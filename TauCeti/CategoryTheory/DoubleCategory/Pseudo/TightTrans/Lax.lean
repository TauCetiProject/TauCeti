/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Prelax

/-!
# Lax tight transformations

A lax tight transformation `τ : LaxTightTrans F G` between lax double functors
`F G : LaxDoubleFunctor D E` is a prelax tight transformation between their underlying prelax
double functors that commutes with the unit and composition comparison cells `mapUnit` and
`mapComp`.

## Main declarations

* `TauCeti.LaxTightTrans`: lax tight transformations, extensionality (`ext`, `ext_toPrelax`),
  and the category structure on `LaxDoubleFunctor D E`.
* `TauCeti.LaxTightTrans.whiskerLeft`, `TauCeti.LaxTightTrans.whiskerRight`, and
  `TauCeti.LaxTightTrans.hcomp`: whiskering and horizontal composition satisfying interchange
  (`hcomp_comp`) and strict 2-categorical coherence laws.
* `TauCeti.LaxTightTrans.isIso_iff` and `TauCeti.LaxTightTrans.isoOfComponents`: a lax tight
  transformation is an isomorphism iff all tight components are isomorphisms and all loose
  component cells are invertible.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 6.15.
* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220, §1.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃ u₄ v₄ w₄ x₄

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Lax tight transformations -/

/-- A tight transformation between lax double functors: a prelax tight transformation compatible
with the unit and composition comparison cells `mapUnit` and `mapComp`. -/
structure LaxTightTrans
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F G : LaxDoubleFunctor D E)
    extends PrelaxTightTrans F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor where
  /-- Compatibility with unit comparison cells. -/
  mapUnit_compat : ∀ a : D,
    vcomp (F.mapUnit a) (appLoose (looseId a)) (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitCell (app a)) (G.mapUnit a) (Category.comp_id _) (Category.comp_id _)
  /-- Compatibility with composition comparison cells. -/
  mapComp_compat : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
    vcomp (F.mapComp m n) (appLoose (m ⊙ n)) (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (appLoose m) (appLoose n)) (G.mapComp m n)
        (Category.comp_id _) (Category.comp_id _)

namespace LaxTightTrans

attribute [simp] mapUnit_compat mapComp_compat

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-- Two lax tight transformations are equal when their underlying prelax tight transformations
agree. -/
theorem ext_toPrelax {F G : LaxDoubleFunctor D E} {τ σ : LaxTightTrans F G}
    (h : τ.toPrelaxTightTrans = σ.toPrelaxTightTrans) : τ = σ := by
  cases τ with | mk τp _ _ =>
  cases σ with | mk σp _ _ =>
  dsimp only at h
  subst h
  rfl

/-- Two lax tight transformations are equal when their tight components are equal and their loose
component cells agree after frame transport. -/
@[ext (iff := false)]
theorem ext {F G : LaxDoubleFunctor D E} {τ σ : LaxTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b), (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  ext_toPrelax (PrelaxTightTrans.ext happ hloose)

variable (F : LaxDoubleFunctor D E) in
/-- The identity lax tight transformation on a lax double functor. -/
-- Exposed so `toPrelaxTightTrans` reduces definitionally.
@[expose] def id : LaxTightTrans F F where
  __ := PrelaxTightTrans.id F.toPrelaxDoubleFunctor
  mapUnit_compat a := by
    dsimp only [PrelaxTightTrans.id, NatTrans.id]
    simp
  mapComp_compat m n := by
    dsimp only [PrelaxTightTrans.id, NatTrans.id]
    simp [PseudoDoubleCategory.hcomp_cellId]

/-- Vertical composition of lax tight transformations. -/
-- Exposed so `toPrelaxTightTrans` reduces definitionally.
@[expose] def comp {F G H : LaxDoubleFunctor D E}
    (τ : LaxTightTrans F G) (σ : LaxTightTrans G H) : LaxTightTrans F H where
  __ := PrelaxTightTrans.comp τ.toPrelaxTightTrans σ.toPrelaxTightTrans
  mapUnit_compat a := by
    dsimp only [PrelaxTightTrans.comp, NatTrans.vcomp]
    calc
      vcomp (F.mapUnit a) (vcomp (τ.appLoose _) (σ.appLoose _) rfl rfl)
          (Category.id_comp _) (Category.id_comp _)
          = vcomp (vcomp (F.mapUnit a) (τ.appLoose _) (Category.id_comp _) (Category.id_comp _))
              (σ.appLoose _) rfl rfl :=
        (PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (τ.appLoose _) (σ.appLoose _)
          (Category.id_comp _) (Category.id_comp _) rfl rfl rfl rfl
          (Category.id_comp _) (Category.id_comp _)).symm
      _ = vcomp (vcomp (unitCell (τ.app a)) (G.mapUnit a)
              (Category.comp_id _) (Category.comp_id _)) (σ.appLoose _) rfl rfl := by
        rw [τ.mapUnit_compat a]
      _ = vcomp (unitCell (τ.app a))
              (vcomp (G.mapUnit a) (σ.appLoose _) (Category.id_comp _) (Category.id_comp _))
              rfl rfl :=
        PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnit a) (σ.appLoose _)
          (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
          rfl rfl rfl rfl
      _ = vcomp (unitCell (τ.app a))
              (vcomp (unitCell (σ.app a)) (H.mapUnit a)
                (Category.comp_id _) (Category.comp_id _)) rfl rfl := by
        rw [σ.mapUnit_compat a]
      _ = vcomp (vcomp (unitCell (τ.app a)) (unitCell (σ.app a)) rfl rfl) (H.mapUnit a)
              (Category.comp_id _) (Category.comp_id _) :=
        (PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (unitCell (σ.app a)) (H.mapUnit a)
          rfl rfl (Category.comp_id _) (Category.comp_id _)
          (Category.comp_id _) (Category.comp_id _) rfl rfl).symm
      _ = vcomp (unitCell (τ.app a ≫ σ.app a)) (H.mapUnit a)
              (Category.comp_id _) (Category.comp_id _) := by
        rw [PseudoDoubleCategory.unitCell_comp (τ.app a) (σ.app a) rfl]
  mapComp_compat m n := by
    dsimp only [PrelaxTightTrans.comp, NatTrans.vcomp]
    calc
      vcomp (F.mapComp m n) (vcomp (τ.appLoose _) (σ.appLoose _) rfl rfl)
          (Category.id_comp _) (Category.id_comp _)
          = vcomp (vcomp (F.mapComp m n) (τ.appLoose _) (Category.id_comp _) (Category.id_comp _))
              (σ.appLoose _) rfl rfl :=
        (PseudoDoubleCategory.vcomp_assoc (F.mapComp m n) (τ.appLoose _) (σ.appLoose _)
          (Category.id_comp _) (Category.id_comp _) rfl rfl rfl rfl
          (Category.id_comp _) (Category.id_comp _)).symm
      _ = vcomp (vcomp (hcomp (τ.appLoose m) (τ.appLoose n)) (G.mapComp m n)
              (Category.comp_id _) (Category.comp_id _)) (σ.appLoose _) rfl rfl := by
        rw [τ.mapComp_compat m n]
      _ = vcomp (hcomp (τ.appLoose m) (τ.appLoose n))
              (vcomp (G.mapComp m n) (σ.appLoose _) (Category.id_comp _) (Category.id_comp _))
              rfl rfl :=
        PseudoDoubleCategory.vcomp_assoc (hcomp (τ.appLoose m) (τ.appLoose n))
          (G.mapComp m n) (σ.appLoose _)
          (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
          rfl rfl rfl rfl
      _ = vcomp (hcomp (τ.appLoose m) (τ.appLoose n))
              (vcomp (hcomp (σ.appLoose m) (σ.appLoose n)) (H.mapComp m n)
                (Category.comp_id _) (Category.comp_id _)) rfl rfl := by
        rw [σ.mapComp_compat m n]
      _ = vcomp (vcomp (hcomp (τ.appLoose m) (τ.appLoose n))
              (hcomp (σ.appLoose m) (σ.appLoose n)) rfl rfl) (H.mapComp m n)
              (Category.comp_id _) (Category.comp_id _) :=
        (PseudoDoubleCategory.vcomp_assoc (hcomp (τ.appLoose m) (τ.appLoose n))
          (hcomp (σ.appLoose m) (σ.appLoose n)) (H.mapComp m n)
          rfl rfl (Category.comp_id _) (Category.comp_id _)
          (Category.comp_id _) (Category.comp_id _) rfl rfl).symm
      _ = vcomp (hcomp (vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl)
              (vcomp (τ.appLoose n) (σ.appLoose n) rfl rfl)) (H.mapComp m n)
              (Category.comp_id _) (Category.comp_id _) := by
        rw [← PseudoDoubleCategory.interchange _ _ _ _ rfl rfl rfl]

/-- The category of lax double functors and lax tight transformations. -/
instance category :
    Category.{max u₁ w₁ v₂ x₂} (LaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E) where
  Hom F G := LaxTightTrans F G
  id F := LaxTightTrans.id F
  comp τ σ := LaxTightTrans.comp τ σ
  id_comp τ := ext_toPrelax (@Category.id_comp (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans)
  comp_id τ := ext_toPrelax (@Category.comp_id (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans)
  assoc τ σ ρ := ext_toPrelax (@Category.assoc (PrelaxDoubleFunctor D E) _ _ _ _ _
    τ.toPrelaxTightTrans σ.toPrelaxTightTrans ρ.toPrelaxTightTrans)

@[simp]
theorem id_toPrelaxTightTrans (F : LaxDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toPrelaxTightTrans = 𝟙 F.toPrelaxDoubleFunctor :=
  (rfl)

@[simp]
theorem comp_toPrelaxTightTrans {F G H : LaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toPrelaxTightTrans =
      @CategoryStruct.comp (PrelaxDoubleFunctor D E) _ _ _ _
        τ.toPrelaxTightTrans σ.toPrelaxTightTrans :=
  (rfl)

@[simp]
theorem eqToHom_toPrelaxTightTrans {F G : LaxDoubleFunctor D E} (h : F = G) :
    (eqToHom h).toPrelaxTightTrans =
      eqToHom (congrArg LaxDoubleFunctor.toPrelaxDoubleFunctor h) := by
  subst h
  rfl

/-! ### Whiskering and horizontal composition -/

/-- Left whiskering of a lax tight transformation by a lax double functor. -/
-- Exposed so `toPrelaxTightTrans` computes definitionally.
@[expose] def whiskerLeft (F : LaxDoubleFunctor D E) {G H : LaxDoubleFunctor E K}
    (τ : G ⟶ H) : F.comp G ⟶ F.comp H where
  __ := PrelaxTightTrans.whiskerLeft F.toPrelaxDoubleFunctor τ.toPrelaxTightTrans
  mapUnit_compat a := by
    rw [LaxDoubleFunctor.comp_mapUnit, LaxDoubleFunctor.comp_mapUnit]
    refine (Globular.comp_vcomp (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a))
      (τ.appLoose (F.mapLoose (looseId a)))).trans (Eq.trans ?_
        (Globular.vcomp_comp (unitCell (τ.app (F.obj a))) (H.mapUnit (F.obj a))
          (H.mapGlobular (F.mapUnit a))).symm)
    rw [τ.naturality_globular (F.mapUnit a), ← Globular.vcomp_assoc, τ.mapUnit_compat (F.obj a)]
  mapComp_compat m n := by
    rw [LaxDoubleFunctor.comp_mapComp, LaxDoubleFunctor.comp_mapComp]
    refine (Globular.comp_vcomp (G.mapComp (F.mapLoose m) (F.mapLoose n))
      (G.mapGlobular (F.mapComp m n)) (τ.appLoose (F.mapLoose (m ⊙ n)))).trans (Eq.trans ?_
        (Globular.vcomp_comp (PseudoDoubleCategoryStruct.hcomp (τ.appLoose (F.mapLoose m))
          (τ.appLoose (F.mapLoose n))) (H.mapComp (F.mapLoose m) (F.mapLoose n))
          (H.mapGlobular (F.mapComp m n))).symm)
    rw [τ.naturality_globular (F.mapComp m n), ← Globular.vcomp_assoc,
      τ.mapComp_compat (F.mapLoose m) (F.mapLoose n)]

@[simp]
theorem whiskerLeft_toPrelaxTightTrans (F : LaxDoubleFunctor D E) {G H : LaxDoubleFunctor E K}
    (τ : G ⟶ H) :
    (whiskerLeft F τ).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerLeft F.toPrelaxDoubleFunctor τ.toPrelaxTightTrans :=
  (rfl)

/-- Right whiskering of a lax tight transformation by a lax double functor. -/
-- Exposed so `toPrelaxTightTrans` computes definitionally.
@[expose] def whiskerRight {F G : LaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : LaxDoubleFunctor E K) : F.comp H ⟶ G.comp H where
  __ := PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor
  mapUnit_compat a := by
    rw [LaxDoubleFunctor.comp_mapUnit, LaxDoubleFunctor.comp_mapUnit]
    refine (Globular.comp_vcomp (H.mapUnit (F.obj a)) (H.mapGlobular (F.mapUnit a))
      (H.mapCell (τ.appLoose (looseId a)))).trans (Eq.trans ?_
        (Globular.vcomp_comp (unitCell (H.map (τ.app a))) (H.mapUnit (G.obj a))
          (H.mapGlobular (G.mapUnit a))).symm)
    rw [PrelaxDoubleFunctor.mapGlobular_vcomp, τ.mapUnit_compat a,
      ← PrelaxDoubleFunctor.vcomp_mapGlobular, ← Globular.vcomp_assoc,
      ← H.mapUnit_naturality (τ.app a)]
  mapComp_compat m n := by
    rw [LaxDoubleFunctor.comp_mapComp, LaxDoubleFunctor.comp_mapComp]
    refine (Globular.comp_vcomp (H.mapComp (F.mapLoose m) (F.mapLoose n))
      (H.mapGlobular (F.mapComp m n)) (H.mapCell (τ.appLoose (m ⊙ n)))).trans (Eq.trans ?_
        (Globular.vcomp_comp (PseudoDoubleCategoryStruct.hcomp (H.mapCell (τ.appLoose m))
          (H.mapCell (τ.appLoose n))) (H.mapComp (G.mapLoose m) (G.mapLoose n))
          (H.mapGlobular (G.mapComp m n))).symm)
    rw [PrelaxDoubleFunctor.mapGlobular_vcomp, τ.mapComp_compat m n,
      ← PrelaxDoubleFunctor.vcomp_mapGlobular, ← Globular.vcomp_assoc,
      ← H.mapComp_naturality (τ.appLoose m) (τ.appLoose n)]

@[simp]
theorem whiskerRight_toPrelaxTightTrans {F G : LaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : LaxDoubleFunctor E K) :
    (whiskerRight τ H).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor :=
  (rfl)

/-- Horizontal composition of lax tight transformations. -/
-- Exposed so `toPrelaxTightTrans` computes definitionally.
@[expose] def hcomp {F G : LaxDoubleFunctor D E} {H K' : LaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') : F.comp H ⟶ G.comp K' :=
  whiskerRight τ H ≫ whiskerLeft G σ

theorem hcomp_def {F G : LaxDoubleFunctor D E} {H K' : LaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    hcomp τ σ = whiskerRight τ H ≫ whiskerLeft G σ :=
  (rfl)

@[simp]
theorem hcomp_toPrelaxTightTrans {F G : LaxDoubleFunctor D E} {H K' : LaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    (hcomp τ σ).toPrelaxTightTrans =
      PrelaxTightTrans.hcomp τ.toPrelaxTightTrans σ.toPrelaxTightTrans :=
  (rfl)

@[simp]
theorem whiskerLeft_id (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K) :
    whiskerLeft F (𝟙 G) = 𝟙 (F.comp G) :=
  ext_toPrelax (PrelaxTightTrans.whiskerLeft_id _ _)

@[simp]
theorem whiskerLeft_comp (F : LaxDoubleFunctor D E) {G H K' : LaxDoubleFunctor E K}
    (τ : G ⟶ H) (σ : H ⟶ K') :
    whiskerLeft F (τ ≫ σ) = whiskerLeft F τ ≫ whiskerLeft F σ :=
  ext_toPrelax (PrelaxTightTrans.whiskerLeft_comp _ _ _)

@[simp]
theorem id_whiskerRight (F : LaxDoubleFunctor D E) (H : LaxDoubleFunctor E K) :
    whiskerRight (𝟙 F) H = 𝟙 (F.comp H) :=
  ext_toPrelax (PrelaxTightTrans.id_whiskerRight _ _)

@[simp]
theorem comp_whiskerRight {F G H : LaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H)
    (L : LaxDoubleFunctor E K) :
    whiskerRight (τ ≫ σ) L = whiskerRight τ L ≫ whiskerRight σ L :=
  ext_toPrelax (PrelaxTightTrans.comp_whiskerRight _ _ _)

/-- Interchange between left and right whiskering of lax tight transformations. -/
theorem whisker_exchange {F G : LaxDoubleFunctor D E} {H K' : LaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    whiskerRight τ H ≫ whiskerLeft G σ = whiskerLeft F σ ≫ whiskerRight τ K' :=
  ext_toPrelax (PrelaxTightTrans.whisker_exchange _ _)

theorem hcomp_id (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K) :
    hcomp (𝟙 F) (𝟙 G) = 𝟙 (F.comp G) := by
  simp [hcomp_def]

@[simp]
theorem hcomp_id_left {F G : LaxDoubleFunctor D E} (H : LaxDoubleFunctor E K)
    (τ : F ⟶ G) :
    hcomp τ (𝟙 H) = whiskerRight τ H := by
  simp [hcomp_def]

@[simp]
theorem hcomp_id_right (F : LaxDoubleFunctor D E) {G H : LaxDoubleFunctor E K}
    (σ : G ⟶ H) :
    hcomp (𝟙 F) σ = whiskerLeft F σ := by
  simp [hcomp_def]

/-- The interchange law for horizontal and vertical composition of lax tight transformations. -/
theorem hcomp_comp {F₁ F₂ F₃ : LaxDoubleFunctor D E} {G₁ G₂ G₃ : LaxDoubleFunctor E K}
    (τ₁ : F₁ ⟶ F₂) (τ₂ : F₂ ⟶ F₃) (σ₁ : G₁ ⟶ G₂) (σ₂ : G₂ ⟶ G₃) :
    hcomp (τ₁ ≫ τ₂) (σ₁ ≫ σ₂) = hcomp τ₁ σ₁ ≫ hcomp τ₂ σ₂ :=
  ext_toPrelax (PrelaxTightTrans.hcomp_comp _ _ _ _)

theorem whiskerLeft_id_comp {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerLeft (LaxDoubleFunctor.id D) τ ≫ eqToHom (LaxDoubleFunctor.id_comp G) =
      eqToHom (LaxDoubleFunctor.id_comp F) ≫ τ := by
  refine ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a (τ.app a) HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a (τ.app a) HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

theorem whiskerRight_comp_id {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerRight τ (LaxDoubleFunctor.id E) ≫ eqToHom (LaxDoubleFunctor.comp_id G) =
      eqToHom (LaxDoubleFunctor.comp_id F) ≫ τ := by
  refine ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a _ HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a _ HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

theorem whiskerRight_comp_assoc {F G : LaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : LaxDoubleFunctor E K) (L : LaxDoubleFunctor K L) :
    whiskerRight (whiskerRight τ H) L ≫ eqToHom (LaxDoubleFunctor.comp_assoc G H L) =
      eqToHom (LaxDoubleFunctor.comp_assoc F H L) ≫ whiskerRight τ (H.comp L) := by
  refine ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a _ HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a _ HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

theorem whisker_assoc (F : LaxDoubleFunctor D E) {G H : LaxDoubleFunctor E K}
    (τ : G ⟶ H) (L : LaxDoubleFunctor K L) :
    whiskerRight (whiskerLeft F τ) L ≫ eqToHom (LaxDoubleFunctor.comp_assoc F H L) =
      eqToHom (LaxDoubleFunctor.comp_assoc F G L) ≫ whiskerLeft F (whiskerRight τ L) := by
  refine ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a _ HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a _ HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

theorem whiskerLeft_comp_assoc (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {H K' : LaxDoubleFunctor K L} (τ : H ⟶ K') :
    whiskerLeft (F.comp G) τ ≫ eqToHom (LaxDoubleFunctor.comp_assoc F G K') =
      eqToHom (LaxDoubleFunctor.comp_assoc F G H) ≫ whiskerLeft F (whiskerLeft G τ) := by
  refine ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a _ HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a _ HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

/-! ### Isomorphisms -/

/-- Construct the inverse lax tight transformation from invertible tight and loose components. -/
-- Exposed so `toPrelaxTightTrans` reduces definitionally in `isoOfComponents`.
@[expose] noncomputable def invOfComponents {F G : LaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    G ⟶ F where
  __ := PrelaxTightTrans.invOfComponents τ.toPrelaxTightTrans
  mapUnit_compat a := by
    have h := invCell_naturality (unitCell (τ.app a)) (τ.appLoose (looseId a))
      (F.mapUnit a) (G.mapUnit a) (τ.mapUnit_compat a)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
    rw [invCell_unitCell] at h
    exact h
  mapComp_compat m n := by
    have h := invCell_naturality
      (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n)) (τ.appLoose (m ⊙ n))
      (F.mapComp m n) (G.mapComp m n) (τ.mapComp_compat m n)
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
    rw [invCell_hcomp] at h
    exact h

@[simp]
theorem invOfComponents_toPrelaxTightTrans {F G : LaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    (invOfComponents τ).toPrelaxTightTrans =
      PrelaxTightTrans.invOfComponents τ.toPrelaxTightTrans :=
  (rfl)

/-- Construct an isomorphism of lax double functors from a lax tight transformation whose tight
and loose components are invertible. -/
noncomputable def isoOfComponents {F G : LaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    F ≅ G where
  hom := τ
  inv := invOfComponents τ
  hom_inv_id := ext_toPrelax (by
    simpa only [comp_toPrelaxTightTrans, invOfComponents_toPrelaxTightTrans, id_toPrelaxTightTrans,
      PrelaxTightTrans.isoOfComponents_hom, PrelaxTightTrans.isoOfComponents_inv]
      using (PrelaxTightTrans.isoOfComponents τ.toPrelaxTightTrans).hom_inv_id)
  inv_hom_id := ext_toPrelax (by
    simpa only [comp_toPrelaxTightTrans, invOfComponents_toPrelaxTightTrans, id_toPrelaxTightTrans,
      PrelaxTightTrans.isoOfComponents_hom, PrelaxTightTrans.isoOfComponents_inv]
      using (PrelaxTightTrans.isoOfComponents τ.toPrelaxTightTrans).inv_hom_id)

@[simp]
theorem isoOfComponents_hom {F G : LaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    (isoOfComponents τ).hom = τ :=
  (rfl)

@[simp]
theorem isoOfComponents_inv {F G : LaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    (isoOfComponents τ).inv = invOfComponents τ :=
  (rfl)

/-- A lax tight transformation whose tight and loose components are invertible is an
isomorphism. -/
theorem isIso_of_components {F G : LaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    IsIso τ :=
  (isoOfComponents τ).isIso_hom

instance isIso_toPrelaxTightTrans {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    @IsIso (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans :=
  ⟨⟨(inv τ).toPrelaxTightTrans, congrArg toPrelaxTightTrans (IsIso.hom_inv_id τ),
    congrArg toPrelaxTightTrans (IsIso.inv_hom_id τ)⟩⟩

@[simp]
theorem inv_toPrelaxTightTrans {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    (inv τ).toPrelaxTightTrans =
      @CategoryTheory.inv (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans
        (isIso_toPrelaxTightTrans τ) := by
  let : @IsIso (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans :=
    isIso_toPrelaxTightTrans τ
  have h : @CategoryStruct.comp (PrelaxDoubleFunctor D E) _ _ _ _
      τ.toPrelaxTightTrans (inv τ).toPrelaxTightTrans =
      @CategoryStruct.id (PrelaxDoubleFunctor D E) _ F.toPrelaxDoubleFunctor :=
    congrArg toPrelaxTightTrans (IsIso.hom_inv_id τ)
  exact (@IsIso.inv_eq_of_hom_inv_id (PrelaxDoubleFunctor D E) _ _ _
    τ.toPrelaxTightTrans (isIso_toPrelaxTightTrans τ) _ h).symm

/-- A lax tight transformation is an isomorphism iff its underlying prelax tight transformation
is an isomorphism. -/
theorem isIso_iff_toPrelax {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ ↔ @IsIso (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans := by
  refine ⟨fun _ => inferInstance, fun h => ?_⟩
  let := h
  have : ∀ a : D, IsIso (τ.app a) := fun a =>
    PrelaxTightTrans.isIso_app τ.toPrelaxTightTrans a
  have : ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m) := fun m =>
    PrelaxTightTrans.isIsoCell_appLoose τ.toPrelaxTightTrans m
  exact isIso_of_components τ

/-- A lax tight transformation is an isomorphism iff every tight component is an isomorphism and
every loose component cell is invertible. -/
theorem isIso_iff {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ ↔ ∃ (_ : ∀ a : D, IsIso (τ.app a)),
      ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m) :=
  (isIso_iff_toPrelax τ).trans (PrelaxTightTrans.isIso_iff τ.toPrelaxTightTrans)

end

end LaxTightTrans

end TauCeti
