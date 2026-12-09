/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Prelax

/-!
# Oplax tight transformations

An oplax tight transformation `τ : OplaxTightTrans F G` between oplax double functors
`F G : OplaxDoubleFunctor D E` is a prelax tight transformation between their underlying prelax
double functors that commutes with the unit and composition comparison cells `mapUnit` and
`mapComp`.

## Main declarations

* `TauCeti.OplaxTightTrans`: oplax tight transformations, extensionality (`ext`, `ext_toPrelax`),
  and the category structure on `OplaxDoubleFunctor D E`.
* `TauCeti.OplaxTightTrans.whiskerLeft`, `TauCeti.OplaxTightTrans.whiskerRight`, and
  `TauCeti.OplaxTightTrans.hcomp`: whiskering and horizontal composition satisfying interchange
  (`hcomp_comp`) and strict 2-categorical coherence laws.
* `TauCeti.OplaxTightTrans.isIso_iff` and `TauCeti.OplaxTightTrans.isoOfComponents`: an oplax tight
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

/-! ### Oplax tight transformations -/

/-- A tight transformation between oplax double functors: a prelax tight transformation compatible
with the unit and composition comparison cells `mapUnit` and `mapComp`. -/
structure OplaxTightTrans
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F G : OplaxDoubleFunctor D E)
    extends PrelaxTightTrans F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor where
  /-- Compatibility with unit comparison cells. -/
  mapUnit_compat : ∀ a : D,
    vcomp (appLoose (looseId a)) (G.mapUnit a) (Category.comp_id _) (Category.comp_id _) =
      vcomp (F.mapUnit a) (unitCell (app a)) (Category.id_comp _) (Category.id_comp _)
  /-- Compatibility with composition comparison cells. -/
  mapComp_compat : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
    vcomp (appLoose (m ⊙ n)) (G.mapComp m n) (Category.comp_id _) (Category.comp_id _) =
      vcomp (F.mapComp m n) (hcomp (appLoose m) (appLoose n))
        (Category.id_comp _) (Category.id_comp _)

namespace OplaxTightTrans

attribute [simp] mapUnit_compat mapComp_compat

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-- Two oplax tight transformations are equal when their underlying prelax tight transformations
agree. -/
theorem ext_toPrelax {F G : OplaxDoubleFunctor D E} {τ σ : OplaxTightTrans F G}
    (h : τ.toPrelaxTightTrans = σ.toPrelaxTightTrans) : τ = σ := by
  cases τ with | mk τp _ _ =>
  cases σ with | mk σp _ _ =>
  dsimp only at h
  subst h
  rfl

/-- Two oplax tight transformations are equal when their tight components are equal and their loose
component cells agree after frame transport. -/
@[ext (iff := false)]
theorem ext {F G : OplaxDoubleFunctor D E} {τ σ : OplaxTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b), (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  ext_toPrelax (PrelaxTightTrans.ext happ hloose)

variable (F : OplaxDoubleFunctor D E) in
/-- The identity oplax tight transformation on an oplax double functor. -/
-- Exposed so `toPrelaxTightTrans` reduces definitionally.
@[expose] def id : OplaxTightTrans F F where
  __ := PrelaxTightTrans.id F.toPrelaxDoubleFunctor
  mapUnit_compat a := by
    dsimp only [PrelaxTightTrans.id, NatTrans.id]
    simp
  mapComp_compat m n := by
    dsimp only [PrelaxTightTrans.id, NatTrans.id]
    simp [PseudoDoubleCategory.hcomp_cellId]

/-- Vertical composition of oplax tight transformations. -/
-- Exposed so `toPrelaxTightTrans` reduces definitionally.
@[expose] def comp {F G H : OplaxDoubleFunctor D E}
    (τ : OplaxTightTrans F G) (σ : OplaxTightTrans G H) : OplaxTightTrans F H where
  __ := PrelaxTightTrans.comp τ.toPrelaxTightTrans σ.toPrelaxTightTrans
  mapUnit_compat a := by
    dsimp only [PrelaxTightTrans.comp, NatTrans.vcomp]
    calc
      vcomp (vcomp (τ.appLoose _) (σ.appLoose _) rfl rfl) (H.mapUnit a)
          (Category.comp_id _) (Category.comp_id _)
          = vcomp (τ.appLoose _)
              (vcomp (σ.appLoose _) (H.mapUnit a) (Category.comp_id _) (Category.comp_id _))
              rfl rfl :=
        PseudoDoubleCategory.vcomp_assoc (τ.appLoose _) (σ.appLoose _) (H.mapUnit a)
          rfl rfl (Category.comp_id _) (Category.comp_id _)
          (Category.comp_id _) (Category.comp_id _) rfl rfl
      _ = vcomp (τ.appLoose _)
              (vcomp (G.mapUnit a) (unitCell (σ.app a))
                (Category.id_comp _) (Category.id_comp _)) rfl rfl := by
        rw [σ.mapUnit_compat a]
      _ = vcomp (vcomp (τ.appLoose _) (G.mapUnit a)
              (Category.comp_id _) (Category.comp_id _)) (unitCell (σ.app a)) rfl rfl :=
        (PseudoDoubleCategory.vcomp_assoc (τ.appLoose _) (G.mapUnit a) (unitCell (σ.app a))
          (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
          rfl rfl rfl rfl).symm
      _ = vcomp (vcomp (F.mapUnit a) (unitCell (τ.app a))
              (Category.id_comp _) (Category.id_comp _)) (unitCell (σ.app a)) rfl rfl := by
        rw [τ.mapUnit_compat a]
      _ = vcomp (F.mapUnit a) (vcomp (unitCell (τ.app a)) (unitCell (σ.app a)) rfl rfl)
              (Category.id_comp _) (Category.id_comp _) :=
        PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (unitCell (τ.app a)) (unitCell (σ.app a))
          (Category.id_comp _) (Category.id_comp _) rfl rfl
          rfl rfl (Category.id_comp _) (Category.id_comp _)
      _ = vcomp (F.mapUnit a) (unitCell (τ.app a ≫ σ.app a))
              (Category.id_comp _) (Category.id_comp _) := by
        rw [PseudoDoubleCategory.unitCell_comp (τ.app a) (σ.app a) rfl]
  mapComp_compat m n := by
    dsimp only [PrelaxTightTrans.comp, NatTrans.vcomp]
    calc
      vcomp (vcomp (τ.appLoose _) (σ.appLoose _) rfl rfl) (H.mapComp m n)
          (Category.comp_id _) (Category.comp_id _)
          = vcomp (τ.appLoose _)
              (vcomp (σ.appLoose _) (H.mapComp m n) (Category.comp_id _) (Category.comp_id _))
              rfl rfl :=
        PseudoDoubleCategory.vcomp_assoc (τ.appLoose _) (σ.appLoose _) (H.mapComp m n)
          rfl rfl (Category.comp_id _) (Category.comp_id _)
          (Category.comp_id _) (Category.comp_id _) rfl rfl
      _ = vcomp (τ.appLoose _)
              (vcomp (G.mapComp m n) (hcomp (σ.appLoose m) (σ.appLoose n))
                (Category.id_comp _) (Category.id_comp _)) rfl rfl := by
        rw [σ.mapComp_compat m n]
      _ = vcomp (vcomp (τ.appLoose _) (G.mapComp m n)
              (Category.comp_id _) (Category.comp_id _))
              (hcomp (σ.appLoose m) (σ.appLoose n)) rfl rfl :=
        (PseudoDoubleCategory.vcomp_assoc (τ.appLoose _) (G.mapComp m n)
          (hcomp (σ.appLoose m) (σ.appLoose n))
          (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
          rfl rfl rfl rfl).symm
      _ = vcomp (vcomp (F.mapComp m n) (hcomp (τ.appLoose m) (τ.appLoose n))
              (Category.id_comp _) (Category.id_comp _))
              (hcomp (σ.appLoose m) (σ.appLoose n)) rfl rfl := by
        rw [τ.mapComp_compat m n]
      _ = vcomp (F.mapComp m n)
              (vcomp (hcomp (τ.appLoose m) (τ.appLoose n))
                (hcomp (σ.appLoose m) (σ.appLoose n)) rfl rfl)
              (Category.id_comp _) (Category.id_comp _) :=
        PseudoDoubleCategory.vcomp_assoc (F.mapComp m n)
          (hcomp (τ.appLoose m) (τ.appLoose n)) (hcomp (σ.appLoose m) (σ.appLoose n))
          (Category.id_comp _) (Category.id_comp _) rfl rfl
          rfl rfl (Category.id_comp _) (Category.id_comp _)
      _ = vcomp (F.mapComp m n)
              (hcomp (vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl)
                (vcomp (τ.appLoose n) (σ.appLoose n) rfl rfl))
              (Category.id_comp _) (Category.id_comp _) := by
        rw [← PseudoDoubleCategory.interchange _ _ _ _ rfl rfl rfl]

/-- The category of oplax double functors and oplax tight transformations. -/
instance category :
    Category.{max u₁ w₁ v₂ x₂} (OplaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E) where
  Hom F G := OplaxTightTrans F G
  id F := OplaxTightTrans.id F
  comp τ σ := OplaxTightTrans.comp τ σ
  id_comp τ := ext_toPrelax (@Category.id_comp (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans)
  comp_id τ := ext_toPrelax (@Category.comp_id (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans)
  assoc τ σ ρ := ext_toPrelax (@Category.assoc (PrelaxDoubleFunctor D E) _ _ _ _ _
    τ.toPrelaxTightTrans σ.toPrelaxTightTrans ρ.toPrelaxTightTrans)

@[simp]
theorem id_toPrelaxTightTrans (F : OplaxDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toPrelaxTightTrans = 𝟙 F.toPrelaxDoubleFunctor :=
  (rfl)

@[simp]
theorem comp_toPrelaxTightTrans {F G H : OplaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toPrelaxTightTrans =
      @CategoryStruct.comp (PrelaxDoubleFunctor D E) _ _ _ _
        τ.toPrelaxTightTrans σ.toPrelaxTightTrans :=
  (rfl)

@[simp]
theorem eqToHom_toPrelaxTightTrans {F G : OplaxDoubleFunctor D E} (h : F = G) :
    (eqToHom h).toPrelaxTightTrans =
      eqToHom (congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor h) := by
  subst h
  rfl

/-! ### Whiskering and horizontal composition -/

/-- Left whiskering of an oplax tight transformation by an oplax double functor. -/
-- Exposed so `toPrelaxTightTrans` computes definitionally.
@[expose] def whiskerLeft (F : OplaxDoubleFunctor D E) {G H : OplaxDoubleFunctor E K}
    (τ : G ⟶ H) : F.comp G ⟶ F.comp H where
  __ := PrelaxTightTrans.whiskerLeft F.toPrelaxDoubleFunctor τ.toPrelaxTightTrans
  mapUnit_compat a := by
    rw [OplaxDoubleFunctor.comp_mapUnit, OplaxDoubleFunctor.comp_mapUnit]
    refine (Globular.vcomp_comp (τ.appLoose (F.mapLoose (looseId a)))
      (H.mapGlobular (F.mapUnit a)) (H.mapUnit (F.obj a))).trans (Eq.trans ?_
        (Globular.comp_vcomp (G.mapGlobular (F.mapUnit a)) (G.mapUnit (F.obj a))
          (unitCell (τ.app (F.obj a)))).symm)
    rw [← τ.naturality_globular (F.mapUnit a), Globular.vcomp_assoc, τ.mapUnit_compat (F.obj a)]
  mapComp_compat m n := by
    rw [OplaxDoubleFunctor.comp_mapComp, OplaxDoubleFunctor.comp_mapComp]
    refine (Globular.vcomp_comp (τ.appLoose (F.mapLoose (m ⊙ n)))
      (H.mapGlobular (F.mapComp m n)) (H.mapComp (F.mapLoose m) (F.mapLoose n))).trans
        (Eq.trans ?_ (Globular.comp_vcomp (G.mapGlobular (F.mapComp m n))
          (G.mapComp (F.mapLoose m) (F.mapLoose n))
          (PseudoDoubleCategoryStruct.hcomp (τ.appLoose (F.mapLoose m))
            (τ.appLoose (F.mapLoose n)))).symm)
    rw [← τ.naturality_globular (F.mapComp m n), Globular.vcomp_assoc,
      τ.mapComp_compat (F.mapLoose m) (F.mapLoose n)]

@[simp]
theorem whiskerLeft_toPrelaxTightTrans (F : OplaxDoubleFunctor D E) {G H : OplaxDoubleFunctor E K}
    (τ : G ⟶ H) :
    (whiskerLeft F τ).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerLeft F.toPrelaxDoubleFunctor τ.toPrelaxTightTrans :=
  (rfl)

/-- Right whiskering of an oplax tight transformation by an oplax double functor. -/
-- Exposed so `toPrelaxTightTrans` computes definitionally.
@[expose] def whiskerRight {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : OplaxDoubleFunctor E K) : F.comp H ⟶ G.comp H where
  __ := PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor
  mapUnit_compat a := by
    rw [OplaxDoubleFunctor.comp_mapUnit, OplaxDoubleFunctor.comp_mapUnit]
    refine (Globular.vcomp_comp (H.mapCell (τ.appLoose (looseId a)))
      (H.mapGlobular (G.mapUnit a)) (H.mapUnit (G.obj a))).trans (Eq.trans ?_
        (Globular.comp_vcomp (H.mapGlobular (F.mapUnit a)) (H.mapUnit (F.obj a))
          (unitCell (H.map (τ.app a)))).symm)
    rw [PrelaxDoubleFunctor.vcomp_mapGlobular, τ.mapUnit_compat a,
      ← PrelaxDoubleFunctor.mapGlobular_vcomp, Globular.vcomp_assoc,
      H.mapUnit_naturality (τ.app a)]
  mapComp_compat m n := by
    rw [OplaxDoubleFunctor.comp_mapComp, OplaxDoubleFunctor.comp_mapComp]
    refine (Globular.vcomp_comp (H.mapCell (τ.appLoose (m ⊙ n)))
      (H.mapGlobular (G.mapComp m n)) (H.mapComp (G.mapLoose m) (G.mapLoose n))).trans
        (Eq.trans ?_ (Globular.comp_vcomp (H.mapGlobular (F.mapComp m n))
          (H.mapComp (F.mapLoose m) (F.mapLoose n))
          (PseudoDoubleCategoryStruct.hcomp (H.mapCell (τ.appLoose m))
            (H.mapCell (τ.appLoose n)))).symm)
    rw [PrelaxDoubleFunctor.vcomp_mapGlobular, τ.mapComp_compat m n,
      ← PrelaxDoubleFunctor.mapGlobular_vcomp, Globular.vcomp_assoc,
      H.mapComp_naturality (τ.appLoose m) (τ.appLoose n)]

@[simp]
theorem whiskerRight_toPrelaxTightTrans {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : OplaxDoubleFunctor E K) :
    (whiskerRight τ H).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor :=
  (rfl)

/-- Horizontal composition of oplax tight transformations. -/
-- Exposed so `toPrelaxTightTrans` computes definitionally.
@[expose] def hcomp {F G : OplaxDoubleFunctor D E} {H K' : OplaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') : F.comp H ⟶ G.comp K' :=
  whiskerRight τ H ≫ whiskerLeft G σ

theorem hcomp_def {F G : OplaxDoubleFunctor D E} {H K' : OplaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    hcomp τ σ = whiskerRight τ H ≫ whiskerLeft G σ :=
  (rfl)

@[simp]
theorem hcomp_toPrelaxTightTrans {F G : OplaxDoubleFunctor D E} {H K' : OplaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    (hcomp τ σ).toPrelaxTightTrans =
      PrelaxTightTrans.hcomp τ.toPrelaxTightTrans σ.toPrelaxTightTrans :=
  (rfl)

@[simp]
theorem whiskerLeft_id (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K) :
    whiskerLeft F (𝟙 G) = 𝟙 (F.comp G) :=
  ext_toPrelax (PrelaxTightTrans.whiskerLeft_id _ _)

@[simp]
theorem whiskerLeft_comp (F : OplaxDoubleFunctor D E) {G H K' : OplaxDoubleFunctor E K}
    (τ : G ⟶ H) (σ : H ⟶ K') :
    whiskerLeft F (τ ≫ σ) = whiskerLeft F τ ≫ whiskerLeft F σ :=
  ext_toPrelax (PrelaxTightTrans.whiskerLeft_comp _ _ _)

@[simp]
theorem id_whiskerRight (F : OplaxDoubleFunctor D E) (H : OplaxDoubleFunctor E K) :
    whiskerRight (𝟙 F) H = 𝟙 (F.comp H) :=
  ext_toPrelax (PrelaxTightTrans.id_whiskerRight _ _)

@[simp]
theorem comp_whiskerRight {F G H : OplaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H)
    (L : OplaxDoubleFunctor E K) :
    whiskerRight (τ ≫ σ) L = whiskerRight τ L ≫ whiskerRight σ L :=
  ext_toPrelax (PrelaxTightTrans.comp_whiskerRight _ _ _)

/-- Interchange between left and right whiskering of oplax tight transformations. -/
theorem whisker_exchange {F G : OplaxDoubleFunctor D E} {H K' : OplaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    whiskerRight τ H ≫ whiskerLeft G σ = whiskerLeft F σ ≫ whiskerRight τ K' :=
  ext_toPrelax (PrelaxTightTrans.whisker_exchange _ _)

theorem hcomp_id (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K) :
    hcomp (𝟙 F) (𝟙 G) = 𝟙 (F.comp G) := by
  simp [hcomp_def]

@[simp]
theorem hcomp_id_left {F G : OplaxDoubleFunctor D E} (H : OplaxDoubleFunctor E K)
    (τ : F ⟶ G) :
    hcomp τ (𝟙 H) = whiskerRight τ H := by
  simp [hcomp_def]

@[simp]
theorem hcomp_id_right (F : OplaxDoubleFunctor D E) {G H : OplaxDoubleFunctor E K}
    (σ : G ⟶ H) :
    hcomp (𝟙 F) σ = whiskerLeft F σ := by
  simp [hcomp_def]

/-- The interchange law for horizontal and vertical composition of oplax tight transformations. -/
theorem hcomp_comp {F₁ F₂ F₃ : OplaxDoubleFunctor D E} {G₁ G₂ G₃ : OplaxDoubleFunctor E K}
    (τ₁ : F₁ ⟶ F₂) (τ₂ : F₂ ⟶ F₃) (σ₁ : G₁ ⟶ G₂) (σ₂ : G₂ ⟶ G₃) :
    hcomp (τ₁ ≫ τ₂) (σ₁ ≫ σ₂) = hcomp τ₁ σ₁ ≫ hcomp τ₂ σ₂ :=
  ext_toPrelax (PrelaxTightTrans.hcomp_comp _ _ _ _)

theorem whiskerLeft_id_comp {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerLeft (OplaxDoubleFunctor.id D) τ ≫ eqToHom (OplaxDoubleFunctor.id_comp G) =
      eqToHom (OplaxDoubleFunctor.id_comp F) ≫ τ := by
  refine ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a (τ.app a) HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a (τ.app a) HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

theorem whiskerRight_comp_id {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerRight τ (OplaxDoubleFunctor.id E) ≫ eqToHom (OplaxDoubleFunctor.comp_id G) =
      eqToHom (OplaxDoubleFunctor.comp_id F) ≫ τ := by
  refine ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a _ HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a _ HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

theorem whiskerRight_comp_assoc {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : OplaxDoubleFunctor E K) (L : OplaxDoubleFunctor K L) :
    whiskerRight (whiskerRight τ H) L ≫ eqToHom (OplaxDoubleFunctor.comp_assoc G H L) =
      eqToHom (OplaxDoubleFunctor.comp_assoc F H L) ≫ whiskerRight τ (H.comp L) := by
  refine ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a _ HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a _ HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

theorem whisker_assoc (F : OplaxDoubleFunctor D E) {G H : OplaxDoubleFunctor E K}
    (τ : G ⟶ H) (L : OplaxDoubleFunctor K L) :
    whiskerRight (whiskerLeft F τ) L ≫ eqToHom (OplaxDoubleFunctor.comp_assoc F H L) =
      eqToHom (OplaxDoubleFunctor.comp_assoc F G L) ≫ whiskerLeft F (whiskerRight τ L) := by
  refine ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a _ HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a _ HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

theorem whiskerLeft_comp_assoc (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    {H K' : OplaxDoubleFunctor K L} (τ : H ⟶ K') :
    whiskerLeft (F.comp G) τ ≫ eqToHom (OplaxDoubleFunctor.comp_assoc F G K') =
      eqToHom (OplaxDoubleFunctor.comp_assoc F G H) ≫ whiskerLeft F (whiskerLeft G τ) := by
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

/-- Construct the inverse oplax tight transformation from invertible tight and loose components. -/
-- Exposed so `toPrelaxTightTrans` reduces definitionally in `isoOfComponents`.
@[expose] noncomputable def invOfComponents {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    G ⟶ F where
  __ := PrelaxTightTrans.invOfComponents τ.toPrelaxTightTrans
  mapUnit_compat a := by
    have h := invCell_naturality (τ.appLoose (looseId a)) (unitCell (τ.app a))
      (F.mapUnit a) (G.mapUnit a) (τ.mapUnit_compat a).symm
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
    rw [invCell_unitCell] at h
    exact h.symm
  mapComp_compat m n := by
    have h := invCell_naturality (τ.appLoose (m ⊙ n))
      (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
      (F.mapComp m n) (G.mapComp m n) (τ.mapComp_compat m n).symm
      (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
    rw [invCell_hcomp] at h
    exact h.symm

@[simp]
theorem invOfComponents_toPrelaxTightTrans {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    (invOfComponents τ).toPrelaxTightTrans =
      PrelaxTightTrans.invOfComponents τ.toPrelaxTightTrans :=
  (rfl)

/-- Construct an isomorphism of oplax double functors from an oplax tight transformation whose tight
and loose components are invertible. -/
noncomputable def isoOfComponents {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G)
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
theorem isoOfComponents_hom {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    (isoOfComponents τ).hom = τ :=
  (rfl)

@[simp]
theorem isoOfComponents_inv {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    (isoOfComponents τ).inv = invOfComponents τ :=
  (rfl)

/-- An oplax tight transformation whose tight and loose components are invertible is an
isomorphism. -/
theorem isIso_of_components {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    IsIso τ :=
  (isoOfComponents τ).isIso_hom

instance isIso_toPrelaxTightTrans {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    @IsIso (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans :=
  ⟨⟨(inv τ).toPrelaxTightTrans, congrArg toPrelaxTightTrans (IsIso.hom_inv_id τ),
    congrArg toPrelaxTightTrans (IsIso.inv_hom_id τ)⟩⟩

@[simp]
theorem inv_toPrelaxTightTrans {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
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

/-- An oplax tight transformation is an isomorphism iff its underlying prelax tight transformation
is an isomorphism. -/
theorem isIso_iff_toPrelax {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ ↔ @IsIso (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans := by
  refine ⟨fun _ => inferInstance, fun h => ?_⟩
  let := h
  have : ∀ a : D, IsIso (τ.app a) := fun a =>
    PrelaxTightTrans.isIso_app τ.toPrelaxTightTrans a
  have : ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m) := fun m =>
    PrelaxTightTrans.isIsoCell_appLoose τ.toPrelaxTightTrans m
  exact isIso_of_components τ

/-- An oplax tight transformation is an isomorphism iff every tight component is an isomorphism and
every loose component cell is invertible. -/
theorem isIso_iff {F G : OplaxDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ ↔ ∃ (_ : ∀ a : D, IsIso (τ.app a)),
      ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m) :=
  (isIso_iff_toPrelax τ).trans (PrelaxTightTrans.isIso_iff τ.toPrelaxTightTrans)

end

end OplaxTightTrans

end TauCeti
