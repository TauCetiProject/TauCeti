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

The module furnishes `LaxDoubleFunctor D E` with a category structure, whiskering and horizontal
composition satisfying interchange and strict 2-category coherence, a faithful forgetful functor
`LaxTightTrans.forgetToPrelax` to prelax double functors, and componentwise isomorphism criteria.

## Main declarations

* `TauCeti.LaxTightTrans`: lax tight transformations, extensionality (`ext`, `ext_toPrelax`),
  and the category structure on `LaxDoubleFunctor D E`.
* `TauCeti.LaxTightTrans.whiskerLeft`, `TauCeti.LaxTightTrans.whiskerRight`, and
  `TauCeti.LaxTightTrans.hcomp`: whiskering and horizontal composition satisfying interchange
  (`hcomp_comp`) and strict 2-categorical coherence laws.
* `TauCeti.LaxTightTrans.forgetToPrelax`: the faithful forgetful functor to
  `PrelaxDoubleFunctor D E`.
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
    rw [← PseudoDoubleCategory.unitCell_comp (τ.app a) (σ.app a) rfl]
    exact PseudoDoubleCategory.vcomp_vcomp_eq_vcomp_vcomp
      (τ.mapUnit_compat a) (σ.mapUnit_compat a)
  mapComp_compat m n := by
    dsimp only [PrelaxTightTrans.comp, NatTrans.vcomp]
    rw [PseudoDoubleCategory.interchange _ _ _ _ rfl rfl rfl]
    exact PseudoDoubleCategory.vcomp_vcomp_eq_vcomp_vcomp
      (τ.mapComp_compat m n) (σ.mapComp_compat m n)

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
def whiskerLeft (F : LaxDoubleFunctor D E) {G H : LaxDoubleFunctor E K}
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
def whiskerRight {F G : LaxDoubleFunctor D E} (τ : F ⟶ G)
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
def hcomp {F G : LaxDoubleFunctor D E} {H K' : LaxDoubleFunctor E K}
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

@[simp]
theorem hcomp_id {F G : LaxDoubleFunctor D E} (H : LaxDoubleFunctor E K)
    (τ : F ⟶ G) :
    hcomp τ (𝟙 H) = whiskerRight τ H := by
  simp [hcomp_def]

@[simp]
theorem id_hcomp (F : LaxDoubleFunctor D E) {G H : LaxDoubleFunctor E K}
    (σ : G ⟶ H) :
    hcomp (𝟙 F) σ = whiskerLeft F σ := by
  simp [hcomp_def]

/-- The interchange law for horizontal and vertical composition of lax tight transformations. -/
theorem hcomp_comp {F₁ F₂ F₃ : LaxDoubleFunctor D E} {G₁ G₂ G₃ : LaxDoubleFunctor E K}
    (τ₁ : F₁ ⟶ F₂) (τ₂ : F₂ ⟶ F₃) (σ₁ : G₁ ⟶ G₂) (σ₂ : G₂ ⟶ G₃) :
    hcomp (τ₁ ≫ τ₂) (σ₁ ≫ σ₂) = hcomp τ₁ σ₁ ≫ hcomp τ₂ σ₂ :=
  ext_toPrelax (PrelaxTightTrans.hcomp_comp _ _ _ _)

/-- Left unitor coherence for left whiskering by `LaxDoubleFunctor.id D`, transporting along
`LaxDoubleFunctor.id_comp`. -/
theorem whiskerLeft_id_comp {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerLeft (LaxDoubleFunctor.id D) τ ≫ eqToHom (LaxDoubleFunctor.id_comp G) =
      eqToHom (LaxDoubleFunctor.id_comp F) ≫ τ := by
  apply ext_toPrelax
  simp only [comp_toPrelaxTightTrans, whiskerLeft_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.whiskerLeft_id_comp τ.toPrelaxTightTrans

/-- Right unitor coherence for right whiskering by `LaxDoubleFunctor.id E`, transporting along
`LaxDoubleFunctor.comp_id`. -/
theorem whiskerRight_comp_id {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerRight τ (LaxDoubleFunctor.id E) ≫ eqToHom (LaxDoubleFunctor.comp_id G) =
      eqToHom (LaxDoubleFunctor.comp_id F) ≫ τ := by
  apply ext_toPrelax
  simp only [comp_toPrelaxTightTrans, whiskerRight_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.whiskerRight_comp_id τ.toPrelaxTightTrans

/-- Associativity coherence for iterated right whiskering, transporting along
`LaxDoubleFunctor.comp_assoc`. -/
theorem whiskerRight_comp_assoc {F G : LaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : LaxDoubleFunctor E K) (L : LaxDoubleFunctor K L) :
    whiskerRight (whiskerRight τ H) L ≫ eqToHom (LaxDoubleFunctor.comp_assoc G H L) =
      eqToHom (LaxDoubleFunctor.comp_assoc F H L) ≫ whiskerRight τ (H.comp L) := by
  apply ext_toPrelax
  simp only [comp_toPrelaxTightTrans, whiskerRight_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.whiskerRight_comp_assoc τ.toPrelaxTightTrans _ _

/-- Associativity coherence intertwining left and right whiskering, transporting along
`LaxDoubleFunctor.comp_assoc`. -/
theorem whisker_assoc (F : LaxDoubleFunctor D E) {G H : LaxDoubleFunctor E K}
    (τ : G ⟶ H) (L : LaxDoubleFunctor K L) :
    whiskerRight (whiskerLeft F τ) L ≫ eqToHom (LaxDoubleFunctor.comp_assoc F H L) =
      eqToHom (LaxDoubleFunctor.comp_assoc F G L) ≫ whiskerLeft F (whiskerRight τ L) := by
  apply ext_toPrelax
  simp only [comp_toPrelaxTightTrans, whiskerLeft_toPrelaxTightTrans,
    whiskerRight_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.whisker_assoc _ τ.toPrelaxTightTrans _

/-- Associativity coherence for iterated left whiskering, transporting along
`LaxDoubleFunctor.comp_assoc`. -/
theorem whiskerLeft_comp_assoc (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {H K' : LaxDoubleFunctor K L} (τ : H ⟶ K') :
    whiskerLeft (F.comp G) τ ≫ eqToHom (LaxDoubleFunctor.comp_assoc F G K') =
      eqToHom (LaxDoubleFunctor.comp_assoc F G H) ≫ whiskerLeft F (whiskerLeft G τ) := by
  apply ext_toPrelax
  simp only [comp_toPrelaxTightTrans, whiskerLeft_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.whiskerLeft_comp_assoc _ _ τ.toPrelaxTightTrans

/-- Associativity coherence for horizontal composition of lax tight transformations,
transporting along `LaxDoubleFunctor.comp_assoc`. -/
theorem hcomp_assoc {F₁ F₂ : LaxDoubleFunctor D E} {G₁ G₂ : LaxDoubleFunctor E K}
    {H₁ H₂ : LaxDoubleFunctor K L} (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) (ρ : H₁ ⟶ H₂) :
    hcomp (hcomp τ σ) ρ ≫ eqToHom (LaxDoubleFunctor.comp_assoc F₂ G₂ H₂) =
      eqToHom (LaxDoubleFunctor.comp_assoc F₁ G₁ H₁) ≫ hcomp τ (hcomp σ ρ) := by
  apply ext_toPrelax
  simp only [comp_toPrelaxTightTrans, hcomp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.hcomp_assoc τ.toPrelaxTightTrans σ.toPrelaxTightTrans
    ρ.toPrelaxTightTrans

/-! ### Isomorphisms -/

/-- Construct the inverse lax tight transformation from invertible tight and loose components. -/
noncomputable def invOfComponents {F G : LaxDoubleFunctor D E} (τ : F ⟶ G)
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

variable (D E) in
/-- The forgetful functor from lax double functors and lax tight transformations to prelax double
functors and prelax tight transformations. -/
@[expose] def forgetToPrelax :
    LaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E where
  obj F := F.toPrelaxDoubleFunctor
  map τ := τ.toPrelaxTightTrans
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem forgetToPrelax_obj (F : LaxDoubleFunctor D E) :
    (forgetToPrelax D E).obj F = F.toPrelaxDoubleFunctor :=
  (rfl)

@[simp]
theorem forgetToPrelax_map {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) :
    (forgetToPrelax D E).map τ = τ.toPrelaxTightTrans :=
  (rfl)

instance : (forgetToPrelax D E).Faithful :=
  ⟨fun h => ext_toPrelax h⟩

instance isIso_toPrelaxTightTrans {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    @IsIso (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans :=
  (forgetToPrelax D E).map_isIso τ

@[simp]
theorem inv_toPrelaxTightTrans {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    (inv τ).toPrelaxTightTrans =
      @CategoryTheory.inv (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans
        (isIso_toPrelaxTightTrans τ) :=
  (forgetToPrelax D E).map_inv τ

/-- A lax tight transformation is an isomorphism iff its underlying prelax tight transformation
is an isomorphism. -/
theorem isIso_toPrelaxTightTrans_iff {F G : LaxDoubleFunctor D E} (τ : F ⟶ G) :
    @IsIso (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans ↔ IsIso τ := by
  refine ⟨fun h => ?_, fun _ => inferInstance⟩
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
  (isIso_toPrelaxTightTrans_iff τ).symm.trans (PrelaxTightTrans.isIso_iff τ.toPrelaxTightTrans)

private theorem vcomp_compat_iff_looseArrow_hom {E : Type u₂} [Category.{v₂} E]
    [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    {a b c d : E} {m : Loose a b} {p : Loose a b} {n : Loose c d} {n' : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d}
    {X₁ X₂ X₃ Y₁ : LooseArrow.{u₂, v₂, w₂, x₂} E}
    (hx₁ : X₁ = ⟨a, b, m⟩) (hx₂ : X₂ = ⟨c, d, n'⟩) (hx₃ : X₃ = ⟨a, b, m⟩) (hy₁ : Y₁ = ⟨c, d, n'⟩)
    {α₁ : Globular m p} {α₂ : Cell p n' f g}
    {β₁ : Cell m n f g} {β₂ : Globular n n'}
    {φ₁ : X₁ ⟶ (⟨a, b, p⟩ : LooseArrow.{u₂, v₂, w₂, x₂} E)}
    {φ₂ : (⟨a, b, p⟩ : LooseArrow.{u₂, v₂, w₂, x₂} E) ⟶ X₂}
    {ψ₁ : X₃ ⟶ (⟨c, d, n⟩ : LooseArrow.{u₂, v₂, w₂, x₂} E)}
    {ψ₂ : (⟨c, d, n⟩ : LooseArrow.{u₂, v₂, w₂, x₂} E) ⟶ Y₁}
    (hφ₁ : φ₁ ≍ (⟨𝟙 a, 𝟙 b, α₁⟩ : (⟨a, b, m⟩ : LooseArrow E) ⟶ ⟨a, b, p⟩))
    (hφ₂ : φ₂ ≍ (⟨f, g, α₂⟩ : (⟨a, b, p⟩ : LooseArrow E) ⟶ ⟨c, d, n'⟩))
    (hψ₁ : ψ₁ ≍ (⟨f, g, β₁⟩ : (⟨a, b, m⟩ : LooseArrow E) ⟶ ⟨c, d, n⟩))
    (hψ₂ : ψ₂ ≍ (⟨𝟙 c, 𝟙 d, β₂⟩ : (⟨c, d, n⟩ : LooseArrow E) ⟶ ⟨c, d, n'⟩)) :
    vcomp α₁ α₂ (Category.id_comp f) (Category.id_comp g) =
        vcomp β₁ β₂ (Category.comp_id f) (Category.comp_id g) ↔
      HEq (φ₁ ≫ φ₂) (ψ₁ ≫ ψ₂) := by
  subst hx₁ hx₂ hx₃ hy₁
  obtain rfl := eq_of_heq hφ₁
  obtain rfl := eq_of_heq hφ₂
  obtain rfl := eq_of_heq hψ₁
  obtain rfl := eq_of_heq hψ₂
  rw [heq_iff_eq]
  constructor
  · intro h
    refine LooseArrow.Hom.ext' ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
    exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (Category.id_comp _)
      (Category.id_comp _)).trans ((heq_of_eq h).trans (PseudoDoubleCategory.vcomp_heq_vcomp
        _ _ (Category.comp_id _) (Category.comp_id _) rfl rfl))
  · intro h
    have hc := congr_arg_heq (fun φ : (⟨a, b, m⟩ : LooseArrow E) ⟶ ⟨c, d, n'⟩ => φ.cell) h
    exact eq_of_heq ((PseudoDoubleCategory.vcomp_heq_vcomp _ _ (Category.id_comp _)
      (Category.id_comp _) rfl rfl).trans (hc.trans (PseudoDoubleCategory.vcomp_heq_vcomp
        _ _ rfl rfl (Category.comp_id _) (Category.comp_id _))))

/-- Unit compatibility of a prelax tight transformation between lax double functors expressed
as a morphism equation in `LooseArrow E`. -/
theorem mapUnit_compat_iff_looseArrow {F G : LaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor) (a : D) :
    vcomp (F.mapUnit a) (τ.appLoose (looseId a)) (Category.id_comp _) (Category.id_comp _) =
        vcomp (unitCell (τ.app a)) (G.mapUnit a) (Category.comp_id _) (Category.comp_id _) ↔
      F.mapUnitNatTrans.app a ≫
          τ.toLooseArrowNatTrans.app ((PseudoDoubleCategory.unit D).obj a) =
        (PseudoDoubleCategory.unit E).map (τ.app a) ≫ G.mapUnitNatTrans.app a := by
  have h := vcomp_compat_iff_looseArrow_hom (E := E) rfl rfl rfl rfl
    (φ₁ := F.mapUnitNatTrans.app a)
    (φ₂ := τ.toLooseArrowNatTrans.app ((PseudoDoubleCategory.unit D).obj a))
    (ψ₁ := (PseudoDoubleCategory.unit E).map (τ.app a))
    (ψ₂ := G.mapUnitNatTrans.app a)
    (heq_of_eq (LaxDoubleFunctor.mapUnitNatTrans_app F a))
    (heq_of_eq (PrelaxTightTrans.toLooseArrowNatTrans_app τ ((PseudoDoubleCategory.unit D).obj a)))
    (heq_of_eq rfl)
    (heq_of_eq (LaxDoubleFunctor.mapUnitNatTrans_app G a))
  exact h.trans heq_iff_eq

/-- Composition compatibility of a prelax tight transformation between lax double functors
expressed as a morphism equation in `LooseArrow E`. -/
theorem mapComp_compat_iff_looseArrow {F G : LaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    vcomp (F.mapComp m n) (τ.appLoose (m ⊙ n)) (Category.id_comp _) (Category.id_comp _) =
        vcomp (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n)) (G.mapComp m n)
          (Category.comp_id _) (Category.comp_id _) ↔
      F.mapCompNatTrans.app ⟨a, b, c, m, n⟩ ≫
          τ.toLooseArrowNatTrans.app ((PseudoDoubleCategory.hcompFunctor D).obj ⟨a, b, c, m, n⟩) =
        (PseudoDoubleCategory.hcompFunctor E).map
            (τ.toComposablePairNatTrans.app ⟨a, b, c, m, n⟩) ≫
          G.mapCompNatTrans.app ⟨a, b, c, m, n⟩ := by
  have h := vcomp_compat_iff_looseArrow_hom (E := E) rfl rfl rfl rfl
    (φ₁ := F.mapCompNatTrans.app ⟨a, b, c, m, n⟩)
    (φ₂ := τ.toLooseArrowNatTrans.app ((PseudoDoubleCategory.hcompFunctor D).obj ⟨a, b, c, m, n⟩))
    (ψ₁ := (PseudoDoubleCategory.hcompFunctor E).map
      (τ.toComposablePairNatTrans.app ⟨a, b, c, m, n⟩))
    (ψ₂ := G.mapCompNatTrans.app ⟨a, b, c, m, n⟩)
    (heq_of_eq (LaxDoubleFunctor.mapCompNatTrans_app F ⟨a, b, c, m, n⟩))
    (heq_of_eq (PrelaxTightTrans.toLooseArrowNatTrans_app τ
      ((PseudoDoubleCategory.hcompFunctor D).obj ⟨a, b, c, m, n⟩)))
    (heq_of_eq (by
      simp only [PrelaxTightTrans.toComposablePairNatTrans_app,
        PseudoDoubleCategory.hcompFunctor_map]; rfl))
    (heq_of_eq (LaxDoubleFunctor.mapCompNatTrans_app G ⟨a, b, c, m, n⟩))
  exact h.trans heq_iff_eq

end

end LaxTightTrans

end TauCeti
