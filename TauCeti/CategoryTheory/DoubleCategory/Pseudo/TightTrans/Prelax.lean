/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prelax

/-!
# Prelax tight transformations

A prelax tight transformation `τ : PrelaxTightTrans F G` between prelax double functors
`F G : PrelaxDoubleFunctor D E` consists of a natural transformation of the underlying functors
on tight categories together with, for every loose arrow `m : Loose a b`, a cell
`τ.appLoose m : Cell (F.mapLoose m) (G.mapLoose m) (τ.app a) (τ.app b)` that is natural with
respect to arbitrary cells.

The module equips `PrelaxDoubleFunctor D E` with a category structure, whiskering and horizontal
composition satisfying strict 2-categorical coherence, and relates tight and loose-arrow
naturality via `PrelaxTightTrans.toLooseArrowNatTrans` and the projection functors
`toFunctorFunctor` and `mapLooseArrowFunctor`. This lets downstream code check invertibility
componentwise (`PrelaxTightTrans.isIso_iff`) or via the induced loose-arrow natural
transformation (`PrelaxTightTrans.isIso_toLooseArrowNatTrans_iff`).

## Main declarations

* `TauCeti.PrelaxTightTrans`: prelax tight transformations, extensionality (`ext`, `ext'`),
  globular naturality (`naturality_globular`), and the category structure on
  `PrelaxDoubleFunctor D E`.
* `TauCeti.PrelaxTightTrans.whiskerLeft`, `TauCeti.PrelaxTightTrans.whiskerRight`, and
  `TauCeti.PrelaxTightTrans.hcomp`: whiskering and horizontal composition of prelax tight
  transformations, satisfying interchange (`hcomp_comp`) and strict 2-categorical coherence laws.
* `TauCeti.PrelaxTightTrans.toLooseArrowNatTrans`, `TauCeti.PrelaxTightTrans.toFunctorFunctor`, and
  `TauCeti.PrelaxTightTrans.mapLooseArrowFunctor`: the induced natural transformation between
  `F.mapLooseArrow` and `G.mapLooseArrow` and the bundled tight and loose-arrow projection
  functors.
* `TauCeti.PrelaxTightTrans.toComposablePairNatTrans`,
  `TauCeti.PrelaxTightTrans.toComposableTripleNatTrans`,
  `TauCeti.PrelaxTightTrans.mapComposablePairFunctor`, and
  `TauCeti.PrelaxTightTrans.mapComposableTripleFunctor`: the induced natural transformations and
  projection functors on composable pairs and triples of loose arrows.
* `TauCeti.PrelaxTightTrans.isIso_iff` and `TauCeti.PrelaxTightTrans.isoOfComponents`: a prelax
  tight transformation is an isomorphism iff all tight components are isomorphisms and all loose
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

/-! ### Prelax tight transformations -/

/-- A prelax tight transformation between prelax double functors: a natural transformation on
tight categories equipped with component cells on loose arrows that are natural against all
cells. -/
structure PrelaxTightTrans
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F G : PrelaxDoubleFunctor D E) extends NatTrans F.toFunctor G.toFunctor where
  /-- Component cell on each loose arrow. -/
  appLoose : ∀ {a b : D} (m : Loose a b),
    Cell (F.mapLoose m) (G.mapLoose m) (app a) (app b)
  /-- Naturality against arbitrary cells. -/
  naturality_cell : ∀ {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g),
    vcomp (F.mapCell α) (appLoose n) (naturality f) (naturality g) =
      vcomp (appLoose m) (G.mapCell α) rfl rfl

namespace PrelaxTightTrans

attribute [simp] naturality_cell

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-- Two prelax tight transformations are equal when their tight components are equal and their
loose component cells are heterogeneously equal. -/
theorem ext' {F G : PrelaxDoubleFunctor D E} {τ σ : PrelaxTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b), HEq (τ.appLoose m) (σ.appLoose m)) :
    τ = σ := by
  cases τ with | mk τ₀ τl _ =>
  cases σ with | mk σ₀ σl _ =>
  have hnt : τ₀ = σ₀ := NatTrans.ext (funext happ)
  subst hnt
  have hl : @τl = @σl := by funext a b m; exact eq_of_heq (hloose m)
  subst hl
  rfl

/-- Two prelax tight transformations are equal when their tight components are equal and their
loose component cells agree after frame transport. -/
@[ext (iff := false)]
theorem ext {F G : PrelaxDoubleFunctor D E} {τ σ : PrelaxTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b), (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  ext' happ (fun m => (Cell.cast_eq_iff_heq (τ.appLoose m) (σ.appLoose m)
    (happ _) (happ _)).mp (hloose m))

/-- Naturality of a prelax tight transformation against globular cells. -/
theorem naturality_globular {F G : PrelaxDoubleFunctor D E} (τ : PrelaxTightTrans F G)
    {a b : D} {m n : Loose a b} (α : Globular m n) :
    vcomp (F.mapGlobular α) (τ.appLoose n) (Category.id_comp _) (Category.id_comp _) =
      vcomp (τ.appLoose m) (G.mapGlobular α) (Category.comp_id _) (Category.comp_id _) := by
  have h := congrArg (Cell.cast · (by rw [G.map_id, Category.comp_id])
    (by rw [G.map_id, Category.comp_id])) (τ.naturality_cell α)
  simpa only [PseudoDoubleCategory.cast_vcomp, PrelaxDoubleFunctor.mapGlobular_def,
    PseudoDoubleCategory.vcomp_cast_left, PseudoDoubleCategory.vcomp_cast_right] using h

variable (F : PrelaxDoubleFunctor D E) in
/-- The identity prelax tight transformation on a prelax double functor. -/
-- Exposed so `app`, `appLoose`, and `toNatTrans` reduce definitionally in downstream types.
@[expose] def id : PrelaxTightTrans F F where
  __ := NatTrans.id F.toFunctor
  appLoose m := cellId (F.mapLoose m)
  naturality_cell {a b c d m n f g} α := by
    dsimp only [NatTrans.id]
    exact (Cell.cast_inj (Category.id_comp (F.map f)) (Category.id_comp (F.map g))).mp <| by
      rw [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.cast_vcomp,
        PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]

/-- Vertical composition of prelax tight transformations. -/
-- Exposed so `app`, `appLoose`, and `toNatTrans` reduce definitionally in downstream types.
@[expose] def comp {F G H : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F G) (σ : PrelaxTightTrans G H) : PrelaxTightTrans F H where
  __ := NatTrans.vcomp τ.toNatTrans σ.toNatTrans
  appLoose m := vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl
  naturality_cell {a b c d m n f g} α := by
    dsimp only [NatTrans.vcomp]
    exact PseudoDoubleCategory.vcomp_vcomp_eq_vcomp_vcomp
      (τ.naturality_cell α) (σ.naturality_cell α)

/-- The category of prelax double functors and prelax tight transformations. -/
instance category :
    Category.{max u₁ w₁ v₂ x₂} (PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E) where
  Hom F G := PrelaxTightTrans F G
  id F := PrelaxTightTrans.id F
  comp τ σ := PrelaxTightTrans.comp τ σ
  id_comp τ := ext (fun a => Category.id_comp (τ.app a)) (fun m => by
    simp only [PrelaxTightTrans.comp, PrelaxTightTrans.id, PseudoDoubleCategory.cast_vcomp,
      PseudoDoubleCategory.id_vcomp])
  comp_id τ := ext (fun a => Category.comp_id (τ.app a)) (fun m => by
    simp only [PrelaxTightTrans.comp, PrelaxTightTrans.id, PseudoDoubleCategory.cast_vcomp,
      PseudoDoubleCategory.vcomp_id])
  assoc τ σ ρ := ext (fun a => Category.assoc (τ.app a) (σ.app a) (ρ.app a)) (fun m => by
    simp only [PrelaxTightTrans.comp, PseudoDoubleCategory.cast_vcomp]
    exact PseudoDoubleCategory.vcomp_assoc (τ.appLoose m) (σ.appLoose m) (ρ.appLoose m)
      rfl rfl rfl rfl _ _ rfl rfl)

@[simp]
theorem id_toNatTrans (F : PrelaxDoubleFunctor D E) :
    ((𝟙 F : F ⟶ F).toNatTrans : F.toFunctor ⟶ F.toFunctor) = 𝟙 F.toFunctor :=
  (rfl)

@[simp]
theorem id_appLoose (F : PrelaxDoubleFunctor D E) {a b : D} (m : Loose a b) :
    (𝟙 F : F ⟶ F).appLoose m = cellId (F.mapLoose m) :=
  (rfl)

@[simp]
theorem comp_toNatTrans {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    ((τ ≫ σ).toNatTrans : F.toFunctor ⟶ H.toFunctor) =
      @CategoryStruct.comp (D ⥤ E) _ F.toFunctor G.toFunctor H.toFunctor
        τ.toNatTrans σ.toNatTrans :=
  (rfl)

@[simp]
theorem comp_appLoose {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H)
    {a b : D} (m : Loose a b) :
    (τ ≫ σ).appLoose m = vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl :=
  (rfl)

@[simp]
theorem eqToHom_toNatTrans {F G : PrelaxDoubleFunctor D E} (h : F = G) :
    (eqToHom h).toNatTrans = eqToHom (congrArg PrelaxDoubleFunctor.toFunctor h) := by
  subst h
  rfl

theorem eqToHom_app {F G : PrelaxDoubleFunctor D E} (h : F = G) (a : D) :
    (eqToHom h).app a = eqToHom (congrArg (fun K => K.obj a) h) := by
  subst h
  rfl

theorem eqToHom_appLoose_heq {F G : PrelaxDoubleFunctor D E} (h : F = G)
    {a b : D} (m : Loose a b) :
    (eqToHom h).appLoose m ≍ cellId (F.mapLoose m) := by
  subst h
  rfl

/-- Two-sided `eqToHom` transport equivalence for prelax tight transformations from componentwise
heterogeneous equalities. -/
theorem comp_eqToHom_eq_eqToHom_comp {F F' G G' : PrelaxDoubleFunctor D E}
    (hF : F = F') (hG : G = G') {τ : F ⟶ G} {σ : F' ⟶ G'}
    (happ : ∀ a : D, HEq (τ.app a) (σ.app a))
    (hloose : ∀ {a b : D} (m : Loose a b), HEq (τ.appLoose m) (σ.appLoose m)) :
    τ ≫ eqToHom hG = eqToHom hF ≫ σ := by
  subst hF hG
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ext' (fun a => eq_of_heq (happ a)) hloose

/-- Two-sided `eqToHom` conjugation for prelax tight transformations from componentwise
heterogeneous equalities. -/
theorem eqToHom_comp_comp_eqToHom {F F' G G' : PrelaxDoubleFunctor D E}
    (hF : F = F') (hG : G' = G) {τ : F' ⟶ G'} {σ : F ⟶ G}
    (happ : ∀ a : D, HEq (τ.app a) (σ.app a))
    (hloose : ∀ {a b : D} (m : Loose a b), HEq (τ.appLoose m) (σ.appLoose m)) :
    eqToHom hF ≫ τ ≫ eqToHom hG = σ := by
  rw [comp_eqToHom_eq_eqToHom_comp hF.symm hG happ hloose, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-! ### Whiskering and horizontal composition -/

/-- Left whiskering of a prelax tight transformation by a prelax double functor. -/
-- Exposed so `toNatTrans` and `appLoose` compute definitionally.
@[expose] def whiskerLeft (F : PrelaxDoubleFunctor D E) {G H : PrelaxDoubleFunctor E K}
    (τ : G ⟶ H) : F.comp G ⟶ F.comp H where
  __ := Functor.whiskerLeft F.toFunctor τ.toNatTrans
  appLoose m := τ.appLoose (F.mapLoose m)
  naturality_cell α := τ.naturality_cell (F.mapCell α)

/-- Right whiskering of a prelax tight transformation by a prelax double functor. -/
-- Exposed so `toNatTrans` and `appLoose` compute definitionally.
@[expose] def whiskerRight {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : PrelaxDoubleFunctor E K) : F.comp H ⟶ G.comp H where
  __ := Functor.whiskerRight τ.toNatTrans H.toFunctor
  appLoose m := H.mapCell (τ.appLoose m)
  naturality_cell {a b c d m n f g} α := by
    dsimp only [PrelaxDoubleFunctor.comp, Functor.whiskerRight, Functor.comp]
    have h := congrArg (Cell.cast · (H.map_comp _ _) (H.map_comp _ _))
      (congrArg H.mapCell (τ.naturality_cell α))
    simpa only [PrelaxDoubleFunctor.mapCell_vcomp, PseudoDoubleCategory.cast_vcomp] using h

/-- Horizontal composition of prelax tight transformations. -/
-- Exposed so `toNatTrans` and `appLoose` compute definitionally via `whiskerRight` and
-- `whiskerLeft`.
@[expose] def hcomp {F G : PrelaxDoubleFunctor D E} {H K' : PrelaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') : F.comp H ⟶ G.comp K' :=
  whiskerRight τ H ≫ whiskerLeft G σ

@[simp]
theorem whiskerLeft_toNatTrans (F : PrelaxDoubleFunctor D E) {G H : PrelaxDoubleFunctor E K}
    (τ : G ⟶ H) :
    (whiskerLeft F τ).toNatTrans = Functor.whiskerLeft F.toFunctor τ.toNatTrans :=
  (rfl)

@[simp]
theorem whiskerLeft_appLoose (F : PrelaxDoubleFunctor D E) {G H : PrelaxDoubleFunctor E K}
    (τ : G ⟶ H) {a b : D} (m : Loose a b) :
    (whiskerLeft F τ).appLoose m = τ.appLoose (F.mapLoose m) :=
  (rfl)

@[simp]
theorem whiskerRight_toNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : PrelaxDoubleFunctor E K) :
    (whiskerRight τ H).toNatTrans = Functor.whiskerRight τ.toNatTrans H.toFunctor :=
  (rfl)

@[simp]
theorem whiskerRight_appLoose {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : PrelaxDoubleFunctor E K) {a b : D} (m : Loose a b) :
    (whiskerRight τ H).appLoose m = H.mapCell (τ.appLoose m) :=
  (rfl)

theorem hcomp_def {F G : PrelaxDoubleFunctor D E} {H K' : PrelaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    hcomp τ σ = whiskerRight τ H ≫ whiskerLeft G σ :=
  (rfl)

@[simp]
theorem hcomp_toNatTrans {F G : PrelaxDoubleFunctor D E} {H K' : PrelaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    ((hcomp τ σ).toNatTrans : F.toFunctor ⋙ H.toFunctor ⟶ G.toFunctor ⋙ K'.toFunctor) =
      (Functor.whiskerRight τ.toNatTrans H.toFunctor :
          F.toFunctor ⋙ H.toFunctor ⟶ G.toFunctor ⋙ H.toFunctor) ≫
        (Functor.whiskerLeft G.toFunctor σ.toNatTrans :
          G.toFunctor ⋙ H.toFunctor ⟶ G.toFunctor ⋙ K'.toFunctor) :=
  (rfl)

@[simp]
theorem hcomp_appLoose {F G : PrelaxDoubleFunctor D E} {H K' : PrelaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') {a b : D} (m : Loose a b) :
    (hcomp τ σ).appLoose m = vcomp (H.mapCell (τ.appLoose m)) (σ.appLoose (G.mapLoose m))
      rfl rfl :=
  (rfl)

@[simp]
theorem whiskerLeft_id (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) :
    whiskerLeft F (𝟙 G) = 𝟙 (F.comp G) :=
  ext (fun _ => rfl) (fun _ => Cell.cast_rfl _)

@[simp]
theorem whiskerLeft_comp (F : PrelaxDoubleFunctor D E) {G H K' : PrelaxDoubleFunctor E K}
    (τ : G ⟶ H) (σ : H ⟶ K') :
    whiskerLeft F (τ ≫ σ) = whiskerLeft F τ ≫ whiskerLeft F σ :=
  ext (fun _ => rfl) (fun _ => Cell.cast_rfl _)

@[simp]
theorem id_whiskerRight (F : PrelaxDoubleFunctor D E) (H : PrelaxDoubleFunctor E K) :
    whiskerRight (𝟙 F) H = 𝟙 (F.comp H) := by
  refine ext' (fun a => ?_) (fun m => ?_)
  · simp only [whiskerRight_toNatTrans, id_toNatTrans, Functor.whiskerRight_app, NatTrans.id_app]
    exact H.map_id (F.obj a)
  · rw [whiskerRight_appLoose, id_appLoose, id_appLoose]
    exact (heq_of_eq (H.mapCell_id (F.mapLoose m))).trans (Cell.cast_heq _ _ _)

@[simp]
theorem comp_whiskerRight {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H)
    (L : PrelaxDoubleFunctor E K) :
    whiskerRight (τ ≫ σ) L = whiskerRight τ L ≫ whiskerRight σ L := by
  refine ext' (fun a => ?_) (fun m => ?_)
  · simp only [whiskerRight_toNatTrans, comp_toNatTrans, Functor.whiskerRight_app,
      NatTrans.comp_app]
    exact L.map_comp (τ.app a) (σ.app a)
  · rw [whiskerRight_appLoose, comp_appLoose, comp_appLoose, whiskerRight_appLoose,
      whiskerRight_appLoose]
    exact (heq_of_eq (L.mapCell_vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl)).trans
      (PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ _ _)

/-- Interchange between left and right whiskering of prelax tight transformations. -/
theorem whisker_exchange {F G : PrelaxDoubleFunctor D E} {H K' : PrelaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    whiskerRight τ H ≫ whiskerLeft G σ = whiskerLeft F σ ≫ whiskerRight τ K' := by
  refine ext' (fun a => ?_) (fun m => ?_)
  · simp only [comp_toNatTrans, whiskerRight_toNatTrans, whiskerLeft_toNatTrans]
    exact σ.naturality (τ.app a)
  · rw [comp_appLoose, whiskerRight_appLoose, whiskerLeft_appLoose, comp_appLoose,
      whiskerLeft_appLoose, whiskerRight_appLoose]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp (H.mapCell (τ.appLoose m))
      (σ.appLoose (G.mapLoose m)) rfl rfl (σ.naturality _) (σ.naturality _)).trans
      (heq_of_eq (σ.naturality_cell (τ.appLoose m)))

@[simp]
theorem hcomp_id {F G : PrelaxDoubleFunctor D E} (H : PrelaxDoubleFunctor E K)
    (τ : F ⟶ G) :
    hcomp τ (𝟙 H) = whiskerRight τ H := by
  simp [hcomp_def]

@[simp]
theorem id_hcomp (F : PrelaxDoubleFunctor D E) {G H : PrelaxDoubleFunctor E K}
    (σ : G ⟶ H) :
    hcomp (𝟙 F) σ = whiskerLeft F σ := by
  simp [hcomp_def]

/-- The interchange law for horizontal and vertical composition of prelax tight transformations. -/
theorem hcomp_comp {F₁ F₂ F₃ : PrelaxDoubleFunctor D E} {G₁ G₂ G₃ : PrelaxDoubleFunctor E K}
    (τ₁ : F₁ ⟶ F₂) (τ₂ : F₂ ⟶ F₃) (σ₁ : G₁ ⟶ G₂) (σ₂ : G₂ ⟶ G₃) :
    hcomp (τ₁ ≫ τ₂) (σ₁ ≫ σ₂) = hcomp τ₁ σ₁ ≫ hcomp τ₂ σ₂ := by
  simp only [hcomp_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc, whisker_exchange]

/-- Left unitor coherence for left whiskering by `PrelaxDoubleFunctor.id D`, transporting along
`PrelaxDoubleFunctor.id_comp`. -/
theorem whiskerLeft_id_comp {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerLeft (PrelaxDoubleFunctor.id D) τ ≫ eqToHom (PrelaxDoubleFunctor.id_comp G) =
      eqToHom (PrelaxDoubleFunctor.id_comp F) ≫ τ :=
  comp_eqToHom_eq_eqToHom_comp _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- Right unitor coherence for right whiskering by `PrelaxDoubleFunctor.id E`, transporting along
`PrelaxDoubleFunctor.comp_id`. -/
theorem whiskerRight_comp_id {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerRight τ (PrelaxDoubleFunctor.id E) ≫ eqToHom (PrelaxDoubleFunctor.comp_id G) =
      eqToHom (PrelaxDoubleFunctor.comp_id F) ≫ τ :=
  comp_eqToHom_eq_eqToHom_comp _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- Associativity coherence for iterated right whiskering, transporting along
`PrelaxDoubleFunctor.comp_assoc`. -/
theorem whiskerRight_comp_assoc {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : PrelaxDoubleFunctor E K) (L : PrelaxDoubleFunctor K L) :
    whiskerRight (whiskerRight τ H) L ≫ eqToHom (PrelaxDoubleFunctor.comp_assoc G H L) =
      eqToHom (PrelaxDoubleFunctor.comp_assoc F H L) ≫ whiskerRight τ (H.comp L) :=
  comp_eqToHom_eq_eqToHom_comp _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- Associativity coherence intertwining left and right whiskering, transporting along
`PrelaxDoubleFunctor.comp_assoc`. -/
theorem whisker_assoc (F : PrelaxDoubleFunctor D E) {G H : PrelaxDoubleFunctor E K}
    (τ : G ⟶ H) (L : PrelaxDoubleFunctor K L) :
    whiskerRight (whiskerLeft F τ) L ≫ eqToHom (PrelaxDoubleFunctor.comp_assoc F H L) =
      eqToHom (PrelaxDoubleFunctor.comp_assoc F G L) ≫ whiskerLeft F (whiskerRight τ L) :=
  comp_eqToHom_eq_eqToHom_comp _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- Associativity coherence for iterated left whiskering, transporting along
`PrelaxDoubleFunctor.comp_assoc`. -/
theorem whiskerLeft_comp_assoc (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K)
    {H K' : PrelaxDoubleFunctor K L} (τ : H ⟶ K') :
    whiskerLeft (F.comp G) τ ≫ eqToHom (PrelaxDoubleFunctor.comp_assoc F G K') =
      eqToHom (PrelaxDoubleFunctor.comp_assoc F G H) ≫ whiskerLeft F (whiskerLeft G τ) :=
  comp_eqToHom_eq_eqToHom_comp _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- Associativity coherence for horizontal composition of prelax tight transformations,
transporting along `PrelaxDoubleFunctor.comp_assoc`. -/
theorem hcomp_assoc {F₁ F₂ : PrelaxDoubleFunctor D E} {G₁ G₂ : PrelaxDoubleFunctor E K}
    {H₁ H₂ : PrelaxDoubleFunctor K L} (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) (ρ : H₁ ⟶ H₂) :
    hcomp (hcomp τ σ) ρ ≫ eqToHom (PrelaxDoubleFunctor.comp_assoc F₂ G₂ H₂) =
      eqToHom (PrelaxDoubleFunctor.comp_assoc F₁ G₁ H₁) ≫ hcomp τ (hcomp σ ρ) := by
  simp only [hcomp_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    whiskerLeft_comp_assoc, reassoc_of% (whisker_assoc F₂ σ H₁),
    reassoc_of% (whiskerRight_comp_assoc τ G₁ H₁)]

/-! ### Induced natural transformation on loose arrows -/

/-- The natural transformation `F.mapLooseArrow ⟶ G.mapLooseArrow` induced by a prelax tight
transformation. -/
def toLooseArrowNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    F.mapLooseArrow ⟶ G.mapLooseArrow where
  app X := ⟨τ.app X.src, τ.app X.tgt, τ.appLoose X.loose⟩
  naturality {X Y} φ := LooseArrow.Hom.ext (τ.naturality φ.left) (τ.naturality φ.right) <| by
    dsimp only [PrelaxDoubleFunctor.mapLooseArrow]
    rw [LooseArrow.comp_cell, LooseArrow.comp_cell, PseudoDoubleCategory.cast_vcomp]
    exact τ.naturality_cell φ.cell

@[simp]
theorem toLooseArrowNatTrans_app {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (X : LooseArrow.{u₁, v₁, w₁, x₁} D) :
    τ.toLooseArrowNatTrans.app X = ⟨τ.app X.src, τ.app X.tgt, τ.appLoose X.loose⟩ :=
  (rfl)

@[simp]
theorem toLooseArrowNatTrans_id (F : PrelaxDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toLooseArrowNatTrans = 𝟙 F.mapLooseArrow :=
  (rfl)

@[simp]
theorem toLooseArrowNatTrans_comp {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toLooseArrowNatTrans = τ.toLooseArrowNatTrans ≫ σ.toLooseArrowNatTrans :=
  (rfl)

@[simp]
theorem toLooseArrowNatTrans_whiskerLeft (F : PrelaxDoubleFunctor D E)
    {G H : PrelaxDoubleFunctor E K} (τ : G ⟶ H) :
    (whiskerLeft F τ).toLooseArrowNatTrans =
      Functor.whiskerLeft F.mapLooseArrow τ.toLooseArrowNatTrans :=
  (rfl)

@[simp]
theorem toLooseArrowNatTrans_whiskerRight {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : PrelaxDoubleFunctor E K) :
    (whiskerRight τ H).toLooseArrowNatTrans =
      Functor.whiskerRight τ.toLooseArrowNatTrans H.mapLooseArrow :=
  (rfl)

@[simp]
theorem toLooseArrowNatTrans_hcomp {F G : PrelaxDoubleFunctor D E} {H K' : PrelaxDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    (hcomp τ σ).toLooseArrowNatTrans =
      Functor.whiskerRight τ.toLooseArrowNatTrans H.mapLooseArrow ≫
        Functor.whiskerLeft G.mapLooseArrow σ.toLooseArrowNatTrans :=
  (rfl)

/-- Postwhiskering `τ.toLooseArrowNatTrans` by the source projection `PseudoDoubleCategory.src E`
equals prewhiskering `τ.toNatTrans` by `PseudoDoubleCategory.src D`. -/
theorem toLooseArrowNatTrans_whiskerRight_src {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    Functor.whiskerRight τ.toLooseArrowNatTrans (PseudoDoubleCategory.src E) =
      Functor.whiskerLeft (PseudoDoubleCategory.src D) τ.toNatTrans :=
  (rfl)

/-- Postwhiskering `τ.toLooseArrowNatTrans` by the target projection `PseudoDoubleCategory.tgt E`
equals prewhiskering `τ.toNatTrans` by `PseudoDoubleCategory.tgt D`. -/
theorem toLooseArrowNatTrans_whiskerRight_tgt {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    Functor.whiskerRight τ.toLooseArrowNatTrans (PseudoDoubleCategory.tgt E) =
      Functor.whiskerLeft (PseudoDoubleCategory.tgt D) τ.toNatTrans :=
  (rfl)

/-- Postwhiskering `τ.toLooseArrowNatTrans` by the paired endpoint projection
`PseudoDoubleCategory.srcTgt E` equals prewhiskering `NatTrans.prod τ.toNatTrans τ.toNatTrans`
by `PseudoDoubleCategory.srcTgt D`. -/
theorem toLooseArrowNatTrans_whiskerRight_srcTgt {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    Functor.whiskerRight τ.toLooseArrowNatTrans (PseudoDoubleCategory.srcTgt E) =
      Functor.whiskerLeft (PseudoDoubleCategory.srcTgt D)
        (NatTrans.prod τ.toNatTrans τ.toNatTrans) :=
  (rfl)

/-! ### Induced natural transformations on composable pairs and triples -/

private theorem naturality_cell_heq {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    vcomp (F.mapCell α) (τ.appLoose n) rfl rfl ≍ vcomp (τ.appLoose m) (G.mapCell α) rfl rfl :=
  congr_arg_heq LooseArrow.Hom.cell
    (τ.toLooseArrowNatTrans.naturality (⟨f, g, α⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩))

/-- The natural transformation `F.mapComposablePair ⟶ G.mapComposablePair` induced by a prelax
tight transformation. -/
def toComposablePairNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    F.mapComposablePair ⟶ G.mapComposablePair where
  app X := ⟨τ.app X.left, τ.app X.mid, τ.app X.right,
    τ.appLoose X.fstLoose, τ.appLoose X.sndLoose⟩
  naturality {_ _} φ := LooseArrow.ComposablePair.Hom.ext'
    (τ.naturality φ.left) (τ.naturality φ.mid) (τ.naturality φ.right)
    (by
      rw [PrelaxDoubleFunctor.mapComposablePair_map, LooseArrow.ComposablePair.comp_fstCell,
        LooseArrow.ComposablePair.comp_fstCell]
      exact naturality_cell_heq τ φ.fstCell)
    (by
      rw [PrelaxDoubleFunctor.mapComposablePair_map, LooseArrow.ComposablePair.comp_sndCell,
        LooseArrow.ComposablePair.comp_sndCell]
      exact naturality_cell_heq τ φ.sndCell)

@[simp]
theorem toComposablePairNatTrans_app {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (X : LooseArrow.ComposablePair.{u₁, v₁, w₁, x₁} D) :
    τ.toComposablePairNatTrans.app X =
      ⟨τ.app X.left, τ.app X.mid, τ.app X.right, τ.appLoose X.fstLoose, τ.appLoose X.sndLoose⟩ :=
  (rfl)

@[simp]
theorem toComposablePairNatTrans_id (F : PrelaxDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toComposablePairNatTrans = 𝟙 F.mapComposablePair :=
  (rfl)

@[simp]
theorem toComposablePairNatTrans_comp {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toComposablePairNatTrans = τ.toComposablePairNatTrans ≫ σ.toComposablePairNatTrans :=
  (rfl)

/-- The natural transformation `F.mapComposableTriple ⟶ G.mapComposableTriple` induced by a
prelax tight transformation. -/
def toComposableTripleNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    F.mapComposableTriple ⟶ G.mapComposableTriple where
  app X := ⟨τ.app X.obj₀, τ.app X.obj₁, τ.app X.obj₂, τ.app X.obj₃,
    τ.appLoose X.fstLoose, τ.appLoose X.sndLoose, τ.appLoose X.thdLoose⟩
  naturality {_ _} φ := LooseArrow.ComposableTriple.Hom.ext'
    (τ.naturality φ.f₀) (τ.naturality φ.f₁) (τ.naturality φ.f₂) (τ.naturality φ.f₃)
    (by
      rw [PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_fstCell,
        LooseArrow.ComposableTriple.comp_fstCell]
      exact naturality_cell_heq τ φ.fstCell)
    (by
      rw [PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_sndCell,
        LooseArrow.ComposableTriple.comp_sndCell]
      exact naturality_cell_heq τ φ.sndCell)
    (by
      rw [PrelaxDoubleFunctor.mapComposableTriple_map, LooseArrow.ComposableTriple.comp_thdCell,
        LooseArrow.ComposableTriple.comp_thdCell]
      exact naturality_cell_heq τ φ.thdCell)

@[simp]
theorem toComposableTripleNatTrans_app {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (X : LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    τ.toComposableTripleNatTrans.app X =
      ⟨τ.app X.obj₀, τ.app X.obj₁, τ.app X.obj₂, τ.app X.obj₃,
        τ.appLoose X.fstLoose, τ.appLoose X.sndLoose, τ.appLoose X.thdLoose⟩ :=
  (rfl)

@[simp]
theorem toComposableTripleNatTrans_id (F : PrelaxDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toComposableTripleNatTrans = 𝟙 F.mapComposableTriple :=
  (rfl)

@[simp]
theorem toComposableTripleNatTrans_comp {F G H : PrelaxDoubleFunctor D E}
    (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toComposableTripleNatTrans =
      τ.toComposableTripleNatTrans ≫ σ.toComposableTripleNatTrans :=
  (rfl)

/-! ### Isomorphisms -/

variable (D E) in
/-- The functor projecting prelax double functors and tight transformations to their underlying
tight functors and natural transformations. -/
@[expose] def toFunctorFunctor :
    PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤ (D ⥤ E) where
  obj F := F.toFunctor
  map τ := τ.toNatTrans
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem toFunctorFunctor_obj (F : PrelaxDoubleFunctor D E) :
    (toFunctorFunctor D E).obj F = F.toFunctor :=
  (rfl)

@[simp]
theorem toFunctorFunctor_map {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    (toFunctorFunctor D E).map τ = τ.toNatTrans :=
  (rfl)

variable (D E) in
/-- The functor projecting prelax double functors and tight transformations to their induced
loose-arrow functors and natural transformations. -/
@[expose] def mapLooseArrowFunctor :
    PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      (LooseArrow.{u₁, v₁, w₁, x₁} D ⥤ LooseArrow.{u₂, v₂, w₂, x₂} E) where
  obj F := F.mapLooseArrow
  map τ := τ.toLooseArrowNatTrans
  map_id _ := toLooseArrowNatTrans_id _
  map_comp _ _ := toLooseArrowNatTrans_comp _ _

@[simp]
theorem mapLooseArrowFunctor_obj (F : PrelaxDoubleFunctor D E) :
    (mapLooseArrowFunctor D E).obj F = F.mapLooseArrow :=
  (rfl)

@[simp]
theorem mapLooseArrowFunctor_map {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    (mapLooseArrowFunctor D E).map τ = τ.toLooseArrowNatTrans :=
  (rfl)

/-- The loose-arrow projection is faithful: evaluation at the loose identity on an object
recovers its tight component, and evaluation at each loose arrow recovers the cell on that
arrow. -/
instance mapLooseArrowFunctor_faithful : (mapLooseArrowFunctor D E).Faithful where
  map_injective {F G} τ σ h := by
    have hc (X : LooseArrow D) := congrArg (fun α ↦ α.app X) h
    simp only [mapLooseArrowFunctor_map, toLooseArrowNatTrans_app] at hc
    apply ext'
    · intro a
      exact congrArg LooseArrow.Hom.left (hc ⟨a, a, looseId a⟩)
    · intro a b m
      exact congr_arg_heq (fun φ ↦ φ.cell) (hc ⟨a, b, m⟩)

instance isIso_toNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    @IsIso (D ⥤ E) _ F.toFunctor G.toFunctor τ.toNatTrans :=
  (toFunctorFunctor D E).map_isIso τ

instance isIso_app {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] (a : D) :
    IsIso (τ.app a) :=
  @NatIso.isIso_app_of_isIso _ _ _ _ _ _ (τ.toNatTrans : F.toFunctor ⟶ G.toFunctor)
    (isIso_toNatTrans τ) a

@[simp]
theorem inv_toNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    ((inv τ).toNatTrans : G.toFunctor ⟶ F.toFunctor) =
      @CategoryTheory.inv (D ⥤ E) _ F.toFunctor G.toFunctor τ.toNatTrans
        (isIso_toNatTrans τ) :=
  (toFunctorFunctor D E).map_inv τ

/-- The tight component `(inv τ).app a` of the categorical inverse of a prelax tight
transformation is the inverse `inv (τ.app a)`. -/
theorem inv_app {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] (a : D) :
    (inv τ).app a = inv (τ.app a) := by
  have h := congrArg (fun x : G.toFunctor ⟶ F.toFunctor => x.app a) (inv_toNatTrans τ)
  exact h.trans (@NatIso.isIso_inv_app _ _ _ _ _ _ (τ.toNatTrans : F.toFunctor ⟶ G.toFunctor)
    (isIso_toNatTrans τ) a)

instance isIso_toLooseArrowNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    IsIso τ.toLooseArrowNatTrans :=
  (mapLooseArrowFunctor D E).map_isIso τ

@[simp]
theorem inv_toLooseArrowNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    (inv τ).toLooseArrowNatTrans = inv τ.toLooseArrowNatTrans :=
  (mapLooseArrowFunctor D E).map_inv τ

variable (D E) in
/-- The functor projecting prelax double functors and tight transformations to their induced
functors and natural transformations on composable pairs. -/
@[expose] def mapComposablePairFunctor :
    PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      (LooseArrow.ComposablePair.{u₁, v₁, w₁, x₁} D ⥤
        LooseArrow.ComposablePair.{u₂, v₂, w₂, x₂} E) where
  obj F := F.mapComposablePair
  map τ := τ.toComposablePairNatTrans
  map_id _ := toComposablePairNatTrans_id _
  map_comp _ _ := toComposablePairNatTrans_comp _ _

@[simp]
theorem mapComposablePairFunctor_obj (F : PrelaxDoubleFunctor D E) :
    (mapComposablePairFunctor D E).obj F = F.mapComposablePair :=
  (rfl)

@[simp]
theorem mapComposablePairFunctor_map {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    (mapComposablePairFunctor D E).map τ = τ.toComposablePairNatTrans :=
  (rfl)

instance isIso_toComposablePairNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    IsIso τ.toComposablePairNatTrans :=
  (mapComposablePairFunctor D E).map_isIso τ

@[simp]
theorem inv_toComposablePairNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    (inv τ).toComposablePairNatTrans = inv τ.toComposablePairNatTrans :=
  (mapComposablePairFunctor D E).map_inv τ

variable (D E) in
/-- The functor projecting prelax double functors and tight transformations to their induced
functors and natural transformations on composable triples. -/
@[expose] def mapComposableTripleFunctor :
    PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      (LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D ⥤
        LooseArrow.ComposableTriple.{u₂, v₂, w₂, x₂} E) where
  obj F := F.mapComposableTriple
  map τ := τ.toComposableTripleNatTrans
  map_id _ := toComposableTripleNatTrans_id _
  map_comp _ _ := toComposableTripleNatTrans_comp _ _

@[simp]
theorem mapComposableTripleFunctor_obj (F : PrelaxDoubleFunctor D E) :
    (mapComposableTripleFunctor D E).obj F = F.mapComposableTriple :=
  (rfl)

@[simp]
theorem mapComposableTripleFunctor_map {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    (mapComposableTripleFunctor D E).map τ = τ.toComposableTripleNatTrans :=
  (rfl)

instance isIso_toComposableTripleNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    IsIso τ.toComposableTripleNatTrans :=
  (mapComposableTripleFunctor D E).map_isIso τ

@[simp]
theorem inv_toComposableTripleNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] :
    (inv τ).toComposableTripleNatTrans = inv τ.toComposableTripleNatTrans :=
  (mapComposableTripleFunctor D E).map_inv τ

instance isIsoCell_appLoose {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ]
    {a b : D} (m : Loose a b) : IsIsoCell (τ.appLoose m) :=
  LooseArrow.isIsoCell_cell (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩)

/-- The loose component cell `(inv τ).appLoose m` of the categorical inverse of a prelax tight
transformation equals `invCell (τ.appLoose m)` after transporting both tight boundaries along
`inv_app`. -/
theorem inv_appLoose {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ]
    {a b : D} (m : Loose a b) :
    ((inv τ).appLoose m).cast (inv_app τ a) (inv_app τ b) = invCell (τ.appLoose m) := by
  have hinv : (inv τ).toLooseArrowNatTrans.app ⟨a, b, m⟩ =
      inv (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩) := by
    rw [inv_toLooseArrowNatTrans, NatIso.isIso_inv_app]
  have hcell := congrArg (Cell.cast · (LooseArrow.inv_left _) (LooseArrow.inv_right _))
    (LooseArrow.cell_cast_eq_of_eq hinv)
  rw [Cell.cast_cast, LooseArrow.inv_cell_cast] at hcell
  exact hcell

/-- Construct the inverse prelax tight transformation from invertible tight and loose
components. -/
-- Exposed so `app` and `appLoose` reduce definitionally in `isoOfComponents`.
@[expose] noncomputable def invOfComponents {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    G ⟶ F where
  __ := (NatIso.ofComponents (fun a => asIso (τ.app a)) (fun f => τ.naturality f)).inv
  appLoose m := invCell (τ.appLoose m)
  naturality_cell α :=
    invCell_naturality (τ.appLoose _) (τ.appLoose _) (F.mapCell α) (G.mapCell α)
      (τ.naturality_cell α) _ _ rfl rfl

@[simp]
theorem invOfComponents_app {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)]
    (a : D) : (invOfComponents τ).app a = inv (τ.app a) :=
  (rfl)

@[simp]
theorem invOfComponents_appLoose {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)]
    {a b : D} (m : Loose a b) : (invOfComponents τ).appLoose m = invCell (τ.appLoose m) :=
  (rfl)

/-- Construct an isomorphism of prelax double functors from a prelax tight transformation whose
tight and loose components are invertible. -/
noncomputable def isoOfComponents {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    F ≅ G where
  hom := τ
  inv := invOfComponents τ
  hom_inv_id := ext' (fun a => by simp [comp_toNatTrans, id_toNatTrans]) (fun m => by
    rw [comp_appLoose, invOfComponents_appLoose, id_appLoose]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp (τ.appLoose m) (invCell (τ.appLoose m))
      rfl rfl (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)).trans
      (heq_of_eq (vcomp_invCell (τ.appLoose m) (IsIso.hom_inv_id _) (IsIso.hom_inv_id _))))
  inv_hom_id := ext' (fun a => by simp [comp_toNatTrans, id_toNatTrans]) (fun m => by
    rw [comp_appLoose, invOfComponents_appLoose, id_appLoose]
    exact (PseudoDoubleCategory.vcomp_heq_vcomp (invCell (τ.appLoose m)) (τ.appLoose m)
      rfl rfl (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)).trans
      (heq_of_eq (invCell_vcomp (τ.appLoose m) (IsIso.inv_hom_id _) (IsIso.inv_hom_id _))))

@[simp]
theorem isoOfComponents_hom {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    (isoOfComponents τ).hom = τ :=
  (rfl)

@[simp]
theorem isoOfComponents_inv {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    (isoOfComponents τ).inv = invOfComponents τ :=
  (rfl)

/-- A prelax tight transformation whose tight and loose components are invertible is an
isomorphism. -/
theorem isIso_of_components {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    IsIso τ :=
  (isoOfComponents τ).isIso_hom

/-- A prelax tight transformation is an isomorphism iff every tight component is an isomorphism
and every loose component cell is invertible. -/
theorem isIso_iff {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ ↔ ∃ (_ : ∀ a : D, IsIso (τ.app a)),
      ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m) :=
  ⟨fun _ => ⟨fun _ => inferInstance, fun _ => inferInstance⟩,
    fun ⟨_, _⟩ => isIso_of_components τ⟩

/-- A prelax tight transformation is an isomorphism iff its induced natural transformation on
loose-arrow categories is an isomorphism. -/
theorem isIso_toLooseArrowNatTrans_iff {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ.toLooseArrowNatTrans ↔ IsIso τ := by
  constructor
  · intro h
    rw [isIso_iff]
    refine ⟨fun a => ?_, fun {a b} m => ?_⟩
    · have ha := (NatTrans.isIso_iff_isIso_app τ.toLooseArrowNatTrans).mp h ⟨a, a, looseId a⟩
      exact ((LooseArrow.isIso_iff _).mp ha).1
    · have hm := (NatTrans.isIso_iff_isIso_app τ.toLooseArrowNatTrans).mp h ⟨a, b, m⟩
      exact ((LooseArrow.isIso_iff _).mp hm).2.2
  · intro _
    infer_instance

/-- A prelax tight transformation is an isomorphism iff its induced natural transformation on
composable-pair categories is an isomorphism. -/
theorem isIso_toComposablePairNatTrans_iff {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ.toComposablePairNatTrans ↔ IsIso τ := by
  constructor
  · intro h
    rw [← isIso_toLooseArrowNatTrans_iff, NatTrans.isIso_iff_isIso_app]
    intro X
    have hpair := (NatTrans.isIso_iff_isIso_app τ.toComposablePairNatTrans).mp h
      ((PseudoDoubleCategory.rightUnitorPair D).obj X)
    have hproj : (LooseArrow.ComposablePair.fst E).map
        (τ.toComposablePairNatTrans.app ((rightUnitorPair D).obj X)) =
          τ.toLooseArrowNatTrans.app X := by
      rw [toComposablePairNatTrans_app, LooseArrow.ComposablePair.fst_map,
        toLooseArrowNatTrans_app]
      -- The first arrow of the right-unitor pair is the original loose arrow.
      rfl
    rw [← hproj]
    exact (LooseArrow.ComposablePair.fst E).map_isIso
      (τ.toComposablePairNatTrans.app ((rightUnitorPair D).obj X))
  · intro _
    infer_instance

/-- A prelax tight transformation is an isomorphism iff its induced natural transformation on
composable-triple categories is an isomorphism. -/
theorem isIso_toComposableTripleNatTrans_iff {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ.toComposableTripleNatTrans ↔ IsIso τ := by
  constructor
  · intro h
    rw [← isIso_toLooseArrowNatTrans_iff, NatTrans.isIso_iff_isIso_app]
    intro X
    let T : LooseArrow.ComposableTriple D :=
      ⟨X.src, X.tgt, X.tgt, X.tgt, X.loose, looseId X.tgt, looseId X.tgt⟩
    have htriple := (NatTrans.isIso_iff_isIso_app τ.toComposableTripleNatTrans).mp h T
    have hproj : (pairRight E ⋙ LooseArrow.ComposablePair.fst E).map
        (τ.toComposableTripleNatTrans.app T) = τ.toLooseArrowNatTrans.app X := by
      rw [Functor.comp_map, toComposableTripleNatTrans_app, pairRight_map,
        LooseArrow.ComposablePair.fst_map, toLooseArrowNatTrans_app]
      -- The first arrow of T is X; the two added loose identities are discarded.
      rfl
    rw [← hproj]
    exact (PseudoDoubleCategory.pairRight E ⋙ LooseArrow.ComposablePair.fst E).map_isIso
      (τ.toComposableTripleNatTrans.app T)
  · intro _
    infer_instance

end

end PrelaxTightTrans

end TauCeti
