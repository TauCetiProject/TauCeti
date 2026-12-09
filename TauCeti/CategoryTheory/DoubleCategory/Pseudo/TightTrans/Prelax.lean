/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prelax
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Tight transformations between prelax double functors

A prelax tight transformation `τ : PrelaxTightTrans F G` between prelax double functors
`F, G : PrelaxDoubleFunctor D E` consists of a natural transformation
`toNatTrans : F.toFunctor ⟶ G.toFunctor` on tight categories together with, for each loose arrow
`m : Loose a b`, a component cell `appLoose m : Cell (F.mapLoose m) (G.mapLoose m) (app a) (app b)`
natural with respect to all cells of `D`.

This is the prelax layer: it requires only naturality in cells, with no compatibility conditions
with comparison cells (`mapComp`/`mapUnit`). For lax, oplax, and pseudo double functors,
Shulman's Definition 6.15 additionally imposes those compatibility conditions.

## Main declarations

* `TauCeti.PrelaxTightTrans`: tight transformations between prelax double functors, with
  extensionality (`ext`, `ext'`, `hext`) and the induced category structure on
  `PrelaxDoubleFunctor D E`.
* `TauCeti.PrelaxTightTrans.whiskerLeft`, `TauCeti.PrelaxTightTrans.whiskerRight`, and
  `TauCeti.PrelaxTightTrans.hcomp`: whiskering, horizontal composition, identity preservation
  (`id_hcomp_id`), the interchange law (`whisker_exchange`, `hcomp_comp`), and whiskering unit
  and associativity laws with explicit `eqToHom` endpoint transports (`id_whiskerLeft`,
  `whiskerRight_id`, `comp_whiskerLeft`, `whiskerRight_comp`, `whisker_assoc`).
* `TauCeti.PrelaxTightTrans.toLooseArrowNatTrans`: the induced natural transformation
  `F.mapLooseArrow ⟶ G.mapLooseArrow` on categories of loose arrows, compatible with identities,
  composition, whiskering, and horizontal composition.
* `TauCeti.PrelaxDoubleFunctor.toLooseArrowFunctor`: the functor
  `PrelaxDoubleFunctor D E ⥤ (LooseArrow D ⥤ LooseArrow E)`, which is faithful
  (`toLooseArrowFunctor_faithful`) and reflects isomorphisms
  (`toLooseArrowFunctor_reflectsIsomorphisms`).
* `TauCeti.PrelaxTightTrans.isIso_iff`: a prelax tight transformation is an isomorphism iff every
  tight component `τ.app a` is an isomorphism and every loose component `τ.appLoose m` is an
  invertible cell (`IsIsoCell`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 6.15.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃ u₄ v₄ w₄ x₄

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Tight transformations between prelax double functors -/

/-- A prelax tight transformation between prelax double functors: a natural transformation on tight
categories together with component cells `appLoose m` natural in all cells.

This is the prelax layer and imposes no compatibility with comparison cells (`mapComp`/`mapUnit`),
which Shulman's Definition 6.15 additionally requires for lax/oplax double functors. -/
structure PrelaxTightTrans
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F G : PrelaxDoubleFunctor D E)
    extends NatTrans F.toFunctor G.toFunctor where
  /-- Component cell at each loose arrow. -/
  appLoose : ∀ {a b : D} (m : Loose a b),
    Cell (F.mapLoose m) (G.mapLoose m) (app a) (app b)
  /-- Naturality of component cells against arbitrary cells. -/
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
  have h₀ : τ₀ = σ₀ := NatTrans.ext (funext happ)
  subst h₀
  have hl : @τl = @σl := by funext a b m; exact eq_of_heq (hloose m)
  subst hl
  rfl

/-- Two prelax tight transformations are equal when their tight components agree and their
loose component cells agree after frame transport. -/
@[ext (iff := false)]
theorem ext {F G : PrelaxDoubleFunctor D E} {τ σ : PrelaxTightTrans F G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b), (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  ext' happ (fun m => (Cell.cast_eq_iff_heq _ _ (happ _) (happ _)).mp (hloose m))

/-- Two prelax tight transformations between propositionally equal prelax double functors are
heterogeneously equal when their tight and loose components are heterogeneously equal. -/
theorem hext {F F' G G' : PrelaxDoubleFunctor D E} (hF : F = F') (hG : G = G')
    {τ : PrelaxTightTrans F G} {σ : PrelaxTightTrans F' G'}
    (happ : ∀ a : D, HEq (τ.app a) (σ.app a))
    (hloose : ∀ {a b : D} (m : Loose a b), HEq (τ.appLoose m) (σ.appLoose m)) :
    HEq τ σ := by
  subst hF hG
  exact heq_of_eq (ext' (fun a => eq_of_heq (happ a)) hloose)

/-- Naturality of a prelax tight transformation against a globular cell. -/
theorem naturality_globular {F G : PrelaxDoubleFunctor D E} (τ : PrelaxTightTrans F G)
    {a b : D} {m n : Loose a b} (α : Globular m n) :
    vcomp (F.mapGlobular α) (τ.appLoose n) (Category.id_comp _) (Category.id_comp _) =
      vcomp (τ.appLoose m) (G.mapGlobular α) (Category.comp_id _) (Category.comp_id _) := by
  have h := congrArg (Cell.cast · (by rw [G.map_id, Category.comp_id])
    (by rw [G.map_id, Category.comp_id])) (τ.naturality_cell α)
  simpa only [PseudoDoubleCategory.cast_vcomp, F.mapCell_globular α, G.mapCell_globular α,
    PseudoDoubleCategory.vcomp_cast_left, PseudoDoubleCategory.vcomp_cast_right] using h

end

end PrelaxTightTrans

/-! ### Category structure on prelax double functors -/

namespace PrelaxDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

private theorem comp_naturality_cell {F G H : PrelaxDoubleFunctor D E}
    (τ : PrelaxTightTrans F G) (σ : PrelaxTightTrans G H)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) :
    vcomp (F.mapCell α) (vcomp (τ.appLoose n) (σ.appLoose n) rfl rfl)
        (by simp [Category.assoc]) (by simp [Category.assoc]) =
      vcomp (vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl) (H.mapCell α) rfl rfl := by
  calc vcomp (F.mapCell α) (vcomp (τ.appLoose n) (σ.appLoose n) rfl rfl)
          (by simp [Category.assoc]) (by simp [Category.assoc])
      = vcomp (τ.appLoose m)
          (vcomp (G.mapCell α) (σ.appLoose n) (σ.naturality f) (σ.naturality g))
          (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm :=
        PseudoDoubleCategory.vcomp_vcomp_eq_of_vcomp_eq (τ.naturality_cell α) (σ.appLoose n)
    _ = vcomp (τ.appLoose m) (vcomp (σ.appLoose m) (H.mapCell α) rfl rfl)
          (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm := by
        rw [σ.naturality_cell α]
    _ = vcomp (vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl) (H.mapCell α) rfl rfl :=
        (PseudoDoubleCategory.vcomp_assoc (τ.appLoose m) (σ.appLoose m) (H.mapCell α)
          rfl rfl rfl rfl rfl rfl (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm).symm

/-- The category of prelax double functors with prelax tight transformations as morphisms. -/
instance instCategory : Category.{max u₁ v₂ w₁ x₂} (PrelaxDoubleFunctor D E) where
  Hom F G := PrelaxTightTrans F G
  id F := PrelaxTightTrans.mk
    { app := fun a => 𝟙 (F.obj a), naturality := fun _ _ _ => by simp }
    (fun m => cellId (F.mapLoose m))
    (fun α => by
      refine (Cell.cast_inj (Category.id_comp (F.map _)) (Category.id_comp (F.map _))).mp ?_
      simp)
  comp τ σ := PrelaxTightTrans.mk
    { app := fun a => τ.app a ≫ σ.app a, naturality := fun _ _ f => by simp }
    (fun m => vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl)
    (fun α => by exact comp_naturality_cell τ σ α)
  id_comp τ := PrelaxTightTrans.ext (fun a => Category.id_comp (τ.app a)) fun m => by
    rw [PseudoDoubleCategory.cast_vcomp]
    exact PseudoDoubleCategory.id_vcomp (τ.appLoose m)
  comp_id τ := PrelaxTightTrans.ext (fun a => Category.comp_id (τ.app a)) fun m => by
    rw [PseudoDoubleCategory.cast_vcomp]
    exact PseudoDoubleCategory.vcomp_id (τ.appLoose m)
  assoc τ σ ρ :=
    PrelaxTightTrans.ext (fun a => Category.assoc (τ.app a) (σ.app a) (ρ.app a)) fun m => by
      rw [PseudoDoubleCategory.cast_vcomp]
      exact PseudoDoubleCategory.vcomp_assoc (τ.appLoose m) (σ.appLoose m) (ρ.appLoose m)
        rfl rfl rfl rfl (Category.assoc _ _ _) (Category.assoc _ _ _) rfl rfl

end

end PrelaxDoubleFunctor

namespace PrelaxTightTrans

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

@[simp]
theorem id_toNatTrans (F : PrelaxDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toNatTrans = 𝟙 F.toFunctor := (rfl)

theorem id_app (F : PrelaxDoubleFunctor D E) (a : D) :
    (𝟙 F : F ⟶ F).app a = 𝟙 (F.obj a) := (rfl)

@[simp]
theorem id_appLoose (F : PrelaxDoubleFunctor D E) {a b : D} (m : Loose a b) :
    (𝟙 F : F ⟶ F).appLoose m = cellId (F.mapLoose m) := (rfl)

@[simp]
theorem comp_toNatTrans {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toNatTrans =
      ((τ.toNatTrans : F.toFunctor ⟶ G.toFunctor) ≫ σ.toNatTrans : F.toFunctor ⟶ H.toFunctor) :=
  (rfl)

theorem comp_app {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) (a : D) :
    (τ ≫ σ).app a = τ.app a ≫ σ.app a := (rfl)

@[simp]
theorem comp_appLoose {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H)
    {a b : D} (m : Loose a b) :
    (τ ≫ σ).appLoose m = vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl := (rfl)

@[simp]
theorem eqToHom_app {F G : PrelaxDoubleFunctor D E} (h : F = G) (a : D) :
    (eqToHom h).app a = eqToHom (congrArg (fun K : PrelaxDoubleFunctor D E => K.obj a) h) := by
  subst h
  rfl

/-- Precomposing a prelax tight transformation with `eqToHom` leaves its loose component cells
unchanged up to `HEq`. -/
theorem eqToHom_comp_appLoose_heq {F F' G : PrelaxDoubleFunctor D E} (h : F = F') (τ : F' ⟶ G)
    {a b : D} (m : Loose a b) : HEq ((eqToHom h ≫ τ).appLoose m) (τ.appLoose m) := by
  cases h; rw [eqToHom_refl, Category.id_comp]

/-- Postcomposing a prelax tight transformation with `eqToHom` leaves its loose component cells
unchanged up to `HEq`. -/
theorem comp_eqToHom_appLoose_heq {F G G' : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (h : G = G')
    {a b : D} (m : Loose a b) : HEq ((τ ≫ eqToHom h).appLoose m) (τ.appLoose m) := by
  cases h; rw [eqToHom_refl, Category.comp_id]

end

end PrelaxTightTrans

namespace PrelaxDoubleFunctor

section

variable (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  (E : Type u₂) [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- The forgetful functor sending a prelax double functor to its underlying tight functor and a
tight transformation to its underlying natural transformation. -/
-- Exposed so `(toTightFunctor D E).obj F` reduces to `F.toFunctor` in `toTightFunctor_map`.
@[expose] def toTightFunctor : PrelaxDoubleFunctor D E ⥤ (D ⥤ E) where
  obj F := F.toFunctor
  map τ := τ.toNatTrans

@[simp]
theorem toTightFunctor_obj (F : PrelaxDoubleFunctor D E) :
    (toTightFunctor D E).obj F = F.toFunctor := (rfl)

@[simp]
theorem toTightFunctor_map {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    (toTightFunctor D E).map τ = τ.toNatTrans := (rfl)

end

end PrelaxDoubleFunctor

/-! ### Whiskering, horizontal composition, and interchange -/

namespace PrelaxTightTrans

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-- Left whiskering of a prelax tight transformation by a prelax double functor. -/
-- Exposed so `(whiskerLeft F τ).app` reduces in the dependent type of `whiskerLeft_appLoose`.
@[expose] def whiskerLeft (F : PrelaxDoubleFunctor D E) {G H : PrelaxDoubleFunctor E K}
    (τ : G ⟶ H) : F.comp G ⟶ F.comp H where
  app a := τ.app (F.obj a)
  naturality _ _ f := τ.naturality (F.map f)
  appLoose m := τ.appLoose (F.mapLoose m)
  naturality_cell α := τ.naturality_cell (F.mapCell α)

@[simp]
theorem whiskerLeft_toNatTrans (F : PrelaxDoubleFunctor D E) {G H : PrelaxDoubleFunctor E K}
    (τ : G ⟶ H) :
    (whiskerLeft F τ).toNatTrans = Functor.whiskerLeft F.toFunctor τ.toNatTrans := (rfl)

theorem whiskerLeft_app (F : PrelaxDoubleFunctor D E) {G H : PrelaxDoubleFunctor E K}
    (τ : G ⟶ H) (a : D) : (whiskerLeft F τ).app a = τ.app (F.obj a) := (rfl)

@[simp]
theorem whiskerLeft_appLoose (F : PrelaxDoubleFunctor D E) {G H : PrelaxDoubleFunctor E K}
    (τ : G ⟶ H) {a b : D} (m : Loose a b) :
    (whiskerLeft F τ).appLoose m = τ.appLoose (F.mapLoose m) := (rfl)

/-- Right whiskering of a prelax tight transformation by a prelax double functor. -/
-- Exposed so `(whiskerRight τ H).app` reduces in the dependent type of `whiskerRight_appLoose`.
@[expose] def whiskerRight {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : PrelaxDoubleFunctor E K) : F.comp H ⟶ G.comp H where
  app a := H.map (τ.app a)
  naturality _ _ f := by
    dsimp only [PrelaxDoubleFunctor.comp, Functor.comp]
    rw [← H.map_comp, τ.naturality, H.map_comp]
  appLoose m := H.mapCell (τ.appLoose m)
  naturality_cell {a b c d m n f g} α := by
    have h₁ := H.cast_mapCell_vcomp (F.mapCell α) (τ.appLoose n) (τ.naturality f) (τ.naturality g)
      (H.map_comp _ _) (H.map_comp _ _)
    have h₂ := H.cast_mapCell_vcomp (τ.appLoose m) (G.mapCell α) rfl rfl
      (H.map_comp _ _) (H.map_comp _ _)
    rw [τ.naturality_cell α] at h₁
    exact h₁.symm.trans h₂

@[simp]
theorem whiskerRight_toNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : PrelaxDoubleFunctor E K) :
    (whiskerRight τ H).toNatTrans = Functor.whiskerRight τ.toNatTrans H.toFunctor := (rfl)

theorem whiskerRight_app {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : PrelaxDoubleFunctor E K) (a : D) :
    (whiskerRight τ H).app a = H.map (τ.app a) := (rfl)

@[simp]
theorem whiskerRight_appLoose {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : PrelaxDoubleFunctor E K) {a b : D} (m : Loose a b) :
    (whiskerRight τ H).appLoose m = H.mapCell (τ.appLoose m) := (rfl)

/-- Horizontal composition of prelax tight transformations. -/
-- Exposed so `(hcomp τ σ).app` reduces in the dependent type of `hcomp_appLoose`.
@[expose] def hcomp {F G : PrelaxDoubleFunctor D E} {H K : PrelaxDoubleFunctor E L}
    (τ : F ⟶ G) (σ : H ⟶ K) : F.comp H ⟶ G.comp K :=
  whiskerRight τ H ≫ whiskerLeft G σ

theorem hcomp_def {F G : PrelaxDoubleFunctor D E} {H K : PrelaxDoubleFunctor E L}
    (τ : F ⟶ G) (σ : H ⟶ K) : hcomp τ σ = whiskerRight τ H ≫ whiskerLeft G σ := (rfl)

theorem hcomp_app {F G : PrelaxDoubleFunctor D E} {H K : PrelaxDoubleFunctor E L}
    (τ : F ⟶ G) (σ : H ⟶ K) (a : D) :
    (hcomp τ σ).app a = H.map (τ.app a) ≫ σ.app (G.obj a) := (rfl)

@[simp]
theorem hcomp_toNatTrans {F G : PrelaxDoubleFunctor D E} {H K : PrelaxDoubleFunctor E L}
    (τ : F ⟶ G) (σ : H ⟶ K) :
    (hcomp τ σ).toNatTrans = NatTrans.hcomp τ.toNatTrans σ.toNatTrans := by
  ext x
  rw [NatTrans.hcomp_app]
  exact σ.naturality (τ.app x)

@[simp]
theorem hcomp_appLoose {F G : PrelaxDoubleFunctor D E} {H K : PrelaxDoubleFunctor E L}
    (τ : F ⟶ G) (σ : H ⟶ K) {a b : D} (m : Loose a b) :
    (hcomp τ σ).appLoose m = vcomp (H.mapCell (τ.appLoose m)) (σ.appLoose (G.mapLoose m)) rfl rfl :=
  (rfl)

@[simp]
theorem whiskerLeft_id (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) :
    whiskerLeft F (𝟙 G) = 𝟙 (F.comp G) :=
  ext' (fun _ => rfl) fun _ => HEq.rfl

@[simp]
theorem whiskerLeft_comp (F : PrelaxDoubleFunctor D E) {G H K' : PrelaxDoubleFunctor E K}
    (τ : G ⟶ H) (σ : H ⟶ K') :
    whiskerLeft F (τ ≫ σ) = whiskerLeft F τ ≫ whiskerLeft F σ :=
  ext' (fun _ => rfl) fun _ => HEq.rfl

@[simp]
theorem id_whiskerRight (F : PrelaxDoubleFunctor D E) (H : PrelaxDoubleFunctor E K) :
    whiskerRight (𝟙 F) H = 𝟙 (F.comp H) :=
  ext' (fun _ => H.map_id _) fun m =>
    (heq_of_eq (H.mapCell_id (F.mapLoose m))).trans (Cell.cast_heq _ _ _)

@[simp]
theorem comp_whiskerRight {F G H' : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H')
    (H : PrelaxDoubleFunctor E K) :
    whiskerRight (τ ≫ σ) H = whiskerRight τ H ≫ whiskerRight σ H :=
  ext' (fun _ => H.map_comp _ _) fun m =>
    (heq_of_eq (H.mapCell_vcomp (τ.appLoose m) (σ.appLoose m) rfl rfl)).trans
      (PseudoDoubleCategory.vcomp_heq_vcomp (H.mapCell (τ.appLoose m))
        (H.mapCell (σ.appLoose m)) (H.map_comp _ _).symm (H.map_comp _ _).symm rfl rfl)

/-- The interchange law between left and right whiskering of prelax tight transformations. -/
theorem whisker_exchange {F G : PrelaxDoubleFunctor D E} {H K : PrelaxDoubleFunctor E L}
    (τ : F ⟶ G) (σ : H ⟶ K) :
    whiskerRight τ H ≫ whiskerLeft G σ = whiskerLeft F σ ≫ whiskerRight τ K :=
  ext' (fun _ => σ.naturality _) fun m =>
    (PseudoDoubleCategory.vcomp_heq_vcomp (H.mapCell (τ.appLoose m))
      (σ.appLoose (G.mapLoose m)) rfl rfl (σ.naturality _) (σ.naturality _)).trans
      (heq_of_eq (σ.naturality_cell (τ.appLoose m)))

/-- Horizontal composition sends two identity prelax tight transformations to the identity
transformation of the composite functor. -/
@[simp]
theorem id_hcomp_id (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K) :
    hcomp (𝟙 F) (𝟙 G) = 𝟙 (F.comp G) := by
  simp [hcomp_def]

/-- Interchange law for horizontal and vertical composition of prelax tight transformations. -/
theorem hcomp_comp {F G G' : PrelaxDoubleFunctor D E} {H K K' : PrelaxDoubleFunctor E L}
    (τ : F ⟶ G) (τ' : G ⟶ G') (σ : H ⟶ K) (σ' : K ⟶ K') :
    hcomp (τ ≫ τ') (σ ≫ σ') = hcomp τ σ ≫ hcomp τ' σ' := by
  simp only [hcomp_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc (whiskerLeft G σ), ← whisker_exchange τ' σ, Category.assoc]

/-- Left whiskering by `PrelaxDoubleFunctor.id D` agrees with `τ` after `eqToHom` endpoint
transport along `PrelaxDoubleFunctor.id_comp`. -/
theorem id_whiskerLeft {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerLeft (PrelaxDoubleFunctor.id D) τ =
      eqToHom (PrelaxDoubleFunctor.id_comp F) ≫ τ ≫ eqToHom (PrelaxDoubleFunctor.id_comp G).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr
    (hext (PrelaxDoubleFunctor.id_comp F) (PrelaxDoubleFunctor.id_comp G)
      (fun _ => HEq.rfl) fun _ => HEq.rfl)

/-- Right whiskering by `PrelaxDoubleFunctor.id E` agrees with `τ` after `eqToHom` endpoint
transport along `PrelaxDoubleFunctor.comp_id`. -/
theorem whiskerRight_id {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerRight τ (PrelaxDoubleFunctor.id E) =
      eqToHom (PrelaxDoubleFunctor.comp_id F) ≫ τ ≫ eqToHom (PrelaxDoubleFunctor.comp_id G).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr
    (hext (PrelaxDoubleFunctor.comp_id F) (PrelaxDoubleFunctor.comp_id G)
      (fun _ => HEq.rfl) fun _ => HEq.rfl)

/-- Left whiskering by `F.comp G` agrees with iterated left whiskering
`whiskerLeft F (whiskerLeft G τ)` after `eqToHom` endpoint transport along
`PrelaxDoubleFunctor.comp_assoc`. -/
theorem comp_whiskerLeft (F : PrelaxDoubleFunctor D E) (G : PrelaxDoubleFunctor E K)
    {H H' : PrelaxDoubleFunctor K L} (τ : H ⟶ H') :
    whiskerLeft (F.comp G) τ =
      eqToHom (PrelaxDoubleFunctor.comp_assoc F G H) ≫
        whiskerLeft F (whiskerLeft G τ) ≫
          eqToHom (PrelaxDoubleFunctor.comp_assoc F G H').symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr
    (hext (PrelaxDoubleFunctor.comp_assoc F G H) (PrelaxDoubleFunctor.comp_assoc F G H')
      (fun _ => HEq.rfl) fun _ => HEq.rfl)

/-- Right whiskering by `G.comp H` agrees with iterated right whiskering
`whiskerRight (whiskerRight τ G) H` after `eqToHom` endpoint transport along
`PrelaxDoubleFunctor.comp_assoc`. -/
theorem whiskerRight_comp {F F' : PrelaxDoubleFunctor D E} (τ : F ⟶ F')
    (G : PrelaxDoubleFunctor E K) (H : PrelaxDoubleFunctor K L) :
    whiskerRight τ (G.comp H) =
      eqToHom (PrelaxDoubleFunctor.comp_assoc F G H).symm ≫
        whiskerRight (whiskerRight τ G) H ≫
          eqToHom (PrelaxDoubleFunctor.comp_assoc F' G H) :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr
    (hext (PrelaxDoubleFunctor.comp_assoc F G H).symm
      (PrelaxDoubleFunctor.comp_assoc F' G H).symm (fun _ => HEq.rfl) fun _ => HEq.rfl)

/-- Right whiskering `whiskerLeft F τ` by `H` agrees with left whiskering `whiskerRight τ H` by `F`
after `eqToHom` endpoint transport along `PrelaxDoubleFunctor.comp_assoc`. -/
theorem whisker_assoc (F : PrelaxDoubleFunctor D E)
    {G G' : PrelaxDoubleFunctor E K} (τ : G ⟶ G') (H : PrelaxDoubleFunctor K L) :
    whiskerRight (whiskerLeft F τ) H =
      eqToHom (PrelaxDoubleFunctor.comp_assoc F G H) ≫
        whiskerLeft F (whiskerRight τ H) ≫
          eqToHom (PrelaxDoubleFunctor.comp_assoc F G' H).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr
    (hext (PrelaxDoubleFunctor.comp_assoc F G H) (PrelaxDoubleFunctor.comp_assoc F G' H)
      (fun _ => HEq.rfl) fun _ => HEq.rfl)

end

/-! ### Induced natural transformation on loose arrows -/

section LooseArrow

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

/-- The natural transformation `F.mapLooseArrow ⟶ G.mapLooseArrow` induced by a prelax tight
transformation `τ : F ⟶ G`. -/
-- Exposed so `τ.toLooseArrowNatTrans.app X` reduces in `LooseArrow` naturality/ext proofs.
@[expose] def toLooseArrowNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    F.mapLooseArrow ⟶ G.mapLooseArrow where
  app X := ⟨τ.app X.src, τ.app X.tgt, τ.appLoose X.loose⟩
  naturality _ _ φ := by
    refine LooseArrow.Hom.ext' ?_ ?_ ?_
    · rw [LooseArrow.comp_left, LooseArrow.comp_left]
      exact τ.naturality φ.left
    · rw [LooseArrow.comp_right, LooseArrow.comp_right]
      exact τ.naturality φ.right
    · exact (PseudoDoubleCategory.vcomp_heq_vcomp (F.mapCell φ.cell) (τ.appLoose _)
        rfl rfl (τ.naturality φ.left) (τ.naturality φ.right)).trans
        (heq_of_eq (τ.naturality_cell φ.cell))

@[simp]
theorem toLooseArrowNatTrans_app {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (X : LooseArrow D) :
    τ.toLooseArrowNatTrans.app X = ⟨τ.app X.src, τ.app X.tgt, τ.appLoose X.loose⟩ := (rfl)

@[simp]
theorem id_toLooseArrowNatTrans (F : PrelaxDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toLooseArrowNatTrans = 𝟙 F.mapLooseArrow := by
  ext X
  · rfl
  · rfl
  · exact Cell.cast_rfl _

@[simp]
theorem comp_toLooseArrowNatTrans {F G H : PrelaxDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toLooseArrowNatTrans = τ.toLooseArrowNatTrans ≫ σ.toLooseArrowNatTrans := by
  ext X
  · rfl
  · rfl
  · exact Cell.cast_rfl _

/-- The induced natural transformation on loose arrows commutes with left whiskering after
transporting both endpoints along `PrelaxDoubleFunctor.comp_mapLooseArrow`. -/
@[simp]
theorem whiskerLeft_toLooseArrowNatTrans (F : PrelaxDoubleFunctor D E)
    {G H : PrelaxDoubleFunctor E K} (τ : G ⟶ H) :
    (whiskerLeft F τ).toLooseArrowNatTrans =
      eqToHom (PrelaxDoubleFunctor.comp_mapLooseArrow F G) ≫
        Functor.whiskerLeft F.mapLooseArrow τ.toLooseArrowNatTrans ≫
          eqToHom (PrelaxDoubleFunctor.comp_mapLooseArrow F H).symm := by
  refine NatTrans.ext (funext fun X => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, CategoryTheory.eqToHom_app,
    CategoryTheory.eqToHom_app]
  exact (conj_eqToHom_iff_heq' _ _ _ _).mpr HEq.rfl

/-- The induced natural transformation on loose arrows commutes with right whiskering after
transporting both endpoints along `PrelaxDoubleFunctor.comp_mapLooseArrow`. -/
@[simp]
theorem whiskerRight_toLooseArrowNatTrans {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    (H : PrelaxDoubleFunctor E K) :
    (whiskerRight τ H).toLooseArrowNatTrans =
      eqToHom (PrelaxDoubleFunctor.comp_mapLooseArrow F H) ≫
        Functor.whiskerRight τ.toLooseArrowNatTrans H.mapLooseArrow ≫
          eqToHom (PrelaxDoubleFunctor.comp_mapLooseArrow G H).symm := by
  refine NatTrans.ext (funext fun X => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, CategoryTheory.eqToHom_app,
    CategoryTheory.eqToHom_app]
  exact (conj_eqToHom_iff_heq' _ _ _ _).mpr HEq.rfl

/-- The induced natural transformation on loose arrows commutes with horizontal composition after
transporting both endpoints along `PrelaxDoubleFunctor.comp_mapLooseArrow`. -/
@[simp]
theorem hcomp_toLooseArrowNatTrans {F G : PrelaxDoubleFunctor D E}
    {H I : PrelaxDoubleFunctor E K} (τ : F ⟶ G) (σ : H ⟶ I) :
    (hcomp τ σ).toLooseArrowNatTrans =
      eqToHom (PrelaxDoubleFunctor.comp_mapLooseArrow F H) ≫
        NatTrans.hcomp τ.toLooseArrowNatTrans σ.toLooseArrowNatTrans ≫
          eqToHom (PrelaxDoubleFunctor.comp_mapLooseArrow G I).symm := by
  rw [hcomp_def, comp_toLooseArrowNatTrans, whiskerRight_toLooseArrowNatTrans,
    whiskerLeft_toLooseArrowNatTrans, Functor.NatTrans.hcomp_eq_whiskerRight_comp_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[simp]
theorem toLooseArrowNatTrans_whiskerRight_src {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    Functor.whiskerRight τ.toLooseArrowNatTrans (PseudoDoubleCategory.src E) =
      Functor.whiskerLeft (PseudoDoubleCategory.src D) τ.toNatTrans := by
  ext X
  rfl

@[simp]
theorem toLooseArrowNatTrans_whiskerRight_tgt {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    Functor.whiskerRight τ.toLooseArrowNatTrans (PseudoDoubleCategory.tgt E) =
      Functor.whiskerLeft (PseudoDoubleCategory.tgt D) τ.toNatTrans := by
  ext X
  rfl

/-- A prelax tight transformation is uniquely determined by its induced natural transformation on
categories of loose arrows. -/
theorem toLooseArrowNatTrans_injective {F G : PrelaxDoubleFunctor D E} {τ σ : F ⟶ G}
    (h : τ.toLooseArrowNatTrans = σ.toLooseArrowNatTrans) : τ = σ := by
  have happ : ∀ a : D, τ.app a = σ.app a := fun a => by
    let f : (F.mapLooseArrow ⟶ G.mapLooseArrow) → (F.obj a ⟶ G.obj a) :=
      fun η => (η.app ⟨a, a, looseId a⟩).left
    exact congrArg f h
  refine ext happ fun {a b} m => ?_
  have hm := congrArg (fun η : F.mapLooseArrow ⟶ G.mapLooseArrow => η.app ⟨a, b, m⟩) h
  simp only [toLooseArrowNatTrans_app] at hm
  exact LooseArrow.cell_cast_eq_of_eq hm

end LooseArrow

end PrelaxTightTrans

namespace PrelaxDoubleFunctor

variable (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  (E : Type u₂) [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- The functor sending a prelax double functor to its induced functor on categories of loose
arrows and a tight transformation to its induced natural transformation. -/
-- Exposed so `(toLooseArrowFunctor D E).obj F` reduces to `F.mapLooseArrow` in
-- `toLooseArrowFunctor_map`.
@[expose] def toLooseArrowFunctor :
    PrelaxDoubleFunctor D E ⥤ (LooseArrow D ⥤ LooseArrow E) where
  obj F := F.mapLooseArrow
  map τ := τ.toLooseArrowNatTrans
  map_id F := PrelaxTightTrans.id_toLooseArrowNatTrans F
  map_comp τ σ := PrelaxTightTrans.comp_toLooseArrowNatTrans τ σ

@[simp]
theorem toLooseArrowFunctor_obj (F : PrelaxDoubleFunctor D E) :
    (toLooseArrowFunctor D E).obj F = F.mapLooseArrow := (rfl)

@[simp]
theorem toLooseArrowFunctor_map {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    (toLooseArrowFunctor D E).map τ = τ.toLooseArrowNatTrans := (rfl)

/-- `toLooseArrowFunctor D E` is faithful: tight transformations are determined by their action on
loose arrows. -/
instance toLooseArrowFunctor_faithful : (toLooseArrowFunctor D E).Faithful where
  map_injective h := PrelaxTightTrans.toLooseArrowNatTrans_injective h

end PrelaxDoubleFunctor

/-! ### Invertibility characterization -/

namespace PrelaxTightTrans

section Iso

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Equal prelax tight transformations have equal loose component cells after transporting their
tight frames. -/
theorem congr_appLoose {F G : PrelaxDoubleFunctor D E} {τ σ : F ⟶ G}
    (h : τ = σ) {a b : D} (m : Loose a b) :
    (τ.appLoose m).cast (congrArg (fun η : F ⟶ G => η.app a) h)
      (congrArg (fun η : F ⟶ G => η.app b) h) = σ.appLoose m :=
  LooseArrow.cell_cast_eq_of_eq
    (congrArg (fun η : F ⟶ G => η.toLooseArrowNatTrans.app ⟨a, b, m⟩) h)

/-- Every tight component of an isomorphism of prelax tight transformations is an isomorphism. -/
instance isIso_app {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] (a : D) :
    IsIso (τ.app a) :=
  inferInstanceAs (IsIso (((PrelaxDoubleFunctor.toTightFunctor D E).map τ).app a))

/-- The tight component of the inverse of a prelax tight transformation equals the inverse of its
tight component. -/
@[simp]
theorem inv_app {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ] (a : D) :
    (inv τ).app a = inv (τ.app a) := by
  have h := NatTrans.congr_app ((PrelaxDoubleFunctor.toTightFunctor D E).map_inv τ) a
  rw [NatIso.isIso_inv_app] at h
  exact h

/-- Every loose component cell of an isomorphism of prelax tight transformations is invertible. -/
instance isIsoCell_appLoose {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ]
    {a b : D} (m : Loose a b) : IsIsoCell (τ.appLoose m) := by
  have : IsIso (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩) :=
    NatIso.isIso_app_of_isIso ((PrelaxDoubleFunctor.toLooseArrowFunctor D E).map τ) ⟨a, b, m⟩
  exact LooseArrow.isIsoCell_cell (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩)

/-- The loose component cell of `inv τ`, transported along `inv_app τ a` and `inv_app τ b` from
tight frames `(inv τ).app a` and `(inv τ).app b` to `inv (τ.app a)` and `inv (τ.app b)`, equals
`invCell (τ.appLoose m)`. -/
@[simp]
theorem inv_appLoose_cast {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) [IsIso τ]
    {a b : D} (m : Loose a b) :
    ((inv τ).appLoose m).cast (inv_app τ a) (inv_app τ b) = invCell (τ.appLoose m) := by
  have : IsIso τ.toLooseArrowNatTrans :=
    (PrelaxDoubleFunctor.toLooseArrowFunctor D E).map_isIso τ
  have : IsIso (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩) :=
    NatIso.isIso_app_of_isIso τ.toLooseArrowNatTrans ⟨a, b, m⟩
  have hinv : (inv τ).toLooseArrowNatTrans.app ⟨a, b, m⟩ =
      inv (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩) :=
    (NatTrans.congr_app ((PrelaxDoubleFunctor.toLooseArrowFunctor D E).map_inv τ)
      ⟨a, b, m⟩).trans (NatIso.isIso_inv_app τ.toLooseArrowNatTrans ⟨a, b, m⟩)
  have hcell := LooseArrow.cell_cast_eq_of_eq hinv
  have hcast := LooseArrow.inv_cell_cast (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩)
  have h := (congrArg (Cell.cast · (LooseArrow.inv_left _) (LooseArrow.inv_right _))
    hcell).trans hcast
  rw [Cell.cast_cast] at h
  exact h

/-- Construct the componentwise inverse of a prelax tight transformation whose tight components
are isomorphisms and whose loose components are invertible cells. -/
-- Exposed so `(invOfIsIsoAppOfIsIsoCell τ).app` reduces in dependent cell types.
@[expose] noncomputable def invOfIsIsoAppOfIsIsoCell {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    G ⟶ F where
  app a := inv (τ.app a)
  naturality _ _ f := (NatTrans.naturality_inv τ.toNatTrans f).symm
  appLoose m := invCell (τ.appLoose m)
  naturality_cell {a b c d m n f g} α := by
    let φ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩ := ⟨f, g, α⟩
    have : ∀ X : LooseArrow D, IsIso (τ.toLooseArrowNatTrans.app X) := fun X =>
      @LooseArrow.isIso_of_isIsoCell _ _ _ _ _ (τ.toLooseArrowNatTrans.app X)
        (inferInstanceAs (IsIso (τ.app X.src))) (inferInstanceAs (IsIso (τ.app X.tgt)))
        (inferInstanceAs (IsIsoCell (τ.appLoose X.loose)))
    have h := congrArg
      (Cell.cast ·
        (congrArg (· ≫ (F.mapLooseArrow.map φ).left)
          (LooseArrow.inv_left (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩)))
        (congrArg (· ≫ (F.mapLooseArrow.map φ).right)
          (LooseArrow.inv_right (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩))))
      (LooseArrow.cell_cast_eq_of_eq (NatTrans.naturality_inv τ.toLooseArrowNatTrans φ).symm)
    rw [Cell.cast_cast, LooseArrow.comp_cell, LooseArrow.comp_cell,
      PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.cast_vcomp,
      ← PseudoDoubleCategory.vcomp_cast_right _ _ (LooseArrow.inv_left _) (LooseArrow.inv_right _),
      ← PseudoDoubleCategory.vcomp_cast_left _ _ (LooseArrow.inv_left _) (LooseArrow.inv_right _),
      LooseArrow.inv_cell_cast, LooseArrow.inv_cell_cast] at h
    exact h

@[simp]
theorem invOfIsIsoAppOfIsIsoCell_app {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] (a : D) :
    (invOfIsIsoAppOfIsIsoCell τ).app a = inv (τ.app a) := (rfl)

@[simp]
theorem invOfIsIsoAppOfIsIsoCell_appLoose {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)]
    {a b : D} (m : Loose a b) :
    (invOfIsIsoAppOfIsIsoCell τ).appLoose m = invCell (τ.appLoose m) := (rfl)

/-- A prelax tight transformation is an isomorphism if every tight component is an isomorphism and
every loose component cell is invertible. -/
theorem isIso_of_isIso_app_of_isIsoCell_appLoose {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    IsIso τ := by
  refine ⟨⟨invOfIsIsoAppOfIsIsoCell τ, ?_, ?_⟩⟩
  · exact ext' (fun a => IsIso.hom_inv_id (τ.app a)) fun m =>
      (PseudoDoubleCategory.vcomp_heq_vcomp (τ.appLoose m) (invCell (τ.appLoose m))
        rfl rfl (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)).trans
        (heq_of_eq (vcomp_invCell (τ.appLoose m)))
  · exact ext' (fun a => IsIso.inv_hom_id (τ.app a)) fun m =>
      (PseudoDoubleCategory.vcomp_heq_vcomp (invCell (τ.appLoose m)) (τ.appLoose m)
        rfl rfl (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)).trans
        (heq_of_eq (invCell_vcomp (τ.appLoose m)))

/-- A prelax tight transformation is an isomorphism iff every tight component is an isomorphism and
every loose component cell is invertible. -/
theorem isIso_iff {F G : PrelaxDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ ↔ ∃ (_ : ∀ a : D, IsIso (τ.app a)), ∀ {a b : D} (m : Loose a b),
      IsIsoCell (τ.appLoose m) :=
  ⟨fun _ => ⟨fun _ => inferInstance, fun _ => inferInstance⟩,
    fun ⟨_, _⟩ => isIso_of_isIso_app_of_isIsoCell_appLoose τ⟩

end Iso

end PrelaxTightTrans

namespace PrelaxDoubleFunctor

variable (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  (E : Type u₂) [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- `toLooseArrowFunctor D E` reflects isomorphisms: a prelax tight transformation is an
isomorphism if its induced natural transformation on loose arrows is an isomorphism. -/
instance toLooseArrowFunctor_reflectsIsomorphisms :
    (toLooseArrowFunctor D E).ReflectsIsomorphisms where
  reflects {F G} τ h := by
    have : IsIso τ.toLooseArrowNatTrans := h
    have htight : ∀ a : D, IsIso (τ.app a) := fun a =>
      ((LooseArrow.isIso_iff (τ.toLooseArrowNatTrans.app ⟨a, a, looseId a⟩)).mp
        inferInstance).1
    have hcell : ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m) := fun {a b} m =>
      ((LooseArrow.isIso_iff (τ.toLooseArrowNatTrans.app ⟨a, b, m⟩)).mp
        inferInstance).2.2
    exact PrelaxTightTrans.isIso_of_isIso_app_of_isIsoCell_appLoose τ

end PrelaxDoubleFunctor

end TauCeti
