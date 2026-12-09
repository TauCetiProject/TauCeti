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
`F G : PseudoDoubleFunctor D E` is defined as a lax tight transformation `LaxTightTrans F.toLax
G.toLax` between their underlying lax double functors, so extensionality, `id`, `vcomp`, and
`invOfComponents` (with `vcomp_invOfComponents` and `invOfComponents_vcomp`) from
`TauCeti.LaxTightTrans` apply directly. Equivalently, via `toOplaxEquiv`, it is an oplax tight
transformation `OplaxTightTrans F.toOplax G.toOplax`. Identity/composition simp lemmas and
isomorphism characterizations stated in terms of morphisms in the `PseudoDoubleFunctor D E`
category are provided directly on `PseudoDoubleFunctor` and `PseudoTightTrans` by transporting along
`forgetToLax` and `forgetToPrelax`.

## Main declarations

* `TauCeti.PseudoTightTrans`: abbreviation for `LaxTightTrans F.toLax G.toLax`, with conversions
  `toOplax`, `ofOplax`, and `toOplaxEquiv`.
* `TauCeti.PseudoDoubleFunctor.instCategory`: the `Category` instance on `PseudoDoubleFunctor D E`,
  with forgetful functors `forgetToLax`, `forgetToOplax`, and `forgetToPrelax`.
* `TauCeti.PseudoTightTrans.whiskerLeft`, `TauCeti.PseudoTightTrans.whiskerRight`,
  `TauCeti.PseudoTightTrans.hcomp`, and `TauCeti.PseudoTightTrans.hcomp_vcomp`: whiskering,
  horizontal composition, and the interchange law.
* `TauCeti.PseudoTightTrans.isIso_iff` and
  `TauCeti.PseudoTightTrans.isIso_iff_isIso_toLooseArrowNatTrans`: isomorphism characterizations in
  terms of tight and loose components and the induced natural transformation on loose arrows.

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
defined directly as a lax tight transformation between their underlying lax double functors
(equivalently, an oplax tight transformation between `F.toOplax` and `G.toOplax` via
`PseudoTightTrans.toOplaxEquiv`). -/
abbrev PseudoTightTrans
    {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    (F G : PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E) :=
  LaxTightTrans F.toLax G.toLax

namespace PseudoTightTrans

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
  mapUnit_vcomp a := by
    have h := τ.vcomp_mapUnit a
    simp only [PseudoDoubleFunctor.toOplax_mapUnit, ← CellIso.symm_hom] at h
    have hinv := (CellIso.inv_naturality (F.mapUnit a).symm (G.mapUnit a).symm
      (τ.appLoose (looseId a)) (unitCell (τ.app a)) h).symm
    simp only [CellIso.symm_inv, ← PseudoDoubleFunctor.toLax_mapUnit] at hinv
    exact hinv
  mapComp_vcomp m n := by
    have h := τ.vcomp_mapComp m n
    simp only [PseudoDoubleFunctor.toOplax_mapComp, ← CellIso.symm_hom] at h
    have hinv := (CellIso.inv_naturality (F.mapComp m n).symm (G.mapComp m n).symm
      (τ.appLoose (m ⊙ n)) (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
      h).symm
    simp only [CellIso.symm_inv, ← PseudoDoubleFunctor.toLax_mapComp] at hinv
    exact hinv

@[simp]
theorem toOplax_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G) :
    τ.toOplax.toPrelaxTightTrans = τ.toPrelaxTightTrans := (rfl)

@[simp]
theorem ofOplax_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E}
    (τ : OplaxTightTrans F.toOplax G.toOplax) :
    (ofOplax τ).toPrelaxTightTrans = τ.toPrelaxTightTrans := (rfl)

@[simp]
theorem toOplax_ofOplax {F G : PseudoDoubleFunctor D E} (τ : OplaxTightTrans F.toOplax G.toOplax) :
    (ofOplax τ).toOplax = τ :=
  OplaxTightTrans.ext_toPrelax rfl

@[simp]
theorem ofOplax_toOplax {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G) :
    ofOplax (toOplax τ) = τ :=
  LaxTightTrans.ext_toPrelax rfl

/-- Equivalence between tight transformations of pseudo double functors and oplax tight
transformations between their underlying oplax double functors. -/
@[expose, simps]
def toOplaxEquiv (F G : PseudoDoubleFunctor D E) :
    PseudoTightTrans F G ≃ OplaxTightTrans F.toOplax G.toOplax where
  toFun := toOplax
  invFun := ofOplax
  left_inv := ofOplax_toOplax
  right_inv := toOplax_ofOplax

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
  id F := LaxTightTrans.id F.toLax
  comp τ σ := τ.vcomp σ
  id_comp {X Y} τ :=
    Category.id_comp (obj := LaxDoubleFunctor D E) (X := X.toLax) (Y := Y.toLax) τ
  comp_id {X Y} τ :=
    Category.comp_id (obj := LaxDoubleFunctor D E) (X := X.toLax) (Y := Y.toLax) τ
  assoc {W X Y Z} τ σ ρ := Category.assoc (obj := LaxDoubleFunctor D E)
    (W := W.toLax) (X := X.toLax) (Y := Y.toLax) (Z := Z.toLax) τ σ ρ

/-- Two morphisms of pseudo double functors are equal when their tight components agree and
their loose component cells agree after frame transport. -/
@[ext (iff := false)]
theorem hom_ext {F G : PseudoDoubleFunctor D E} {τ σ : F ⟶ G}
    (happ : ∀ a : D, τ.app a = σ.app a)
    (hloose : ∀ {a b : D} (m : Loose a b),
      (τ.appLoose m).cast (happ a) (happ b) = σ.appLoose m) :
    τ = σ :=
  LaxTightTrans.ext happ hloose

@[simp]
theorem id_toPrelaxTightTrans (F : PseudoDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toPrelaxTightTrans = 𝟙 F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem comp_toPrelaxTightTrans {F G H : PseudoDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toPrelaxTightTrans = τ.toPrelaxTightTrans.vcomp σ.toPrelaxTightTrans := (rfl)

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

/-- The forgetful functor from pseudo double functors to lax double functors. -/
-- Exposed so `obj` and `map` reduce in dependent types of `forgetToLax_map`.
@[expose] def forgetToLax :
    PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      LaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E where
  obj F := F.toLax
  map τ := τ

@[simp]
theorem forgetToLax_obj (F : PseudoDoubleFunctor D E) :
    (forgetToLax D E).obj F = F.toLax := (rfl)

@[simp]
theorem forgetToLax_map {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    (forgetToLax D E).map τ = τ := (rfl)

/-- `forgetToLax` is fully faithful. -/
def fullyFaithfulForgetToLax : (forgetToLax D E).FullyFaithful where
  preimage τ := τ

instance : (forgetToLax D E).Full := (fullyFaithfulForgetToLax D E).full

instance : (forgetToLax D E).Faithful := (fullyFaithfulForgetToLax D E).faithful

/-- The forgetful functor from pseudo double functors to oplax double functors. -/
-- Exposed so `obj` and `map` reduce in dependent types of `forgetToOplax_map`.
@[expose] def forgetToOplax :
    PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      OplaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E where
  obj F := F.toOplax
  map τ := PseudoTightTrans.toOplax τ
  map_id _ := OplaxTightTrans.ext_toPrelax rfl
  map_comp _ _ := OplaxTightTrans.ext_toPrelax rfl

@[simp]
theorem forgetToOplax_obj (F : PseudoDoubleFunctor D E) :
    (forgetToOplax D E).obj F = F.toOplax := (rfl)

@[simp]
theorem forgetToOplax_map {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    (forgetToOplax D E).map τ = PseudoTightTrans.toOplax τ := (rfl)

/-- `forgetToOplax` is fully faithful. -/
def fullyFaithfulForgetToOplax : (forgetToOplax D E).FullyFaithful where
  preimage τ := PseudoTightTrans.ofOplax τ
  map_preimage _ := OplaxTightTrans.ext_toPrelax rfl
  preimage_map _ := LaxTightTrans.ext_toPrelax rfl

instance : (forgetToOplax D E).Full := (fullyFaithfulForgetToOplax D E).full

instance : (forgetToOplax D E).Faithful := (fullyFaithfulForgetToOplax D E).faithful

/-- The forgetful functor from pseudo double functors to prelax double functors. -/
-- Exposed so `obj` and `map` reduce in dependent types of `forgetToPrelax_map`.
@[expose] def forgetToPrelax :
    PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      PrelaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E :=
  forgetToLax D E ⋙ LaxDoubleFunctor.forgetToPrelax D E

@[simp]
theorem forgetToPrelax_obj (F : PseudoDoubleFunctor D E) :
    (forgetToPrelax D E).obj F = F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem forgetToPrelax_map {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    (forgetToPrelax D E).map τ = τ.toPrelaxTightTrans := (rfl)

instance : (forgetToPrelax D E).Faithful :=
  inferInstanceAs (forgetToLax D E ⋙ LaxDoubleFunctor.forgetToPrelax D E).Faithful

instance : (forgetToPrelax D E).ReflectsIsomorphisms :=
  inferInstanceAs (forgetToLax D E ⋙ LaxDoubleFunctor.forgetToPrelax D E).ReflectsIsomorphisms

end

end PseudoDoubleFunctor

namespace PseudoTightTrans

section Whisker

variable {C : Type u₀} [Category.{v₀} C] [PseudoDoubleCategory.{u₀, v₀, w₀, x₀} C]
  {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]

-- `(H.comp F).toLax` and `H.toLax.comp F.toLax` agree definitionally on their underlying
-- `PrelaxDoubleFunctor` (`PseudoDoubleFunctor.toLax_toPrelaxDoubleFunctor`,
-- `PseudoDoubleFunctor.comp_toPrelaxDoubleFunctor`, and
-- `LaxDoubleFunctor.comp_toPrelaxDoubleFunctor`), whereas their `mapUnit`/`mapComp` fields agree
-- only propositionally (`PseudoDoubleFunctor.comp_toLax`). These helpers transport the lax
-- coherence fields across `comp_toLax`, and are invoked inside `by` blocks in
-- `whiskerLeft`/`whiskerRight` because `@[expose]` term bodies cannot reference `private` lemmas.
private theorem mapUnit_vcomp_of_eq {F F' G G' : LaxDoubleFunctor D E}
    (hF : F = F') (hG : G = G')
    (τ₀ : PrelaxTightTrans F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (τ : LaxTightTrans F' G') (hτ : HEq τ₀ τ.toPrelaxTightTrans) (a : D) :
    PseudoDoubleCategoryStruct.vcomp (F.mapUnit a) (τ₀.appLoose (looseId a))
        (Category.id_comp _) (Category.id_comp _) =
      PseudoDoubleCategoryStruct.vcomp (unitCell (τ₀.app a)) (G.mapUnit a)
        (Category.comp_id _) (Category.comp_id _) := by
  subst hF hG
  cases eq_of_heq hτ
  exact τ.mapUnit_vcomp a

private theorem mapComp_vcomp_of_eq {F F' G G' : LaxDoubleFunctor D E}
    (hF : F = F') (hG : G = G')
    (τ₀ : PrelaxTightTrans F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (τ : LaxTightTrans F' G') (hτ : HEq τ₀ τ.toPrelaxTightTrans)
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    PseudoDoubleCategoryStruct.vcomp (F.mapComp m n) (τ₀.appLoose (m ⊙ n))
        (Category.id_comp _) (Category.id_comp _) =
      PseudoDoubleCategoryStruct.vcomp
        (PseudoDoubleCategoryStruct.hcomp (τ₀.appLoose m) (τ₀.appLoose n)) (G.mapComp m n)
        (Category.comp_id _) (Category.comp_id _) := by
  subst hF hG
  cases eq_of_heq hτ
  exact τ.mapComp_vcomp m n

/-- Left whiskering of a tight transformation of pseudo double functors by a pseudo double
functor. -/
-- Exposed so `whiskerLeft_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def whiskerLeft (H : PseudoDoubleFunctor C D) {F G : PseudoDoubleFunctor D E}
    (τ : PseudoTightTrans F G) : PseudoTightTrans (H.comp F) (H.comp G) where
  toPrelaxTightTrans := PrelaxTightTrans.whiskerLeft H.toPrelaxDoubleFunctor τ.toPrelaxTightTrans
  mapUnit_vcomp := by
    refine mapUnit_vcomp_of_eq (H.comp_toLax F) (H.comp_toLax G) _
      (LaxTightTrans.whiskerLeft H.toLax τ) ?_
    rw [LaxTightTrans.whiskerLeft_toPrelaxTightTrans]
    exact congr_arg_heq (fun L : PrelaxDoubleFunctor C D ↦
      PrelaxTightTrans.whiskerLeft L τ.toPrelaxTightTrans)
      H.toLax_toPrelaxDoubleFunctor.symm
  mapComp_vcomp := by
    refine mapComp_vcomp_of_eq (H.comp_toLax F) (H.comp_toLax G) _
      (LaxTightTrans.whiskerLeft H.toLax τ) ?_
    rw [LaxTightTrans.whiskerLeft_toPrelaxTightTrans]
    exact congr_arg_heq (fun L : PrelaxDoubleFunctor C D ↦
      PrelaxTightTrans.whiskerLeft L τ.toPrelaxTightTrans)
      H.toLax_toPrelaxDoubleFunctor.symm

@[simp]
theorem whiskerLeft_toPrelaxTightTrans (H : PseudoDoubleFunctor C D)
    {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G) :
    (whiskerLeft H τ).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerLeft H.toPrelaxDoubleFunctor τ.toPrelaxTightTrans := (rfl)

@[simp]
theorem whiskerLeft_id (H : PseudoDoubleFunctor C D) (F : PseudoDoubleFunctor D E) :
    whiskerLeft H (LaxTightTrans.id F.toLax) = LaxTightTrans.id (H.comp F).toLax :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.whiskerLeft_id _ _)

@[simp]
theorem whiskerLeft_vcomp (H : PseudoDoubleFunctor C D) {F₁ F₂ F₃ : PseudoDoubleFunctor D E}
    (τ : PseudoTightTrans F₁ F₂) (σ : PseudoTightTrans F₂ F₃) :
    whiskerLeft H (τ.vcomp σ) = (whiskerLeft H τ).vcomp (whiskerLeft H σ) :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.whiskerLeft_vcomp _ _ _)

/-- Right whiskering of a tight transformation of pseudo double functors by a pseudo double
functor. -/
-- Exposed so `whiskerRight_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def whiskerRight {F G : PseudoDoubleFunctor D E} (τ : PseudoTightTrans F G)
    (H : PseudoDoubleFunctor E K) : PseudoTightTrans (F.comp H) (G.comp H) where
  toPrelaxTightTrans := PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor
  mapUnit_vcomp := by
    refine mapUnit_vcomp_of_eq (F.comp_toLax H) (G.comp_toLax H) _
      (LaxTightTrans.whiskerRight τ H.toLax) ?_
    rw [LaxTightTrans.whiskerRight_toPrelaxTightTrans]
    exact congr_arg_heq (fun L : PrelaxDoubleFunctor E K ↦
      PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans L)
      H.toLax_toPrelaxDoubleFunctor.symm
  mapComp_vcomp := by
    refine mapComp_vcomp_of_eq (F.comp_toLax H) (G.comp_toLax H) _
      (LaxTightTrans.whiskerRight τ H.toLax) ?_
    rw [LaxTightTrans.whiskerRight_toPrelaxTightTrans]
    exact congr_arg_heq (fun L : PrelaxDoubleFunctor E K ↦
      PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans L)
      H.toLax_toPrelaxDoubleFunctor.symm

@[simp]
theorem whiskerRight_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E}
    (τ : PseudoTightTrans F G) (H : PseudoDoubleFunctor E K) :
    (whiskerRight τ H).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem whiskerRight_id (F : PseudoDoubleFunctor D E) (H : PseudoDoubleFunctor E K) :
    whiskerRight (LaxTightTrans.id F.toLax) H = LaxTightTrans.id (F.comp H).toLax :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.whiskerRight_id _ _)

@[simp]
theorem whiskerRight_vcomp {F₁ F₂ F₃ : PseudoDoubleFunctor D E}
    (τ : PseudoTightTrans F₁ F₂) (σ : PseudoTightTrans F₂ F₃) (H : PseudoDoubleFunctor E K) :
    whiskerRight (τ.vcomp σ) H = (whiskerRight τ H).vcomp (whiskerRight σ H) :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.whiskerRight_vcomp _ _ _)

/-- Whiskering on the left and on the right of two tight transformations commute up to vertical
composition. -/
theorem whisker_exchange {F₁ G₁ : PseudoDoubleFunctor D E} {F₂ G₂ : PseudoDoubleFunctor E K}
    (τ : PseudoTightTrans F₁ G₁) (σ : PseudoTightTrans F₂ G₂) :
    (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ) =
      (whiskerLeft F₁ σ).vcomp (whiskerRight τ G₂) :=
  LaxTightTrans.ext_toPrelax
    (PrelaxTightTrans.whisker_exchange τ.toPrelaxTightTrans σ.toPrelaxTightTrans)

/-- Horizontal composition of tight transformations of pseudo double functors. -/
-- Exposed so `hcomp_toPrelaxTightTrans` computes in dependent cell types.
@[expose] def hcomp {F₁ G₁ : PseudoDoubleFunctor D E} {F₂ G₂ : PseudoDoubleFunctor E K}
    (τ : PseudoTightTrans F₁ G₁) (σ : PseudoTightTrans F₂ G₂) :
    PseudoTightTrans (F₁.comp F₂) (G₁.comp G₂) :=
  (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ)

theorem hcomp_def {F₁ G₁ : PseudoDoubleFunctor D E} {F₂ G₂ : PseudoDoubleFunctor E K}
    (τ : PseudoTightTrans F₁ G₁) (σ : PseudoTightTrans F₂ G₂) :
    hcomp τ σ = (whiskerRight τ F₂).vcomp (whiskerLeft G₁ σ) := (rfl)

@[simp]
theorem hcomp_toPrelaxTightTrans {F₁ G₁ : PseudoDoubleFunctor D E}
    {F₂ G₂ : PseudoDoubleFunctor E K} (τ : PseudoTightTrans F₁ G₁) (σ : PseudoTightTrans F₂ G₂) :
    (hcomp τ σ).toPrelaxTightTrans =
      PrelaxTightTrans.hcomp τ.toPrelaxTightTrans σ.toPrelaxTightTrans := (rfl)

@[simp]
theorem hcomp_id (F₁ : PseudoDoubleFunctor D E) (F₂ : PseudoDoubleFunctor E K) :
    hcomp (LaxTightTrans.id F₁.toLax) (LaxTightTrans.id F₂.toLax) =
      LaxTightTrans.id (F₁.comp F₂).toLax :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.hcomp_id _ _)

/-- Interchange law between vertical and horizontal composition of tight transformations of pseudo
double functors. -/
theorem hcomp_vcomp {F₁ G₁ H₁ : PseudoDoubleFunctor D E} {F₂ G₂ H₂ : PseudoDoubleFunctor E K}
    (τ₁ : PseudoTightTrans F₁ G₁) (τ₂ : PseudoTightTrans G₁ H₁)
    (σ₁ : PseudoTightTrans F₂ G₂) (σ₂ : PseudoTightTrans G₂ H₂) :
    hcomp (τ₁.vcomp τ₂) (σ₁.vcomp σ₂) = (hcomp τ₁ σ₁).vcomp (hcomp τ₂ σ₂) :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.hcomp_vcomp _ _ _ _)

end Whisker

/-! ### Characterization of isomorphisms -/

section Iso

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {F G : PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E}

/- Note: `LaxTightTrans.invOfComponents`, `vcomp_invOfComponents`, and `invOfComponents_vcomp`
apply directly to `PseudoTightTrans` via the `abbrev`; below we provide the declarations that
depend on `Category (PseudoDoubleFunctor D E)`. -/

instance isIso_app (τ : F ⟶ G) [IsIso τ] (a : D) : IsIso (τ.app a) :=
  inferInstanceAs (IsIso (((PseudoDoubleFunctor.forgetToLax D E).map τ).app a))

instance isIsoCell_appLoose (τ : F ⟶ G) [IsIso τ] {a b : D} (m : Loose a b) :
    IsIsoCell (τ.appLoose m) :=
  inferInstanceAs (IsIsoCell (((PseudoDoubleFunctor.forgetToLax D E).map τ).appLoose m))

/-- A tight transformation of pseudo double functors is an isomorphism if all its tight components
are isomorphisms and all its loose component cells are invertible. -/
theorem isIso_of_components (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    IsIso τ :=
  ⟨⟨τ.invOfComponents, τ.vcomp_invOfComponents, τ.invOfComponents_vcomp⟩⟩

/-- A tight transformation of pseudo double functors is an isomorphism iff all its tight components
are isomorphisms and all its loose component cells are invertible. -/
theorem isIso_iff (τ : F ⟶ G) :
    IsIso τ ↔
      (∀ a : D, IsIso (τ.app a)) ∧
      ∀ {a b : D} (m : Loose a b) [IsIso (τ.app a)] [IsIso (τ.app b)], IsIsoCell (τ.appLoose m) :=
  (isIso_iff_of_reflects_iso τ (PseudoDoubleFunctor.forgetToLax D E)).symm.trans
    (LaxTightTrans.isIso_iff ((PseudoDoubleFunctor.forgetToLax D E).map τ))

/-- A tight transformation of pseudo double functors is an isomorphism iff its induced natural
transformation on categories of loose arrows is a natural isomorphism. -/
theorem isIso_iff_isIso_toLooseArrowNatTrans (τ : F ⟶ G) :
    IsIso τ ↔ IsIso τ.toLooseArrowNatTrans :=
  (isIso_iff_of_reflects_iso τ (PseudoDoubleFunctor.forgetToLax D E)).symm.trans
    (LaxTightTrans.isIso_iff_isIso_toLooseArrowNatTrans
      ((PseudoDoubleFunctor.forgetToLax D E).map τ))

@[simp]
theorem inv_app (τ : F ⟶ G) [IsIso τ] (a : D) :
    (inv τ).app a = inv (τ.app a) :=
  PrelaxTightTrans.map_inv_app (PseudoDoubleFunctor.forgetToPrelax D E) τ a

@[simp]
theorem inv_appLoose_cast (τ : F ⟶ G) [IsIso τ] {a b : D} (m : Loose a b) :
    ((inv τ).appLoose m).cast (inv_app τ a) (inv_app τ b) = invCell (τ.appLoose m) :=
  PrelaxTightTrans.map_inv_appLoose_cast (PseudoDoubleFunctor.forgetToPrelax D E) τ m

end Iso

end PseudoTightTrans

end TauCeti
