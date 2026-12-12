/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Oplax

/-!
# Tight transformations of pseudo double functors

A tight transformation between pseudo double functors `F G : PseudoDoubleFunctor D E` is a lax
tight transformation between their underlying lax double functors `F.toLax` and `G.toLax`. The
forgetful functor `PseudoDoubleFunctor.toLaxFunctor` is fully faithful, so categorical operations
and isomorphisms transfer directly from the lax setting. Because the comparison cells of pseudo
double functors are globular isomorphisms, `PseudoDoubleFunctor.tightTransEquivOplax` lets users
switch freely between lax and oplax tight transformations (`OplaxTightTrans F.toOplax G.toOplax`).

## Main declarations

* `TauCeti.PseudoDoubleFunctor.category`, `TauCeti.PseudoDoubleFunctor.toLaxFunctor`, and
  `TauCeti.PseudoDoubleFunctor.fullyFaithfulToLaxFunctor`: the category structure on
  `PseudoDoubleFunctor D E` and its fully faithful embedding into `LaxDoubleFunctor D E`.
* `TauCeti.PseudoDoubleFunctor.tightTransEquivOplax`, `TauCeti.PseudoDoubleFunctor.toOplaxFunctor`,
  and `TauCeti.PseudoDoubleFunctor.fullyFaithfulToOplaxFunctor`: the equivalence between lax and
  oplax tight transformations between pseudo double functors and its fully faithful embedding into
  `OplaxDoubleFunctor D E`.
* `TauCeti.PseudoDoubleFunctor.whiskerLeft`, `TauCeti.PseudoDoubleFunctor.whiskerRight`, and
  `TauCeti.PseudoDoubleFunctor.hcomp`: whiskering and horizontal composition satisfying interchange
  (`hcomp_comp`) and strict 2-categorical coherence laws.
* `TauCeti.PseudoDoubleFunctor.isIso_iff` and `TauCeti.PseudoDoubleFunctor.isoOfComponents`: a
  tight transformation between pseudo double functors is an isomorphism iff all tight components are
  isomorphisms and all loose component cells are invertible.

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

namespace PseudoDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-! ### Category of pseudo double functors -/

/-- The category of pseudo double functors and tight transformations. -/
instance category :
    Category.{max u₁ w₁ v₂ x₂} (PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E) where
  Hom F G := LaxTightTrans F.toLax G.toLax
  id F := LaxTightTrans.id F.toLax
  comp τ σ := LaxTightTrans.comp τ σ
  id_comp τ := @Category.id_comp (LaxDoubleFunctor D E) _ _ _ τ
  comp_id τ := @Category.comp_id (LaxDoubleFunctor D E) _ _ _ τ
  assoc τ σ ρ := @Category.assoc (LaxDoubleFunctor D E) _ _ _ _ _ τ σ ρ

@[simp]
theorem id_toPrelaxTightTrans (F : PseudoDoubleFunctor D E) :
    (𝟙 F : F ⟶ F).toPrelaxTightTrans = 𝟙 F.toPrelaxDoubleFunctor :=
  (rfl)

@[simp]
theorem comp_toPrelaxTightTrans {F G H : PseudoDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).toPrelaxTightTrans =
      @CategoryStruct.comp (PrelaxDoubleFunctor D E) _ _ _ _
        τ.toPrelaxTightTrans σ.toPrelaxTightTrans :=
  (rfl)

@[simp]
theorem eqToHom_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E} (h : F = G) :
    (eqToHom h : F ⟶ G).toPrelaxTightTrans =
      eqToHom (congrArg PseudoDoubleFunctor.toPrelaxDoubleFunctor h) := by
  subst h
  rfl

variable (D E) in
/-- The forgetful functor embedding pseudo double functors into lax double functors as the identity
on tight transformations. -/
@[expose, implicit_reducible] def toLaxFunctor :
    PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      LaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E where
  obj F := F.toLax
  map τ := τ
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem toLaxFunctor_obj (F : PseudoDoubleFunctor D E) :
    (toLaxFunctor D E).obj F = F.toLax :=
  (rfl)

@[simp]
theorem toLaxFunctor_map {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    (toLaxFunctor D E).map τ = τ :=
  (rfl)

variable (D E) in
/-- `toLaxFunctor` is fully faithful, with identity preimage on morphisms. -/
@[expose] def fullyFaithfulToLaxFunctor : (toLaxFunctor D E).FullyFaithful where
  preimage τ := τ

@[simp]
theorem fullyFaithfulToLaxFunctor_preimage {F G : PseudoDoubleFunctor D E}
    (τ : (toLaxFunctor D E).obj F ⟶ (toLaxFunctor D E).obj G) :
    (fullyFaithfulToLaxFunctor D E).preimage τ = τ :=
  (rfl)

instance : (toLaxFunctor D E).Full :=
  (fullyFaithfulToLaxFunctor D E).full

instance : (toLaxFunctor D E).Faithful :=
  (fullyFaithfulToLaxFunctor D E).faithful

/-! ### Equivalence with oplax tight transformations -/

/-- View a tight transformation between pseudo double functors as an oplax tight transformation
between their underlying oplax double functors. -/
def tightTransToOplax {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    OplaxTightTrans F.toOplax G.toOplax where
  __ := τ.toPrelaxTightTrans
  mapUnit_compat a :=
    GlobularIso.inv_naturality (F.mapUnit a) (G.mapUnit a) (unitCell (τ.app a))
      (τ.appLoose (looseId a)) (τ.mapUnit_compat a).symm
  mapComp_compat m n :=
    GlobularIso.inv_naturality (F.mapComp m n) (G.mapComp m n)
      (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n)) (τ.appLoose (m ⊙ n))
      (τ.mapComp_compat m n).symm

/-- View an oplax tight transformation between underlying oplax double functors of pseudo double
functors as a tight transformation between pseudo double functors. -/
def tightTransOfOplax {F G : PseudoDoubleFunctor D E}
    (τ : OplaxTightTrans F.toOplax G.toOplax) : F ⟶ G where
  __ := τ.toPrelaxTightTrans
  mapUnit_compat a := by
    have hm := τ.mapUnit_compat a
    dsimp only [toOplax] at hm
    rw [← CellIso.symm_hom (F.mapUnit a), ← CellIso.symm_hom (G.mapUnit a)] at hm
    have h := (GlobularIso.inv_naturality (F.mapUnit a).symm (G.mapUnit a).symm
      (τ.appLoose (looseId a) :
        Cell (F.mapLoose (looseId a)) (G.mapLoose (looseId a)) (τ.app a) (τ.app a))
      (unitCell (τ.app a)) hm).symm
    simp only [CellIso.symm_inv] at h
    exact h
  mapComp_compat m n := by
    have hm := τ.mapComp_compat m n
    dsimp only [toOplax] at hm
    rw [← CellIso.symm_hom (F.mapComp m n), ← CellIso.symm_hom (G.mapComp m n)] at hm
    have h := (GlobularIso.inv_naturality (F.mapComp m n).symm (G.mapComp m n).symm
      (τ.appLoose (m ⊙ n) :
        Cell (F.mapLoose (m ⊙ n)) (G.mapLoose (m ⊙ n)) (τ.app _) (τ.app _))
      (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n)) hm).symm
    simp only [CellIso.symm_inv] at h
    exact h

@[simp]
theorem tightTransToOplax_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    (tightTransToOplax τ).toPrelaxTightTrans = τ.toPrelaxTightTrans :=
  (rfl)

@[simp]
theorem tightTransOfOplax_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E}
    (τ : OplaxTightTrans F.toOplax G.toOplax) :
    (tightTransOfOplax τ).toPrelaxTightTrans = τ.toPrelaxTightTrans :=
  (rfl)

/-- For pseudo double functors, lax and oplax compatibility for a tight transformation are
equivalent. -/
def tightTransEquivOplax {F G : PseudoDoubleFunctor D E} :
    (F ⟶ G) ≃ OplaxTightTrans F.toOplax G.toOplax where
  toFun := tightTransToOplax
  invFun := tightTransOfOplax
  left_inv _ := LaxTightTrans.ext_toPrelax rfl
  right_inv _ := OplaxTightTrans.ext_toPrelax rfl

@[simp]
theorem tightTransEquivOplax_apply {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    tightTransEquivOplax τ = tightTransToOplax τ :=
  (rfl)

@[simp]
theorem tightTransEquivOplax_symm_apply {F G : PseudoDoubleFunctor D E}
    (τ : OplaxTightTrans F.toOplax G.toOplax) :
    tightTransEquivOplax.symm τ = tightTransOfOplax τ :=
  (rfl)

@[simp]
theorem tightTransToOplax_tightTransOfOplax {F G : PseudoDoubleFunctor D E}
    (τ : OplaxTightTrans F.toOplax G.toOplax) :
    tightTransToOplax (tightTransOfOplax τ) = τ :=
  tightTransEquivOplax.apply_symm_apply τ

@[simp]
theorem tightTransOfOplax_tightTransToOplax {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    tightTransOfOplax (tightTransToOplax τ) = τ :=
  tightTransEquivOplax.symm_apply_apply τ

@[simp]
theorem tightTransToOplax_id (F : PseudoDoubleFunctor D E) :
    tightTransToOplax (𝟙 F : F ⟶ F) = 𝟙 F.toOplax :=
  OplaxTightTrans.ext_toPrelax rfl

@[simp]
theorem tightTransToOplax_comp {F G H : PseudoDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    tightTransToOplax (τ ≫ σ) =
      @CategoryStruct.comp (OplaxDoubleFunctor D E) _ _ _ _
        (tightTransToOplax τ) (tightTransToOplax σ) :=
  OplaxTightTrans.ext_toPrelax rfl

variable (D E) in
/-- The forgetful functor embedding pseudo double functors into oplax double functors via
`tightTransToOplax` on tight transformations. -/
@[expose, implicit_reducible] def toOplaxFunctor :
    PseudoDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E ⥤
      OplaxDoubleFunctor.{u₁, v₁, w₁, x₁, u₂, v₂, w₂, x₂} D E where
  obj F := F.toOplax
  map τ := tightTransToOplax τ
  map_id F := tightTransToOplax_id F
  map_comp τ σ := tightTransToOplax_comp τ σ

@[simp]
theorem toOplaxFunctor_obj (F : PseudoDoubleFunctor D E) :
    (toOplaxFunctor D E).obj F = F.toOplax :=
  (rfl)

@[simp]
theorem toOplaxFunctor_map {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    (toOplaxFunctor D E).map τ = tightTransToOplax τ :=
  (rfl)

variable (D E) in
/-- `toOplaxFunctor` is fully faithful, with preimage given by `tightTransOfOplax`. -/
def fullyFaithfulToOplaxFunctor : (toOplaxFunctor D E).FullyFaithful where
  preimage τ := tightTransOfOplax τ
  map_preimage τ := tightTransToOplax_tightTransOfOplax τ
  preimage_map τ := tightTransOfOplax_tightTransToOplax τ

@[simp]
theorem fullyFaithfulToOplaxFunctor_preimage {F G : PseudoDoubleFunctor D E}
    (τ : (toOplaxFunctor D E).obj F ⟶ (toOplaxFunctor D E).obj G) :
    (fullyFaithfulToOplaxFunctor D E).preimage τ = tightTransOfOplax τ :=
  (rfl)

instance : (toOplaxFunctor D E).Full :=
  (fullyFaithfulToOplaxFunctor D E).full

instance : (toOplaxFunctor D E).Faithful :=
  (fullyFaithfulToOplaxFunctor D E).faithful

/-! ### Whiskering and horizontal composition -/

/-- Left whiskering of a tight transformation by a pseudo double functor, obtained by transporting
lax left whiskering along `comp_toLax`. -/
def whiskerLeft (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) : F.comp G ⟶ F.comp H :=
  (eqToHom (comp_toLax F G) ≫ LaxTightTrans.whiskerLeft F.toLax τ ≫
    eqToHom (comp_toLax F H).symm : (F.comp G).toLax ⟶ (F.comp H).toLax)

/-- Left whiskering of tight transformations between pseudo double functors agrees with lax
left whiskering after transporting along `comp_toLax`. -/
theorem whiskerLeft_eq_lax (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) :
    (whiskerLeft F τ : (F.comp G).toLax ⟶ (F.comp H).toLax) =
      eqToHom (comp_toLax F G) ≫ LaxTightTrans.whiskerLeft F.toLax τ ≫
        eqToHom (comp_toLax F H).symm :=
  (rfl)

@[simp]
theorem whiskerLeft_toPrelaxTightTrans (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) :
    (whiskerLeft F τ).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerLeft F.toPrelaxDoubleFunctor τ.toPrelaxTightTrans := by
  rw [whiskerLeft_eq_lax]
  simp only [LaxTightTrans.comp_toPrelaxTightTrans, LaxTightTrans.eqToHom_toPrelaxTightTrans,
    LaxTightTrans.whiskerLeft_toPrelaxTightTrans]
  exact PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- The tight components of left whiskering are the tight components evaluated on image
objects. -/
-- Not `@[simp]`: `simp` already simplifies the left-hand side via
-- `whiskerLeft_toPrelaxTightTrans`, `PrelaxTightTrans.whiskerLeft_toNatTrans`, and
-- `Functor.whiskerLeft_app`, so `@[simp]` violates `simpNF`.
theorem whiskerLeft_app (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) (a : D) :
    (whiskerLeft F τ).app a = τ.app (F.obj a) := by
  rw [whiskerLeft_toPrelaxTightTrans, PrelaxTightTrans.whiskerLeft_toNatTrans,
    Functor.whiskerLeft_app]

/-- The loose components of left whiskering are heterogeneously equal to the loose component
cells evaluated on image loose arrows. -/
theorem whiskerLeft_appLoose_heq (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) {a b : D} (m : Loose a b) :
    HEq ((whiskerLeft F τ).appLoose m) (τ.appLoose (F.mapLoose m)) :=
  congr_arg_heq (fun σ : PrelaxTightTrans (F.comp G).toPrelaxDoubleFunctor
    (F.comp H).toPrelaxDoubleFunctor ↦ σ.appLoose m) (whiskerLeft_toPrelaxTightTrans F τ)

/-- Viewing a left-whiskered pseudo tight transformation as an oplax tight transformation
agrees with oplax left whiskering after transporting along `comp_toOplax`. -/
@[simp]
theorem tightTransToOplax_whiskerLeft (F : PseudoDoubleFunctor D E)
    {G H : PseudoDoubleFunctor E K} (τ : G ⟶ H) :
    tightTransToOplax (whiskerLeft F τ) =
      eqToHom (comp_toOplax F G) ≫
        OplaxTightTrans.whiskerLeft F.toOplax (tightTransToOplax τ) ≫
        eqToHom (comp_toOplax F H).symm := by
  apply OplaxTightTrans.ext_toPrelax
  rw [tightTransToOplax_toPrelaxTightTrans, whiskerLeft_toPrelaxTightTrans]
  simp only [OplaxTightTrans.comp_toPrelaxTightTrans, OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerLeft_toPrelaxTightTrans, tightTransToOplax_toPrelaxTightTrans]
  exact (PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ => HEq.rfl)
    (fun _ => HEq.rfl)).symm

/-- Right whiskering of a tight transformation by a pseudo double functor, obtained by transporting
lax right whiskering along `comp_toLax`. -/
def whiskerRight {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) : F.comp H ⟶ G.comp H :=
  (eqToHom (comp_toLax F H) ≫ LaxTightTrans.whiskerRight τ H.toLax ≫
    eqToHom (comp_toLax G H).symm : (F.comp H).toLax ⟶ (G.comp H).toLax)

/-- Right whiskering of tight transformations between pseudo double functors agrees with lax
right whiskering after transporting along `comp_toLax`. -/
theorem whiskerRight_eq_lax {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) :
    (whiskerRight τ H : (F.comp H).toLax ⟶ (G.comp H).toLax) =
      eqToHom (comp_toLax F H) ≫ LaxTightTrans.whiskerRight τ H.toLax ≫
        eqToHom (comp_toLax G H).symm :=
  (rfl)

@[simp]
theorem whiskerRight_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) :
    (whiskerRight τ H).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor := by
  rw [whiskerRight_eq_lax]
  simp only [LaxTightTrans.comp_toPrelaxTightTrans, LaxTightTrans.eqToHom_toPrelaxTightTrans,
    LaxTightTrans.whiskerRight_toPrelaxTightTrans]
  exact PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- The tight components of right whiskering are the images of the tight components. -/
-- Not `@[simp]`: `simp` already simplifies the left-hand side via
-- `whiskerRight_toPrelaxTightTrans`, `PrelaxTightTrans.whiskerRight_toNatTrans`, and
-- `Functor.whiskerRight_app`, so `@[simp]` violates `simpNF`.
theorem whiskerRight_app {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) (a : D) :
    (whiskerRight τ H).app a = H.map (τ.app a) := by
  rw [whiskerRight_toPrelaxTightTrans, PrelaxTightTrans.whiskerRight_toNatTrans,
    Functor.whiskerRight_app]

/-- The loose components of right whiskering are heterogeneously equal to the images of the
loose component cells. -/
theorem whiskerRight_appLoose_heq {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) {a b : D} (m : Loose a b) :
    HEq ((whiskerRight τ H).appLoose m) (H.mapCell (τ.appLoose m)) :=
  congr_arg_heq (fun σ : PrelaxTightTrans (F.comp H).toPrelaxDoubleFunctor
    (G.comp H).toPrelaxDoubleFunctor ↦ σ.appLoose m) (whiskerRight_toPrelaxTightTrans τ H)

/-- Viewing a right-whiskered pseudo tight transformation as an oplax tight transformation
agrees with oplax right whiskering after transporting along `comp_toOplax`. -/
@[simp]
theorem tightTransToOplax_whiskerRight {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) :
    tightTransToOplax (whiskerRight τ H) =
      eqToHom (comp_toOplax F H) ≫
        OplaxTightTrans.whiskerRight (tightTransToOplax τ) H.toOplax ≫
        eqToHom (comp_toOplax G H).symm := by
  apply OplaxTightTrans.ext_toPrelax
  rw [tightTransToOplax_toPrelaxTightTrans, whiskerRight_toPrelaxTightTrans]
  simp only [OplaxTightTrans.comp_toPrelaxTightTrans, OplaxTightTrans.eqToHom_toPrelaxTightTrans,
    OplaxTightTrans.whiskerRight_toPrelaxTightTrans, tightTransToOplax_toPrelaxTightTrans]
  exact (PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ => HEq.rfl)
    (fun _ => HEq.rfl)).symm

/-- Horizontal composition of tight transformations between pseudo double functors. -/
def hcomp {F G : PseudoDoubleFunctor D E} {H K' : PseudoDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') : F.comp H ⟶ G.comp K' :=
  whiskerRight τ H ≫ whiskerLeft G σ

theorem hcomp_def {F G : PseudoDoubleFunctor D E} {H K' : PseudoDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    hcomp τ σ = whiskerRight τ H ≫ whiskerLeft G σ :=
  (rfl)

@[simp]
theorem hcomp_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E} {H K' : PseudoDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    (hcomp τ σ).toPrelaxTightTrans =
      PrelaxTightTrans.hcomp τ.toPrelaxTightTrans σ.toPrelaxTightTrans := by
  rw [hcomp_def, comp_toPrelaxTightTrans, whiskerRight_toPrelaxTightTrans,
    whiskerLeft_toPrelaxTightTrans, PrelaxTightTrans.hcomp_def]
  rfl

/-- Horizontal composition of tight transformations between pseudo double functors agrees with lax
horizontal composition after transporting along `comp_toLax`. -/
theorem hcomp_eq_lax {F G : PseudoDoubleFunctor D E} {H K' : PseudoDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    (hcomp τ σ : (F.comp H).toLax ⟶ (G.comp K').toLax) =
      eqToHom (comp_toLax F H) ≫ LaxTightTrans.hcomp τ σ ≫
        eqToHom (comp_toLax G K').symm := by
  rw [← toLaxFunctor_map (hcomp τ σ), hcomp_def, (toLaxFunctor D K).map_comp,
    toLaxFunctor_map, toLaxFunctor_map, whiskerRight_eq_lax, whiskerLeft_eq_lax,
    LaxTightTrans.hcomp_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Viewing a horizontally composed pseudo tight transformation as an oplax tight transformation
agrees with oplax horizontal composition after transporting along `comp_toOplax`. -/
@[simp]
theorem tightTransToOplax_hcomp {F G : PseudoDoubleFunctor D E} {H K' : PseudoDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    tightTransToOplax (hcomp τ σ) =
      eqToHom (comp_toOplax F H) ≫
        OplaxTightTrans.hcomp (tightTransToOplax τ) (tightTransToOplax σ) ≫
        eqToHom (comp_toOplax G K').symm := by
  rw [hcomp_def, tightTransToOplax_comp, tightTransToOplax_whiskerRight,
    tightTransToOplax_whiskerLeft, OplaxTightTrans.hcomp_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[simp]
theorem whiskerLeft_id (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K) :
    whiskerLeft F (𝟙 G) = 𝟙 (F.comp G) := by
  apply LaxTightTrans.ext_toPrelax
  simp only [whiskerLeft_toPrelaxTightTrans, id_toPrelaxTightTrans]
  exact PrelaxTightTrans.whiskerLeft_id F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor

@[simp]
theorem whiskerLeft_comp (F : PseudoDoubleFunctor D E) {G H K' : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) (σ : H ⟶ K') :
    whiskerLeft F (τ ≫ σ) = whiskerLeft F τ ≫ whiskerLeft F σ := by
  apply LaxTightTrans.ext_toPrelax
  simp only [whiskerLeft_toPrelaxTightTrans, comp_toPrelaxTightTrans]
  exact PrelaxTightTrans.whiskerLeft_comp F.toPrelaxDoubleFunctor _ _

@[simp]
theorem id_whiskerRight (F : PseudoDoubleFunctor D E) (H : PseudoDoubleFunctor E K) :
    whiskerRight (𝟙 F) H = 𝟙 (F.comp H) := by
  apply LaxTightTrans.ext_toPrelax
  simp only [whiskerRight_toPrelaxTightTrans, id_toPrelaxTightTrans]
  exact PrelaxTightTrans.id_whiskerRight F.toPrelaxDoubleFunctor H.toPrelaxDoubleFunctor

@[simp]
theorem comp_whiskerRight {F G H : PseudoDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H)
    (L : PseudoDoubleFunctor E K) :
    whiskerRight (τ ≫ σ) L = whiskerRight τ L ≫ whiskerRight σ L := by
  apply LaxTightTrans.ext_toPrelax
  simp only [whiskerRight_toPrelaxTightTrans, comp_toPrelaxTightTrans]
  exact PrelaxTightTrans.comp_whiskerRight _ _ L.toPrelaxDoubleFunctor

/-- Left whiskering of tight transformations between pseudo double functors takes equality
transports to equality transports. -/
@[simp]
theorem whiskerLeft_eqToHom (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (h : G = H) :
    whiskerLeft F (eqToHom h) = eqToHom (congrArg F.comp h) := by
  subst h
  exact whiskerLeft_id F G

/-- Right whiskering of tight transformations between pseudo double functors takes equality
transports to equality transports. -/
@[simp]
theorem eqToHom_whiskerRight {F G : PseudoDoubleFunctor D E} (h : F = G)
    (H : PseudoDoubleFunctor E K) :
    whiskerRight (eqToHom h) H = eqToHom (congrArg (fun F ↦ F.comp H) h) := by
  subst h
  exact id_whiskerRight F H

/-- Interchange between left and right whiskering of tight transformations between pseudo double
functors. -/
theorem whisker_exchange {F G : PseudoDoubleFunctor D E} {H K' : PseudoDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    whiskerRight τ H ≫ whiskerLeft G σ = whiskerLeft F σ ≫ whiskerRight τ K' := by
  apply LaxTightTrans.ext_toPrelax
  simp only [comp_toPrelaxTightTrans, whiskerRight_toPrelaxTightTrans,
    whiskerLeft_toPrelaxTightTrans]
  exact PrelaxTightTrans.whisker_exchange τ.toPrelaxTightTrans σ.toPrelaxTightTrans

@[simp]
theorem hcomp_id {F G : PseudoDoubleFunctor D E} (H : PseudoDoubleFunctor E K)
    (τ : F ⟶ G) :
    hcomp τ (𝟙 H) = whiskerRight τ H := by
  simp [hcomp_def]

@[simp]
theorem id_hcomp (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (σ : G ⟶ H) :
    hcomp (𝟙 F) σ = whiskerLeft F σ := by
  simp [hcomp_def]

/-- The interchange law for horizontal and vertical composition of tight transformations between
pseudo double functors. -/
theorem hcomp_comp {F₁ F₂ F₃ : PseudoDoubleFunctor D E} {G₁ G₂ G₃ : PseudoDoubleFunctor E K}
    (τ₁ : F₁ ⟶ F₂) (τ₂ : F₂ ⟶ F₃) (σ₁ : G₁ ⟶ G₂) (σ₂ : G₂ ⟶ G₃) :
    hcomp (τ₁ ≫ τ₂) (σ₁ ≫ σ₂) = hcomp τ₁ σ₁ ≫ hcomp τ₂ σ₂ := by
  apply LaxTightTrans.ext_toPrelax
  simp only [hcomp_toPrelaxTightTrans, comp_toPrelaxTightTrans]
  exact PrelaxTightTrans.hcomp_comp τ₁.toPrelaxTightTrans τ₂.toPrelaxTightTrans
    σ₁.toPrelaxTightTrans σ₂.toPrelaxTightTrans

/-- Left unitor coherence for left whiskering by `PseudoDoubleFunctor.id D`, transporting along
`PseudoDoubleFunctor.id_comp`. -/
theorem whiskerLeft_id_comp {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerLeft (PseudoDoubleFunctor.id D) τ ≫ eqToHom (PseudoDoubleFunctor.id_comp G) =
      eqToHom (PseudoDoubleFunctor.id_comp F) ≫ τ := by
  apply LaxTightTrans.ext_toPrelax
  simp only [comp_toPrelaxTightTrans, whiskerLeft_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.whiskerLeft_id_comp τ.toPrelaxTightTrans

/-- Right unitor coherence for right whiskering by `PseudoDoubleFunctor.id E`, transporting along
`PseudoDoubleFunctor.comp_id`. -/
theorem whiskerRight_comp_id {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerRight τ (PseudoDoubleFunctor.id E) ≫ eqToHom (PseudoDoubleFunctor.comp_id G) =
      eqToHom (PseudoDoubleFunctor.comp_id F) ≫ τ := by
  apply LaxTightTrans.ext_toPrelax
  simp only [comp_toPrelaxTightTrans, whiskerRight_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.whiskerRight_comp_id τ.toPrelaxTightTrans

/-- Associativity coherence for iterated right whiskering, transporting along
`PseudoDoubleFunctor.comp_assoc`. -/
theorem whiskerRight_comp_assoc {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) (L : PseudoDoubleFunctor K L) :
    whiskerRight (whiskerRight τ H) L ≫ eqToHom (PseudoDoubleFunctor.comp_assoc G H L) =
      eqToHom (PseudoDoubleFunctor.comp_assoc F H L) ≫ whiskerRight τ (H.comp L) := by
  apply LaxTightTrans.ext_toPrelax
  simp only [comp_toPrelaxTightTrans, whiskerRight_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.whiskerRight_comp_assoc τ.toPrelaxTightTrans _ _

/-- Associativity coherence intertwining left and right whiskering, transporting along
`PseudoDoubleFunctor.comp_assoc`. -/
theorem whisker_assoc (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) (L : PseudoDoubleFunctor K L) :
    whiskerRight (whiskerLeft F τ) L ≫ eqToHom (PseudoDoubleFunctor.comp_assoc F H L) =
      eqToHom (PseudoDoubleFunctor.comp_assoc F G L) ≫ whiskerLeft F (whiskerRight τ L) := by
  apply LaxTightTrans.ext_toPrelax
  simp only [comp_toPrelaxTightTrans, whiskerLeft_toPrelaxTightTrans,
    whiskerRight_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.whisker_assoc _ τ.toPrelaxTightTrans _

/-- Associativity coherence for iterated left whiskering, transporting along
`PseudoDoubleFunctor.comp_assoc`. -/
theorem whiskerLeft_comp_assoc (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K)
    {H K' : PseudoDoubleFunctor K L} (τ : H ⟶ K') :
    whiskerLeft (F.comp G) τ ≫ eqToHom (PseudoDoubleFunctor.comp_assoc F G K') =
      eqToHom (PseudoDoubleFunctor.comp_assoc F G H) ≫ whiskerLeft F (whiskerLeft G τ) := by
  apply LaxTightTrans.ext_toPrelax
  simp only [comp_toPrelaxTightTrans, whiskerLeft_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact PrelaxTightTrans.whiskerLeft_comp_assoc _ _ τ.toPrelaxTightTrans

/-! ### Isomorphisms -/

/-- Construct an isomorphism of pseudo double functors from a tight transformation whose tight and
loose components are invertible. -/
noncomputable def isoOfComponents {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    F ≅ G :=
  let e : F.toLax ≅ G.toLax := LaxTightTrans.isoOfComponents τ
  (fullyFaithfulToLaxFunctor D E).preimageIso e

@[simp]
theorem isoOfComponents_hom {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    (isoOfComponents τ).hom = τ := by
  dsimp only [isoOfComponents]
  rw [Functor.FullyFaithful.preimageIso_hom]
  exact LaxTightTrans.isoOfComponents_hom τ

@[simp]
theorem isoOfComponents_inv {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    (isoOfComponents τ).inv = LaxTightTrans.invOfComponents τ := by
  dsimp only [isoOfComponents]
  rw [Functor.FullyFaithful.preimageIso_inv]
  exact LaxTightTrans.isoOfComponents_inv τ

/-- A tight transformation between pseudo double functors whose tight and loose components are
invertible is an isomorphism. -/
theorem isIso_of_components {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    IsIso τ := by
  simpa using (isoOfComponents τ).isIso_hom

/-- A tight transformation between pseudo double functors is an isomorphism iff it is an
isomorphism as a lax tight transformation between their underlying lax double functors. -/
theorem isIso_iff_isIso_lax {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ ↔ @IsIso (LaxDoubleFunctor D E) _ F.toLax G.toLax τ :=
  (isIso_iff_of_reflects_iso τ (toLaxFunctor D E)).symm

/-- A tight transformation between pseudo double functors is an isomorphism iff its underlying
prelax tight transformation is an isomorphism. -/
theorem isIso_toPrelaxTightTrans_iff {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    @IsIso (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans ↔ IsIso τ :=
  (LaxTightTrans.isIso_toPrelaxTightTrans_iff τ).trans (isIso_iff_isIso_lax τ).symm

/-- A tight transformation between pseudo double functors is an isomorphism iff every tight
component is an isomorphism and every loose component cell is invertible. -/
theorem isIso_iff {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ ↔ ∃ (_ : ∀ a : D, IsIso (τ.app a)),
      ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m) :=
  (isIso_iff_isIso_lax τ).trans (LaxTightTrans.isIso_iff τ)

end

end PseudoDoubleFunctor

end TauCeti
