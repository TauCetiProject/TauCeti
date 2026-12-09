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
tight transformation between their underlying lax double functors `F.toLax` and `G.toLax`. Because
the comparison cells of pseudo double functors are globular isomorphisms, tight transformations
between `F.toLax` and `G.toLax` are canonically equivalent to oplax tight transformations between
`F.toOplax` and `G.toOplax` (`PseudoDoubleFunctor.tightTransEquivOplax`).

## Main declarations

* `TauCeti.PseudoDoubleFunctor.category`: the category structure on `PseudoDoubleFunctor D E`
  whose morphisms are tight transformations.
* `TauCeti.PseudoDoubleFunctor.tightTransEquivOplax`: the equivalence between lax and oplax tight
  transformations between pseudo double functors.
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

/-! ### Equivalence with oplax tight transformations -/

/-- View a tight transformation between pseudo double functors as an oplax tight transformation
between their underlying oplax double functors. -/
-- Exposed so `toPrelaxTightTrans` reduces definitionally.
@[expose] def tightTransToOplax {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    OplaxTightTrans F.toOplax G.toOplax where
  __ := τ.toPrelaxTightTrans
  mapUnit_compat a :=
    (F.mapUnit a).inv_naturality (G.mapUnit a) (unitCell (τ.app a)) (τ.appLoose (looseId a))
      (τ.mapUnit_compat a).symm
  mapComp_compat m n :=
    (F.mapComp m n).inv_naturality (G.mapComp m n)
      (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n)) (τ.appLoose (m ⊙ n))
      (τ.mapComp_compat m n).symm

/-- View an oplax tight transformation between underlying oplax double functors of pseudo double
functors as a tight transformation between pseudo double functors. -/
-- Exposed so `toPrelaxTightTrans` reduces definitionally.
@[expose] def tightTransOfOplax {F G : PseudoDoubleFunctor D E}
    (τ : OplaxTightTrans F.toOplax G.toOplax) : F ⟶ G where
  __ := τ.toPrelaxTightTrans
  mapUnit_compat a := by
    have h₁ := ((F.mapUnit a).inv_vcomp_eq_iff
      (vcomp (τ.appLoose (looseId a)) (G.mapUnit a).inv (Category.comp_id _) (Category.comp_id _))
      (unitCell (τ.app a)) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _)).mp (τ.mapUnit_compat a).symm
    have h₂ := h₁.trans (Globular.vcomp_assoc (F.mapUnit a).hom (τ.appLoose (looseId a))
      (G.mapUnit a).inv).symm
    exact ((CellIso.eq_vcomp_inv_iff
      (vcomp (F.mapUnit a).hom (τ.appLoose (looseId a)) (Category.id_comp _) (Category.id_comp _))
      (unitCell (τ.app a)) (G.mapUnit a) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _)).mp h₂).symm
  mapComp_compat m n := by
    have h₁ := ((F.mapComp m n).inv_vcomp_eq_iff
      (vcomp (τ.appLoose (m ⊙ n)) (G.mapComp m n).inv (Category.comp_id _) (Category.comp_id _))
      (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)).mp
        (τ.mapComp_compat m n).symm
    have h₂ := h₁.trans (Globular.vcomp_assoc (F.mapComp m n).hom (τ.appLoose (m ⊙ n))
      (G.mapComp m n).inv).symm
    exact ((CellIso.eq_vcomp_inv_iff
      (vcomp (F.mapComp m n).hom (τ.appLoose (m ⊙ n)) (Category.id_comp _) (Category.id_comp _))
      (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
      (G.mapComp m n) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _)).mp h₂).symm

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
theorem tightTransToOplax_id (F : PseudoDoubleFunctor D E) :
    tightTransToOplax (𝟙 F : F ⟶ F) = 𝟙 F.toOplax :=
  OplaxTightTrans.ext_toPrelax rfl

@[simp]
theorem tightTransToOplax_comp {F G H : PseudoDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H) :
    tightTransToOplax (τ ≫ σ) =
      @CategoryStruct.comp (OplaxDoubleFunctor D E) _ _ _ _
        (tightTransToOplax τ) (tightTransToOplax σ) :=
  OplaxTightTrans.ext_toPrelax rfl

/-! ### Whiskering and horizontal composition -/

/-- Left whiskering of a tight transformation by a pseudo double functor. -/
-- Exposed so `toPrelaxTightTrans` computes definitionally.
@[expose] def whiskerLeft (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) : F.comp G ⟶ F.comp H where
  __ := PrelaxTightTrans.whiskerLeft F.toPrelaxDoubleFunctor τ.toPrelaxTightTrans
  mapUnit_compat a := by
    rw [PseudoDoubleFunctor.toLax_mapUnit, PseudoDoubleFunctor.toLax_mapUnit,
      PseudoDoubleFunctor.comp_mapUnit, PseudoDoubleFunctor.comp_mapUnit]
    simp only [CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def]
    refine (Globular.comp_vcomp (G.mapUnit (F.obj a)).hom (G.mapGlobular (F.mapUnit a).hom)
      (τ.appLoose (F.mapLoose (looseId a)))).trans (Eq.trans ?_
        (Globular.vcomp_comp (unitCell (τ.app (F.obj a))) (H.mapUnit (F.obj a)).hom
          (H.mapGlobular (F.mapUnit a).hom)).symm)
    have hnat := τ.naturality_globular (F.mapUnit a).hom
    have hunit := τ.mapUnit_compat (F.obj a)
    exact (congrArg (vcomp (G.mapUnit (F.obj a)).hom ·
        (Category.id_comp _) (Category.id_comp _)) hnat).trans
      ((Globular.vcomp_assoc (G.mapUnit (F.obj a)).hom (τ.appLoose (looseId (F.obj a)))
        (H.mapGlobular (F.mapUnit a).hom)).symm.trans
        (congrArg (vcomp · (H.mapGlobular (F.mapUnit a).hom)
          (Category.comp_id _) (Category.comp_id _)) hunit))
  mapComp_compat m n := by
    rw [PseudoDoubleFunctor.toLax_mapComp, PseudoDoubleFunctor.toLax_mapComp,
      PseudoDoubleFunctor.comp_mapComp, PseudoDoubleFunctor.comp_mapComp]
    simp only [CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def]
    refine (Globular.comp_vcomp (G.mapComp (F.mapLoose m) (F.mapLoose n)).hom
      (G.mapGlobular (F.mapComp m n).hom) (τ.appLoose (F.mapLoose (m ⊙ n)))).trans (Eq.trans ?_
        (Globular.vcomp_comp (PseudoDoubleCategoryStruct.hcomp (τ.appLoose (F.mapLoose m))
          (τ.appLoose (F.mapLoose n))) (H.mapComp (F.mapLoose m) (F.mapLoose n)).hom
          (H.mapGlobular (F.mapComp m n).hom)).symm)
    have hnat := τ.naturality_globular (F.mapComp m n).hom
    have hcomp := τ.mapComp_compat (F.mapLoose m) (F.mapLoose n)
    exact (congrArg (vcomp (G.mapComp (F.mapLoose m) (F.mapLoose n)).hom ·
        (Category.id_comp _) (Category.id_comp _)) hnat).trans
      ((Globular.vcomp_assoc (G.mapComp (F.mapLoose m) (F.mapLoose n)).hom
        (τ.appLoose (F.mapLoose m ⊙ F.mapLoose n))
        (H.mapGlobular (F.mapComp m n).hom)).symm.trans
        (congrArg (vcomp · (H.mapGlobular (F.mapComp m n).hom)
          (Category.comp_id _) (Category.comp_id _)) hcomp))

@[simp]
theorem whiskerLeft_toPrelaxTightTrans (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) :
    (whiskerLeft F τ).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerLeft F.toPrelaxDoubleFunctor τ.toPrelaxTightTrans :=
  (rfl)

/-- Right whiskering of a tight transformation by a pseudo double functor. -/
-- Exposed so `toPrelaxTightTrans` computes definitionally.
@[expose] def whiskerRight {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) : F.comp H ⟶ G.comp H where
  __ := PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor
  mapUnit_compat a := by
    rw [PseudoDoubleFunctor.toLax_mapUnit, PseudoDoubleFunctor.toLax_mapUnit,
      PseudoDoubleFunctor.comp_mapUnit, PseudoDoubleFunctor.comp_mapUnit]
    simp only [CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def]
    refine (Globular.comp_vcomp (H.mapUnit (F.obj a)).hom (H.mapGlobular (F.mapUnit a).hom)
      (H.mapCell (τ.appLoose (looseId a)))).trans (Eq.trans ?_
        (Globular.vcomp_comp (unitCell (H.map (τ.app a))) (H.mapUnit (G.obj a)).hom
          (H.mapGlobular (G.mapUnit a).hom)).symm)
    have hnat : vcomp (unitCell (H.map (τ.app a))) (H.mapUnit (G.obj a)).hom
        (Category.comp_id _) (Category.comp_id _) =
        vcomp (H.mapUnit (F.obj a)).hom (H.mapCell (unitCell (τ.app a)))
          (Category.id_comp _) (Category.id_comp _) :=
      H.toLax.mapUnit_naturality (τ.app a)
    have hstep := (H.toPrelaxDoubleFunctor.mapGlobular_vcomp (F.mapUnit a).hom
      (τ.appLoose (looseId a))).trans
      ((congrArg H.mapCell (τ.mapUnit_compat a)).trans
        (H.toPrelaxDoubleFunctor.vcomp_mapGlobular (unitCell (τ.app a)) (G.mapUnit a).hom).symm)
    exact (congrArg (vcomp (H.mapUnit (F.obj a)).hom ·
        (Category.id_comp _) (Category.id_comp _)) hstep).trans
      ((Globular.vcomp_assoc (H.mapUnit (F.obj a)).hom (H.mapCell (unitCell (τ.app a)))
        (H.mapGlobular (G.mapUnit a).hom)).symm.trans
        (congrArg (vcomp · (H.mapGlobular (G.mapUnit a).hom)
          (Category.comp_id _) (Category.comp_id _)) hnat.symm))
  mapComp_compat m n := by
    rw [PseudoDoubleFunctor.toLax_mapComp, PseudoDoubleFunctor.toLax_mapComp,
      PseudoDoubleFunctor.comp_mapComp, PseudoDoubleFunctor.comp_mapComp]
    simp only [CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def]
    refine (Globular.comp_vcomp (H.mapComp (F.mapLoose m) (F.mapLoose n)).hom
      (H.mapGlobular (F.mapComp m n).hom) (H.mapCell (τ.appLoose (m ⊙ n)))).trans (Eq.trans ?_
        (Globular.vcomp_comp (PseudoDoubleCategoryStruct.hcomp (H.mapCell (τ.appLoose m))
          (H.mapCell (τ.appLoose n))) (H.mapComp (G.mapLoose m) (G.mapLoose n)).hom
          (H.mapGlobular (G.mapComp m n).hom)).symm)
    have hnat : vcomp (PseudoDoubleCategoryStruct.hcomp (H.mapCell (τ.appLoose m))
        (H.mapCell (τ.appLoose n))) (H.mapComp (G.mapLoose m) (G.mapLoose n)).hom
        (Category.comp_id _) (Category.comp_id _) =
        vcomp (H.mapComp (F.mapLoose m) (F.mapLoose n)).hom
          (H.mapCell (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n)))
          (Category.id_comp _) (Category.id_comp _) :=
      H.toLax.mapComp_naturality (τ.appLoose m) (τ.appLoose n)
    have hstep := (H.toPrelaxDoubleFunctor.mapGlobular_vcomp (F.mapComp m n).hom
      (τ.appLoose (m ⊙ n))).trans
      ((congrArg H.mapCell (τ.mapComp_compat m n)).trans
        (H.toPrelaxDoubleFunctor.vcomp_mapGlobular
          (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n))
          (G.mapComp m n).hom).symm)
    exact (congrArg (vcomp (H.mapComp (F.mapLoose m) (F.mapLoose n)).hom ·
        (Category.id_comp _) (Category.id_comp _)) hstep).trans
      ((Globular.vcomp_assoc (H.mapComp (F.mapLoose m) (F.mapLoose n)).hom
        (H.mapCell (PseudoDoubleCategoryStruct.hcomp (τ.appLoose m) (τ.appLoose n)))
        (H.mapGlobular (G.mapComp m n).hom)).symm.trans
        (congrArg (vcomp · (H.mapGlobular (G.mapComp m n).hom)
          (Category.comp_id _) (Category.comp_id _)) hnat.symm))

@[simp]
theorem whiskerRight_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) :
    (whiskerRight τ H).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor :=
  (rfl)

/-- Horizontal composition of tight transformations between pseudo double functors. -/
-- Exposed so `toPrelaxTightTrans` computes definitionally.
@[expose] def hcomp {F G : PseudoDoubleFunctor D E} {H K' : PseudoDoubleFunctor E K}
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
      PrelaxTightTrans.hcomp τ.toPrelaxTightTrans σ.toPrelaxTightTrans :=
  (rfl)

@[simp]
theorem whiskerLeft_id (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K) :
    whiskerLeft F (𝟙 G) = 𝟙 (F.comp G) :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.whiskerLeft_id _ _)

@[simp]
theorem whiskerLeft_comp (F : PseudoDoubleFunctor D E) {G H K' : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) (σ : H ⟶ K') :
    whiskerLeft F (τ ≫ σ) = whiskerLeft F τ ≫ whiskerLeft F σ :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.whiskerLeft_comp _ _ _)

@[simp]
theorem id_whiskerRight (F : PseudoDoubleFunctor D E) (H : PseudoDoubleFunctor E K) :
    whiskerRight (𝟙 F) H = 𝟙 (F.comp H) :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.id_whiskerRight _ _)

@[simp]
theorem comp_whiskerRight {F G H : PseudoDoubleFunctor D E} (τ : F ⟶ G) (σ : G ⟶ H)
    (L : PseudoDoubleFunctor E K) :
    whiskerRight (τ ≫ σ) L = whiskerRight τ L ≫ whiskerRight σ L :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.comp_whiskerRight _ _ _)

/-- Interchange between left and right whiskering of tight transformations between pseudo double
functors. -/
theorem whisker_exchange {F G : PseudoDoubleFunctor D E} {H K' : PseudoDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    whiskerRight τ H ≫ whiskerLeft G σ = whiskerLeft F σ ≫ whiskerRight τ K' :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.whisker_exchange _ _)

theorem hcomp_id (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K) :
    hcomp (𝟙 F) (𝟙 G) = 𝟙 (F.comp G) := by
  simp [hcomp_def]

@[simp]
theorem hcomp_id_left {F G : PseudoDoubleFunctor D E} (H : PseudoDoubleFunctor E K)
    (τ : F ⟶ G) :
    hcomp τ (𝟙 H) = whiskerRight τ H := by
  simp [hcomp_def]

@[simp]
theorem hcomp_id_right (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (σ : G ⟶ H) :
    hcomp (𝟙 F) σ = whiskerLeft F σ := by
  simp [hcomp_def]

/-- The interchange law for horizontal and vertical composition of tight transformations between
pseudo double functors. -/
theorem hcomp_comp {F₁ F₂ F₃ : PseudoDoubleFunctor D E} {G₁ G₂ G₃ : PseudoDoubleFunctor E K}
    (τ₁ : F₁ ⟶ F₂) (τ₂ : F₂ ⟶ F₃) (σ₁ : G₁ ⟶ G₂) (σ₂ : G₂ ⟶ G₃) :
    hcomp (τ₁ ≫ τ₂) (σ₁ ≫ σ₂) = hcomp τ₁ σ₁ ≫ hcomp τ₂ σ₂ :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.hcomp_comp _ _ _ _)

theorem whiskerLeft_id_comp {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerLeft (PseudoDoubleFunctor.id D) τ ≫ eqToHom (PseudoDoubleFunctor.id_comp G) =
      eqToHom (PseudoDoubleFunctor.id_comp F) ≫ τ := by
  refine LaxTightTrans.ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a (τ.app a) HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a (τ.app a) HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

theorem whiskerRight_comp_id {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    whiskerRight τ (PseudoDoubleFunctor.id E) ≫ eqToHom (PseudoDoubleFunctor.comp_id G) =
      eqToHom (PseudoDoubleFunctor.comp_id F) ≫ τ := by
  refine LaxTightTrans.ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a _ HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a _ HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

theorem whiskerRight_comp_assoc {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) (L : PseudoDoubleFunctor K L) :
    whiskerRight (whiskerRight τ H) L ≫ eqToHom (PseudoDoubleFunctor.comp_assoc G H L) =
      eqToHom (PseudoDoubleFunctor.comp_assoc F H L) ≫ whiskerRight τ (H.comp L) := by
  refine LaxTightTrans.ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a _ HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a _ HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

theorem whisker_assoc (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) (L : PseudoDoubleFunctor K L) :
    whiskerRight (whiskerLeft F τ) L ≫ eqToHom (PseudoDoubleFunctor.comp_assoc F H L) =
      eqToHom (PseudoDoubleFunctor.comp_assoc F G L) ≫ whiskerLeft F (whiskerRight τ L) := by
  refine LaxTightTrans.ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a _ HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a _ HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

theorem whiskerLeft_comp_assoc (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K)
    {H K' : PseudoDoubleFunctor K L} (τ : H ⟶ K') :
    whiskerLeft (F.comp G) τ ≫ eqToHom (PseudoDoubleFunctor.comp_assoc F G K') =
      eqToHom (PseudoDoubleFunctor.comp_assoc F G H) ≫ whiskerLeft F (whiskerLeft G τ) := by
  refine LaxTightTrans.ext_toPrelax (PrelaxTightTrans.ext' (fun a => ?_) (fun m => ?_))
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_app_self _ _ a _ HEq.rfl).trans
      (PrelaxTightTrans.eqToHom_vcomp_app_self _ _ a _ HEq.rfl).symm
  · rw [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, comp_toPrelaxTightTrans,
      eqToHom_toPrelaxTightTrans]
    exact (PrelaxTightTrans.vcomp_eqToHom_appLoose_heq _ _ m).trans
      (PrelaxTightTrans.eqToHom_vcomp_appLoose_heq _ _ m).symm

/-! ### Isomorphisms -/

/-- Construct an isomorphism of pseudo double functors from a tight transformation whose tight and
loose components are invertible. -/
noncomputable def isoOfComponents {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    F ≅ G where
  hom := τ
  inv := LaxTightTrans.invOfComponents τ
  hom_inv_id := by
    have h := (LaxTightTrans.isoOfComponents τ).hom_inv_id
    rwa [LaxTightTrans.isoOfComponents_hom, LaxTightTrans.isoOfComponents_inv] at h
  inv_hom_id := by
    have h := (LaxTightTrans.isoOfComponents τ).inv_hom_id
    rwa [LaxTightTrans.isoOfComponents_hom, LaxTightTrans.isoOfComponents_inv] at h

@[simp]
theorem isoOfComponents_hom {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    (isoOfComponents τ).hom = τ :=
  (rfl)

@[simp]
theorem isoOfComponents_inv {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    (isoOfComponents τ).inv = LaxTightTrans.invOfComponents τ :=
  (rfl)

/-- A tight transformation between pseudo double functors whose tight and loose components are
invertible is an isomorphism. -/
theorem isIso_of_components {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    [∀ a : D, IsIso (τ.app a)] [∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m)] :
    IsIso τ :=
  (isoOfComponents τ).isIso_hom

/-- A tight transformation between pseudo double functors is an isomorphism iff it is an
isomorphism as a lax tight transformation between their underlying lax double functors. -/
theorem isIso_iff_toLax {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ ↔ @IsIso (LaxDoubleFunctor D E) _ F.toLax G.toLax τ :=
  ⟨fun h => ⟨⟨(@CategoryTheory.inv (PseudoDoubleFunctor D E) _ F G τ h),
      (@IsIso.hom_inv_id (PseudoDoubleFunctor D E) _ F G τ h),
      (@IsIso.inv_hom_id (PseudoDoubleFunctor D E) _ F G τ h)⟩⟩,
    fun h => ⟨⟨(@CategoryTheory.inv (LaxDoubleFunctor D E) _ F.toLax G.toLax τ h),
      (@IsIso.hom_inv_id (LaxDoubleFunctor D E) _ F.toLax G.toLax τ h),
      (@IsIso.inv_hom_id (LaxDoubleFunctor D E) _ F.toLax G.toLax τ h)⟩⟩⟩

/-- A tight transformation between pseudo double functors is an isomorphism iff its underlying
prelax tight transformation is an isomorphism. -/
theorem isIso_iff_toPrelax {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ ↔ @IsIso (PrelaxDoubleFunctor D E) _ _ _ τ.toPrelaxTightTrans :=
  (isIso_iff_toLax τ).trans (LaxTightTrans.isIso_iff_toPrelax τ)

/-- A tight transformation between pseudo double functors is an isomorphism iff every tight
component is an isomorphism and every loose component cell is invertible. -/
theorem isIso_iff {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G) :
    IsIso τ ↔ ∃ (_ : ∀ a : D, IsIso (τ.app a)),
      ∀ {a b : D} (m : Loose a b), IsIsoCell (τ.appLoose m) :=
  (isIso_iff_toLax τ).trans (LaxTightTrans.isIso_iff τ)

end

end PseudoDoubleFunctor

end TauCeti
