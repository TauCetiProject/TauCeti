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
    have hm := τ.mapUnit_compat a
    dsimp only [toOplax] at hm
    rw [← CellIso.symm_hom (F.mapUnit a), ← CellIso.symm_hom (G.mapUnit a)] at hm
    have h := ((F.mapUnit a).symm.inv_naturality (G.mapUnit a).symm
      (τ.appLoose (looseId a) :
        Cell (F.mapLoose (looseId a)) (G.mapLoose (looseId a)) (τ.app a) (τ.app a))
      (unitCell (τ.app a)) hm).symm
    simp only [CellIso.symm_inv] at h
    exact h
  mapComp_compat m n := by
    have hm := τ.mapComp_compat m n
    dsimp only [toOplax] at hm
    rw [← CellIso.symm_hom (F.mapComp m n), ← CellIso.symm_hom (G.mapComp m n)] at hm
    have h := ((F.mapComp m n).symm.inv_naturality (G.mapComp m n).symm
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

private theorem eqToHom_conj_toPrelax {F F' G G' : PrelaxDoubleFunctor D E}
    (hF : F = F') (hG : G' = G) (τ : F' ⟶ G') (σ : F ⟶ G)
    (happ : ∀ a, HEq (τ.app a) (σ.app a))
    (hloose : ∀ {a b} (m : Loose a b), HEq (τ.appLoose m) (σ.appLoose m)) :
    eqToHom hF ≫ τ ≫ eqToHom hG = σ := by
  subst hF hG
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact PrelaxTightTrans.ext' (fun a => eq_of_heq (happ a)) hloose

/-- Left whiskering of a tight transformation by a pseudo double functor, obtained by transporting
lax left whiskering along `comp_toLax`. -/
-- Exposed so `whiskerLeft_eq_lax` holds definitionally.
@[expose] def whiskerLeft (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) : F.comp G ⟶ F.comp H :=
  (eqToHom (comp_toLax F G) ≫ LaxTightTrans.whiskerLeft F.toLax τ ≫
    eqToHom (comp_toLax F H).symm : (F.comp G).toLax ⟶ (F.comp H).toLax)

@[simp]
theorem whiskerLeft_toPrelaxTightTrans (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) :
    (whiskerLeft F τ).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerLeft F.toPrelaxDoubleFunctor τ.toPrelaxTightTrans := by
  change ((eqToHom (comp_toLax F G) ≫ LaxTightTrans.whiskerLeft F.toLax τ ≫
    eqToHom (comp_toLax F H).symm : (F.comp G).toLax ⟶ (F.comp H).toLax)).toPrelaxTightTrans = _
  simp only [LaxTightTrans.comp_toPrelaxTightTrans, LaxTightTrans.eqToHom_toPrelaxTightTrans,
    LaxTightTrans.whiskerLeft_toPrelaxTightTrans]
  exact eqToHom_conj_toPrelax _ _ _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- Left whiskering of tight transformations between pseudo double functors agrees with lax
left whiskering after transporting along `comp_toLax`. -/
theorem whiskerLeft_eq_lax (F : PseudoDoubleFunctor D E) {G H : PseudoDoubleFunctor E K}
    (τ : G ⟶ H) :
    (whiskerLeft F τ : (F.comp G).toLax ⟶ (F.comp H).toLax) =
      eqToHom (comp_toLax F G) ≫ LaxTightTrans.whiskerLeft F.toLax τ ≫
        eqToHom (comp_toLax F H).symm :=
  rfl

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
  exact (eqToHom_conj_toPrelax _ _ _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)).symm

/-- Right whiskering of a tight transformation by a pseudo double functor, obtained by transporting
lax right whiskering along `comp_toLax`. -/
-- Exposed so `whiskerRight_eq_lax` holds definitionally.
@[expose] def whiskerRight {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) : F.comp H ⟶ G.comp H :=
  (eqToHom (comp_toLax F H) ≫ LaxTightTrans.whiskerRight τ H.toLax ≫
    eqToHom (comp_toLax G H).symm : (F.comp H).toLax ⟶ (G.comp H).toLax)

@[simp]
theorem whiskerRight_toPrelaxTightTrans {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) :
    (whiskerRight τ H).toPrelaxTightTrans =
      PrelaxTightTrans.whiskerRight τ.toPrelaxTightTrans H.toPrelaxDoubleFunctor := by
  change ((eqToHom (comp_toLax F H) ≫ LaxTightTrans.whiskerRight τ H.toLax ≫
    eqToHom (comp_toLax G H).symm : (F.comp H).toLax ⟶ (G.comp H).toLax)).toPrelaxTightTrans = _
  simp only [LaxTightTrans.comp_toPrelaxTightTrans, LaxTightTrans.eqToHom_toPrelaxTightTrans,
    LaxTightTrans.whiskerRight_toPrelaxTightTrans]
  exact eqToHom_conj_toPrelax _ _ _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- Right whiskering of tight transformations between pseudo double functors agrees with lax
right whiskering after transporting along `comp_toLax`. -/
theorem whiskerRight_eq_lax {F G : PseudoDoubleFunctor D E} (τ : F ⟶ G)
    (H : PseudoDoubleFunctor E K) :
    (whiskerRight τ H : (F.comp H).toLax ⟶ (G.comp H).toLax) =
      eqToHom (comp_toLax F H) ≫ LaxTightTrans.whiskerRight τ H.toLax ≫
        eqToHom (comp_toLax G H).symm :=
  rfl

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
  exact (eqToHom_conj_toPrelax _ _ _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)).symm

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
  change @CategoryStruct.comp (LaxDoubleFunctor D K) _ (F.comp H).toLax (G.comp H).toLax
      (G.comp K').toLax (whiskerRight τ H) (whiskerLeft G σ) = _
  rw [whiskerRight_eq_lax, whiskerLeft_eq_lax, LaxTightTrans.hcomp_def]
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

/-- Interchange between left and right whiskering of tight transformations between pseudo double
functors. -/
theorem whisker_exchange {F G : PseudoDoubleFunctor D E} {H K' : PseudoDoubleFunctor E K}
    (τ : F ⟶ G) (σ : H ⟶ K') :
    whiskerRight τ H ≫ whiskerLeft G σ = whiskerLeft F σ ≫ whiskerRight τ K' := by
  apply LaxTightTrans.ext_toPrelax
  simp only [comp_toPrelaxTightTrans, whiskerRight_toPrelaxTightTrans,
    whiskerLeft_toPrelaxTightTrans]
  exact PrelaxTightTrans.whisker_exchange τ.toPrelaxTightTrans σ.toPrelaxTightTrans

theorem id_hcomp_id (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K) :
    hcomp (𝟙 F) (𝟙 G) = 𝟙 (F.comp G) := by
  simp [hcomp_def]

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
