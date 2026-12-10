/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Prod

/-!
# Binary products of pseudo double categories

The componentwise product of pseudo double categories has strict projection double functors.
Pairing pseudo double functors and their tight transformations gives its universal property as
an isomorphism of hom-categories. Thus the product represents pairs of double functors, including
their transformation data.

The construction uses the componentwise product of Shulman, *Framed bicategories and monoidal
fibrations*, §2, and the double functors and transformations of Definitions 6.1 and 6.15.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace PseudoDoubleFunctor

variable (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  (E : Type u₂) [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

-- The object and loose-arrow maps must compute in the dependent cell projection lemmas.
/-- The strict first projection from a product of pseudo double categories. -/
@[expose] def fst : StrictPseudoDoubleFunctor (D × E) D where
  toFunctor := CategoryTheory.Prod.fst D E
  mapLoose m := m.1
  mapCell α := α.1
  mapCell_id _ := by simp
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit a := CellIso.refl (looseId a.1)
  mapComp m n := CellIso.refl (m.1 ⊙ n.1)
  mapUnit_naturality _ := by simp
  mapComp_naturality _ _ := by simp
  mapComp_assoc _ _ _ := by simp [PrelaxDoubleFunctor.mapGlobular_def, Globular.comp_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, hcomp_cellId]
  mapUnit_left _ := by simp [PrelaxDoubleFunctor.mapGlobular_def, Globular.comp_def,
    Globular.whiskerRight_def, hcomp_cellId]
  mapUnit_right _ := by simp [PrelaxDoubleFunctor.mapGlobular_def, Globular.comp_def,
    Globular.whiskerLeft_def, hcomp_cellId]
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

-- The object and loose-arrow maps must compute in the dependent cell projection lemmas.
/-- The strict second projection from a product of pseudo double categories. -/
@[expose] def snd : StrictPseudoDoubleFunctor (D × E) E where
  toFunctor := CategoryTheory.Prod.snd D E
  mapLoose m := m.2
  mapCell α := α.2
  mapCell_id _ := by simp
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit a := CellIso.refl (looseId a.2)
  mapComp m n := CellIso.refl (m.2 ⊙ n.2)
  mapUnit_naturality _ := by simp
  mapComp_naturality _ _ := by simp
  mapComp_assoc _ _ _ := by simp [PrelaxDoubleFunctor.mapGlobular_def, Globular.comp_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def, hcomp_cellId]
  mapUnit_left _ := by simp [PrelaxDoubleFunctor.mapGlobular_def, Globular.comp_def,
    Globular.whiskerRight_def, hcomp_cellId]
  mapUnit_right _ := by simp [PrelaxDoubleFunctor.mapGlobular_def, Globular.comp_def,
    Globular.whiskerLeft_def, hcomp_cellId]
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

variable {D E}
  {C : Type u₃} [Category.{v₃} C] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} C]

-- Exposed because the component lemmas and pairing of transformations use these dependent maps.
/-- Pair two pseudo double functors with a common source. -/
@[expose] def pair (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E) :
    PseudoDoubleFunctor C (D × E) where
  toFunctor := F.toFunctor.prod' G.toFunctor
  mapLoose m := (F.mapLoose m, G.mapLoose m)
  mapCell α := (F.mapCell α, G.mapCell α)
  mapCell_id m := Prod.ext (by simp) (by simp)
  mapCell_vcomp α β hf hg := Prod.ext (by simp) (by simp)
  mapUnit a := PseudoDoubleCategory.Prod.cellIsoEquiv.symm (F.mapUnit a, G.mapUnit a)
  mapComp m n := PseudoDoubleCategory.Prod.cellIsoEquiv.symm (F.mapComp m n, G.mapComp m n)
  mapUnit_naturality f := by
    repeat rw [PseudoDoubleCategory.Prod.cellIsoEquiv_symm_apply_hom]
    exact Prod.ext (F.mapUnit_naturality f) (G.mapUnit_naturality f)
  mapComp_naturality α β := by
    repeat rw [PseudoDoubleCategory.Prod.cellIsoEquiv_symm_apply_hom]
    exact Prod.ext (F.mapComp_naturality α β) (G.mapComp_naturality α β)
  mapComp_assoc m n p := by
    repeat rw [PseudoDoubleCategory.Prod.cellIsoEquiv_symm_apply_hom]
    exact Prod.ext
      (by simpa [PrelaxDoubleFunctor.mapGlobular_def] using F.mapComp_assoc m n p)
      (by simpa [PrelaxDoubleFunctor.mapGlobular_def] using G.mapComp_assoc m n p)
  mapUnit_left m := by
    repeat rw [PseudoDoubleCategory.Prod.cellIsoEquiv_symm_apply_hom]
    exact Prod.ext
      (by simpa [PrelaxDoubleFunctor.mapGlobular_def] using F.mapUnit_left m)
      (by simpa [PrelaxDoubleFunctor.mapGlobular_def] using G.mapUnit_left m)
  mapUnit_right m := by
    repeat rw [PseudoDoubleCategory.Prod.cellIsoEquiv_symm_apply_hom]
    exact Prod.ext
      (by simpa [PrelaxDoubleFunctor.mapGlobular_def] using F.mapUnit_right m)
      (by simpa [PrelaxDoubleFunctor.mapGlobular_def] using G.mapUnit_right m)

@[simp]
theorem _root_.TauCeti.PseudoDoubleFunctor.fst_obj (a : D × E) : (fst D E).obj a = a.1 := (rfl)

@[simp]
theorem _root_.TauCeti.PseudoDoubleFunctor.snd_obj (a : D × E) : (snd D E).obj a = a.2 := (rfl)

@[simp]
theorem fst_map {a b : D × E} (f : a ⟶ b) : (fst D E).map f = f.1 := (rfl)

@[simp]
theorem snd_map {a b : D × E} (f : a ⟶ b) : (snd D E).map f = f.2 := (rfl)

@[simp]
theorem fst_mapLoose {a b : D × E} (m : Loose a b) :
    (fst D E).mapLoose m = m.1 := (rfl)

@[simp]
theorem snd_mapLoose {a b : D × E} (m : Loose a b) :
    (snd D E).mapLoose m = m.2 := (rfl)

@[simp]
theorem fst_mapCell {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (fst D E).mapCell α = α.1 := (rfl)

@[simp]
theorem snd_mapCell {a b c d : D × E} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (snd D E).mapCell α = α.2 := (rfl)

@[simp]
theorem _root_.TauCeti.PseudoDoubleFunctor.fst_mapUnit (a : D × E) :
    (fst D E).mapUnit a = CellIso.refl (looseId a.1) := (rfl)

@[simp]
theorem _root_.TauCeti.PseudoDoubleFunctor.snd_mapUnit (a : D × E) :
    (snd D E).mapUnit a = CellIso.refl (looseId a.2) := (rfl)

@[simp]
theorem fst_mapComp {a b c : D × E} (m : Loose a b) (n : Loose b c) :
    (fst D E).mapComp m n = CellIso.refl (m.1 ⊙ n.1) := (rfl)

@[simp]
theorem snd_mapComp {a b c : D × E} (m : Loose a b) (n : Loose b c) :
    (snd D E).mapComp m n = CellIso.refl (m.2 ⊙ n.2) := (rfl)

@[simp]
theorem pair_obj (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E) (a : C) :
    (F.pair G).obj a = (F.obj a, G.obj a) := (rfl)

@[simp]
theorem pair_map (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E)
    {a b : C} (f : a ⟶ b) : (F.pair G).map f = (F.map f, G.map f) := (rfl)

@[simp]
theorem pair_mapLoose (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E)
    {a b : C} (m : Loose a b) : (F.pair G).mapLoose m = (F.mapLoose m, G.mapLoose m) := (rfl)

@[simp]
theorem pair_mapCell (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E)
    {a b c d : C} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) : (F.pair G).mapCell α = (F.mapCell α, G.mapCell α) := (rfl)

@[simp]
theorem pair_mapUnit_hom (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E) (a : C) :
    ((F.pair G).mapUnit a).hom = ((F.mapUnit a).hom, (G.mapUnit a).hom) :=
  PseudoDoubleCategory.Prod.cellIsoEquiv_symm_apply_hom _

@[simp]
theorem pair_mapUnit_inv (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E) (a : C) :
    ((F.pair G).mapUnit a).inv = ((F.mapUnit a).inv, (G.mapUnit a).inv) :=
  PseudoDoubleCategory.Prod.cellIsoEquiv_symm_apply_inv _

@[simp]
theorem pair_mapComp_hom (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E)
    {a b c : C} (m : Loose a b) (n : Loose b c) :
    ((F.pair G).mapComp m n).hom = ((F.mapComp m n).hom, (G.mapComp m n).hom) :=
  PseudoDoubleCategory.Prod.cellIsoEquiv_symm_apply_hom _

@[simp]
theorem pair_mapComp_inv (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E)
    {a b c : C} (m : Loose a b) (n : Loose b c) :
    ((F.pair G).mapComp m n).inv = ((F.mapComp m n).inv, (G.mapComp m n).inv) :=
  PseudoDoubleCategory.Prod.cellIsoEquiv_symm_apply_inv _

private theorem fst_mapGlobular {a b : D × E} {m n : Loose a b} (α : Globular m n) :
    (fst D E).mapGlobular α = α.1 :=
  (PrelaxDoubleFunctor.mapGlobular_def _ α).trans (PseudoDoubleCategoryStruct.Cell.cast_rfl _)

private theorem snd_mapGlobular {a b : D × E} {m n : Loose a b} (α : Globular m n) :
    (snd D E).mapGlobular α = α.2 :=
  (PrelaxDoubleFunctor.mapGlobular_def _ α).trans (PseudoDoubleCategoryStruct.Cell.cast_rfl _)

private theorem globularIso_refl_trans_hom {a b : D} {m n : Loose a b}
    (α : GlobularIso m n) :
    ((CellIso.refl m).trans α (Iso.refl_trans (Iso.refl a))
      (Iso.refl_trans (Iso.refl b))).hom = α.hom := by
  rw [CellIso.trans_hom, CellIso.refl_hom]
  exact PseudoDoubleCategory.id_vcomp α.hom

private theorem comp_fst_mapUnit_hom (F : PseudoDoubleFunctor C (D × E)) (a : C) :
    ((F.comp (fst D E).toPseudoDoubleFunctor).mapUnit a).hom = (F.mapUnit a).hom.1 :=
  (globularIso_refl_trans_hom _).trans
    ((PrelaxDoubleFunctor.mapGlobularIso_hom _ _).trans (fst_mapGlobular _))

private theorem comp_fst_mapComp_hom (F : PseudoDoubleFunctor C (D × E)) {a b c : C}
    (m : Loose a b) (n : Loose b c) :
    ((F.comp (fst D E).toPseudoDoubleFunctor).mapComp m n).hom = (F.mapComp m n).hom.1 :=
  (globularIso_refl_trans_hom _).trans
    ((PrelaxDoubleFunctor.mapGlobularIso_hom _ _).trans (fst_mapGlobular _))

private theorem comp_snd_mapUnit_hom (F : PseudoDoubleFunctor C (D × E)) (a : C) :
    ((F.comp (snd D E).toPseudoDoubleFunctor).mapUnit a).hom = (F.mapUnit a).hom.2 :=
  (globularIso_refl_trans_hom _).trans
    ((PrelaxDoubleFunctor.mapGlobularIso_hom _ _).trans (snd_mapGlobular _))

private theorem comp_snd_mapComp_hom (F : PseudoDoubleFunctor C (D × E)) {a b c : C}
    (m : Loose a b) (n : Loose b c) :
    ((F.comp (snd D E).toPseudoDoubleFunctor).mapComp m n).hom = (F.mapComp m n).hom.2 :=
  (globularIso_refl_trans_hom _).trans
    ((PrelaxDoubleFunctor.mapGlobularIso_hom _ _).trans (snd_mapGlobular _))

/-- Pairing followed by the first projection returns the first double functor. -/
@[simp]
theorem pair_comp_fst (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E) :
    (F.pair G).comp (fst D E).toPseudoDoubleFunctor = F :=
  ext_toLax <| LaxDoubleFunctor.hext
    (PrelaxDoubleFunctor.hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl))
    (fun a ↦ heq_of_eq (by
      rw [toLax_mapUnit, comp_fst_mapUnit_hom, pair_mapUnit_hom, toLax_mapUnit]))
    (fun m n ↦ heq_of_eq (by
      rw [toLax_mapComp, comp_fst_mapComp_hom, pair_mapComp_hom, toLax_mapComp]))

/-- Pairing followed by the second projection returns the second double functor. -/
@[simp]
theorem pair_comp_snd (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E) :
    (F.pair G).comp (snd D E).toPseudoDoubleFunctor = G :=
  ext_toLax <| LaxDoubleFunctor.hext
    (PrelaxDoubleFunctor.hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl))
    (fun a ↦ heq_of_eq (by
      rw [toLax_mapUnit, comp_snd_mapUnit_hom, pair_mapUnit_hom, toLax_mapUnit]))
    (fun m n ↦ heq_of_eq (by
      rw [toLax_mapComp, comp_snd_mapComp_hom, pair_mapComp_hom, toLax_mapComp]))

/-- A double functor into a product is the pairing of its projections. -/
@[simp]
theorem pair_fst_snd (F : PseudoDoubleFunctor C (D × E)) :
    (F.comp (fst D E).toPseudoDoubleFunctor).pair
      (F.comp (snd D E).toPseudoDoubleFunctor) = F :=
  ext_toLax <| LaxDoubleFunctor.hext
    (PrelaxDoubleFunctor.hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl))
    (fun a ↦ heq_of_eq (by
      rw [toLax_mapUnit, pair_mapUnit_hom, comp_fst_mapUnit_hom, comp_snd_mapUnit_hom,
        toLax_mapUnit]
      exact Prod.mk.eta))
    (fun m n ↦ heq_of_eq (by
      rw [toLax_mapComp, pair_mapComp_hom, comp_fst_mapComp_hom, comp_snd_mapComp_hom,
        toLax_mapComp]
      exact Prod.mk.eta))

-- Exposed so the frames of the loose component lemma compute.
/-- Pair tight transformations componentwise. -/
@[expose] def pairTrans {F F' : PseudoDoubleFunctor C D} {G G' : PseudoDoubleFunctor C E}
    (τ : F ⟶ F') (σ : G ⟶ G') : F.pair G ⟶ F'.pair G' where
  app a := (τ.app a, σ.app a)
  naturality {_ _} f := CategoryTheory.Prod.hom_ext (τ.naturality f) (σ.naturality f)
  appLoose m := (τ.appLoose m, σ.appLoose m)
  naturality_cell α := Prod.ext (τ.naturality_cell α) (σ.naturality_cell α)
  mapUnit_compat a := by
    simp only [toLax_mapUnit, pair_mapUnit_hom]
    exact Prod.ext (τ.mapUnit_compat a) (σ.mapUnit_compat a)
  mapComp_compat m n := by
    simp only [toLax_mapComp, pair_mapComp_hom]
    exact Prod.ext (τ.mapComp_compat m n) (σ.mapComp_compat m n)

@[simp]
theorem pairTrans_app {F F' : PseudoDoubleFunctor C D} {G G' : PseudoDoubleFunctor C E}
    (τ : F ⟶ F') (σ : G ⟶ G') (a : C) : (pairTrans τ σ).app a = (τ.app a, σ.app a) := (rfl)

@[simp]
theorem pairTrans_appLoose {F F' : PseudoDoubleFunctor C D} {G G' : PseudoDoubleFunctor C E}
    (τ : F ⟶ F') (σ : G ⟶ G') {a b : C} (m : Loose a b) :
    (pairTrans τ σ).appLoose m = (τ.appLoose m, σ.appLoose m) := (rfl)

@[simp]
theorem pairTrans_id (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E) :
    pairTrans (𝟙 F) (𝟙 G) = 𝟙 (F.pair G) :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.ext' (fun _ ↦ rfl) (fun _ ↦ HEq.rfl))

@[simp]
theorem pairTrans_comp {F F' F'' : PseudoDoubleFunctor C D}
    {G G' G'' : PseudoDoubleFunctor C E}
    (τ : F ⟶ F') (τ' : F' ⟶ F'') (σ : G ⟶ G') (σ' : G' ⟶ G'') :
    pairTrans (τ ≫ τ') (σ ≫ σ') = pairTrans τ σ ≫ pairTrans τ' σ' :=
  LaxTightTrans.ext_toPrelax (PrelaxTightTrans.ext' (fun _ ↦ rfl) (fun _ ↦ HEq.rfl))

private theorem heq_prod_mk.{u, v} {α α' : Type u} {β β' : Type v}
    {a : α} {a' : α'} {b : β} {b' : β'}
    (ha : HEq a a') (hb : HEq b b') : HEq (a, b) (a', b') := by
  cases ha
  cases hb
  rfl

private theorem whiskerRight_fst_app {F G : PseudoDoubleFunctor C (D × E)} (τ : F ⟶ G) (a : C) :
    (whiskerRight τ (fst D E).toPseudoDoubleFunctor).app a = (τ.app a).1 := by
  rw [whiskerRight_toPrelaxTightTrans, PrelaxTightTrans.whiskerRight_toNatTrans,
    Functor.whiskerRight_app, fst_map]

private theorem whiskerRight_snd_app {F G : PseudoDoubleFunctor C (D × E)} (τ : F ⟶ G) (a : C) :
    (whiskerRight τ (snd D E).toPseudoDoubleFunctor).app a = (τ.app a).2 := by
  rw [whiskerRight_toPrelaxTightTrans, PrelaxTightTrans.whiskerRight_toNatTrans,
    Functor.whiskerRight_app, snd_map]

variable (C D E)

-- The object map must compute in the types of the morphism formulas.
/-- Pairing as a functor on the categories of double functors and tight transformations. -/
@[expose] def prodFunctorToFunctorProd :
    PseudoDoubleFunctor C D × PseudoDoubleFunctor C E ⥤ PseudoDoubleFunctor C (D × E) where
  obj F := F.1.pair F.2
  map τ := pairTrans τ.1 τ.2
  map_id F := pairTrans_id F.1 F.2
  map_comp τ σ := pairTrans_comp τ.1 σ.1 τ.2 σ.2

-- The object map must compute in the types of the morphism formulas.
/-- Postcomposition with the two projections as a functor on hom-categories. -/
@[expose] def functorProdToProdFunctor :
    PseudoDoubleFunctor C (D × E) ⥤ PseudoDoubleFunctor C D × PseudoDoubleFunctor C E where
  obj F := (F.comp (fst D E).toPseudoDoubleFunctor, F.comp (snd D E).toPseudoDoubleFunctor)
  map τ := (whiskerRight τ (fst D E).toPseudoDoubleFunctor,
    whiskerRight τ (snd D E).toPseudoDoubleFunctor)
  map_id _ := CategoryTheory.Prod.hom_ext (by simp) (by simp)
  map_comp _ _ := CategoryTheory.Prod.hom_ext (by simp) (by simp)

/-- Projecting and pairing is the identity on the category of double functors into a product. -/
@[simp]
theorem functorProdToProdFunctor_comp_prodFunctorToFunctorProd :
    functorProdToProdFunctor (C := C) (D := D) (E := E) ⋙
      prodFunctorToFunctorProd (C := C) (D := D) (E := E) =
      𝟭 (PseudoDoubleFunctor C (D × E)) := by
  apply Functor.hext (fun F ↦ pair_fst_snd F)
  intro F G τ
  apply LaxTightTrans.hext
    (congrArg toLax (pair_fst_snd F)) (congrArg toLax (pair_fst_snd G))
  · intro a
    dsimp only [Functor.comp_map, Functor.id_map, functorProdToProdFunctor,
      prodFunctorToFunctorProd]
    exact heq_of_eq (by
      rw [pairTrans_app, whiskerRight_fst_app, whiskerRight_snd_app]
      exact CategoryTheory.Prod.hom_ext rfl rfl)
  · intro a b m
    have h₁ : HEq ((whiskerRight τ (fst D E).toPseudoDoubleFunctor).appLoose m)
        (τ.appLoose m).1 := whiskerRight_appLoose_heq τ (fst D E).toPseudoDoubleFunctor m
    have h₂ : HEq ((whiskerRight τ (snd D E).toPseudoDoubleFunctor).appLoose m)
        (τ.appLoose m).2 := whiskerRight_appLoose_heq τ (snd D E).toPseudoDoubleFunctor m
    dsimp only [Functor.comp_map, Functor.id_map, functorProdToProdFunctor,
      prodFunctorToFunctorProd, pairTrans]
    exact heq_prod_mk h₁ h₂

/-- Pairing and projecting is the identity on the product of double-functor categories. -/
@[simp]
theorem prodFunctorToFunctorProd_comp_functorProdToProdFunctor :
    prodFunctorToFunctorProd (C := C) (D := D) (E := E) ⋙
      functorProdToProdFunctor (C := C) (D := D) (E := E) =
      𝟭 (PseudoDoubleFunctor C D × PseudoDoubleFunctor C E) := by
  apply Functor.hext (fun F ↦ Prod.ext (pair_comp_fst F.1 F.2) (pair_comp_snd F.1 F.2))
  intro F G τ
  have h₁ : HEq
      (((prodFunctorToFunctorProd (C := C) (D := D) (E := E) ⋙
        functorProdToProdFunctor (C := C) (D := D) (E := E)).map τ).1) τ.1 := by
    apply LaxTightTrans.hext
      (congrArg toLax (pair_comp_fst F.1 F.2)) (congrArg toLax (pair_comp_fst G.1 G.2))
    · intro a
      dsimp only [Functor.comp_map, functorProdToProdFunctor, prodFunctorToFunctorProd]
      exact heq_of_eq (by rw [whiskerRight_fst_app, pairTrans_app])
    · intro a b m
      exact whiskerRight_appLoose_heq (pairTrans τ.1 τ.2) (fst D E).toPseudoDoubleFunctor m
  have h₂ : HEq
      (((prodFunctorToFunctorProd (C := C) (D := D) (E := E) ⋙
        functorProdToProdFunctor (C := C) (D := D) (E := E)).map τ).2) τ.2 := by
    apply LaxTightTrans.hext
      (congrArg toLax (pair_comp_snd F.1 F.2)) (congrArg toLax (pair_comp_snd G.1 G.2))
    · intro a
      dsimp only [Functor.comp_map, functorProdToProdFunctor, prodFunctorToFunctorProd]
      exact heq_of_eq (by rw [whiskerRight_snd_app, pairTrans_app])
    · intro a b m
      exact whiskerRight_appLoose_heq (pairTrans τ.1 τ.2) (snd D E).toPseudoDoubleFunctor m
  exact heq_prod_mk h₁ h₂

-- Exposed so the hom-category isomorphism retains its computational object maps.
/-- The binary product represents pairs of double functors and pairs of tight transformations. -/
@[expose] def prodIso : IsoCat (PseudoDoubleFunctor C (D × E))
    (PseudoDoubleFunctor C D × PseudoDoubleFunctor C E) where
  functor := functorProdToProdFunctor (C := C) (D := D) (E := E)
  inverse := prodFunctorToFunctorProd (C := C) (D := D) (E := E)
  unit_eq := (functorProdToProdFunctor_comp_prodFunctorToFunctorProd
    (C := C) (D := D) (E := E)).symm
  counit_eq := prodFunctorToFunctorProd_comp_functorProdToProdFunctor
    (C := C) (D := D) (E := E)

@[simp]
theorem _root_.TauCeti.PseudoDoubleFunctor.prodFunctorToFunctorProd_obj
    (F : PseudoDoubleFunctor C D × PseudoDoubleFunctor C E) :
    (prodFunctorToFunctorProd (C := C) (D := D) (E := E)).obj F = F.1.pair F.2 := (rfl)

@[simp]
theorem prodFunctorToFunctorProd_map
    {F G : PseudoDoubleFunctor C D × PseudoDoubleFunctor C E} (τ : F ⟶ G) :
    (prodFunctorToFunctorProd (C := C) (D := D) (E := E)).map τ = pairTrans τ.1 τ.2 := (rfl)

@[simp]
theorem functorProdToProdFunctor_obj (F : PseudoDoubleFunctor C (D × E)) :
    (functorProdToProdFunctor (C := C) (D := D) (E := E)).obj F =
      (F.comp (fst D E).toPseudoDoubleFunctor, F.comp (snd D E).toPseudoDoubleFunctor) := (rfl)

@[simp]
theorem functorProdToProdFunctor_map {F G : PseudoDoubleFunctor C (D × E)} (τ : F ⟶ G) :
    (functorProdToProdFunctor (C := C) (D := D) (E := E)).map τ =
      (whiskerRight τ (fst D E).toPseudoDoubleFunctor,
        whiskerRight τ (snd D E).toPseudoDoubleFunctor) := (rfl)

@[simp]
theorem prodIso_functor : (prodIso (C := C) (D := D) (E := E)).functor =
    functorProdToProdFunctor (C := C) (D := D) (E := E) := (rfl)

@[simp]
theorem prodIso_inverse : (prodIso (C := C) (D := D) (E := E)).inverse =
    prodFunctorToFunctorProd (C := C) (D := D) (E := E) := (rfl)

/-- The diagonal double functor is strict. -/
@[expose] def diag : StrictPseudoDoubleFunctor D (D × D) where
  __ := (id D).pair (id D)
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso a := by
    refine Eq.trans (b := CellIso.refl (a := (a, a)) (b := (a, a)) (looseId a, looseId a))
      ?_ (GlobularIso.eqToIso_rfl _).symm
    apply CellIso.ext_hom
    rw [pair_mapUnit_hom, id_mapUnit, CellIso.refl_hom, CellIso.refl_hom]
    exact Prod.ext
      (by rw [PseudoDoubleCategory.Prod.cellId_fst])
      (by rw [PseudoDoubleCategory.Prod.cellId_snd])
  mapComp_eq_eqToIso {a _ c} m n := by
    refine Eq.trans (b := CellIso.refl (a := (a, a)) (b := (c, c)) (m ⊙ n, m ⊙ n))
      ?_ (GlobularIso.eqToIso_rfl _).symm
    apply CellIso.ext_hom
    rw [pair_mapComp_hom, id_mapComp, CellIso.refl_hom, CellIso.refl_hom]
    exact Prod.ext
      (by rw [PseudoDoubleCategory.Prod.cellId_fst])
      (by rw [PseudoDoubleCategory.Prod.cellId_snd])

@[simp]
theorem diag_toPseudoDoubleFunctor : (diag D).toPseudoDoubleFunctor = (id D).pair (id D) := (rfl)

end PseudoDoubleFunctor

namespace DblCat

universe u v w x

-- Exposed so the object type and double-category instances can be recovered from the bundle.
/-- The componentwise product, bundled as a pseudo double category. -/
@[expose] def prod (D E : DblCat.{u, v, w, x}) : DblCat.{u, v, w, x} := of (D × E)

@[simp]
theorem coe_prod (D E : DblCat.{u, v, w, x}) : (prod D E : Type u) = (D × E) := (rfl)

variable (C D E : DblCat.{u, v, w, x})

/-- First projection from the product in the 2-category of pseudo double categories. -/
@[expose] def fst : prod D E ⟶ D := (PseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor

/-- Second projection from the product in the 2-category of pseudo double categories. -/
@[expose] def snd : prod D E ⟶ E := (PseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor

@[simp]
theorem fst_def : fst D E = (PseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor := (rfl)

@[simp]
theorem snd_def : snd D E = (PseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor := (rfl)

-- The object maps of both directions must compute in the transformation formulas below.
/-- The product universal property, including tight transformations, in `DblCat`. -/
@[expose] def prodHomIso : IsoCat (C ⟶ prod D E) ((C ⟶ D) × (C ⟶ E)) :=
  PseudoDoubleFunctor.prodIso (C := C) (D := D) (E := E)

@[simp]
theorem prodHomIso_functor_obj (F : C ⟶ prod D E) :
    (prodHomIso C D E).functor.obj F = (F ≫ fst D E, F ≫ snd D E) := (rfl)

@[simp]
theorem prodHomIso_inverse_obj (F : C ⟶ D) (G : C ⟶ E) :
    (prodHomIso C D E).inverse.obj (F, G) = F.pair G := (rfl)

@[simp]
theorem prodHomIso_functor_map {F G : C ⟶ prod D E} (τ : F ⟶ G) :
    (prodHomIso C D E).functor.map τ =
      (PseudoDoubleFunctor.whiskerRight τ (fst D E),
        PseudoDoubleFunctor.whiskerRight τ (snd D E)) := (rfl)

@[simp]
theorem prodHomIso_inverse_map {F F' : C ⟶ D} {G G' : C ⟶ E}
    (τ : F ⟶ F') (σ : G ⟶ G') :
    (prodHomIso C D E).inverse.map (X := (F, G)) (Y := (F', G')) (τ, σ) =
      PseudoDoubleFunctor.pairTrans τ σ := (rfl)

end DblCat
end TauCeti
