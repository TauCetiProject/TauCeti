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
  mapUnit a :=
    { hom := ((F.mapUnit a).hom, (G.mapUnit a).hom)
      inv := ((F.mapUnit a).inv, (G.mapUnit a).inv)
      hom_inv_id := Prod.ext (F.mapUnit a).hom_inv_id (G.mapUnit a).hom_inv_id
      inv_hom_id := Prod.ext (F.mapUnit a).inv_hom_id (G.mapUnit a).inv_hom_id }
  mapComp m n :=
    { hom := ((F.mapComp m n).hom, (G.mapComp m n).hom)
      inv := ((F.mapComp m n).inv, (G.mapComp m n).inv)
      hom_inv_id := Prod.ext (F.mapComp m n).hom_inv_id (G.mapComp m n).hom_inv_id
      inv_hom_id := Prod.ext (F.mapComp m n).inv_hom_id (G.mapComp m n).inv_hom_id }
  mapUnit_naturality f := Prod.ext (F.mapUnit_naturality f) (G.mapUnit_naturality f)
  mapComp_naturality α β := Prod.ext (F.mapComp_naturality α β) (G.mapComp_naturality α β)
  mapComp_assoc m n p := Prod.ext
    (by simpa [PrelaxDoubleFunctor.mapGlobular_def] using F.mapComp_assoc m n p)
    (by simpa [PrelaxDoubleFunctor.mapGlobular_def] using G.mapComp_assoc m n p)
  mapUnit_left m := Prod.ext
    (by simpa [PrelaxDoubleFunctor.mapGlobular_def] using F.mapUnit_left m)
    (by simpa [PrelaxDoubleFunctor.mapGlobular_def] using G.mapUnit_left m)
  mapUnit_right m := Prod.ext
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
    ((F.pair G).mapUnit a).hom = ((F.mapUnit a).hom, (G.mapUnit a).hom) := (rfl)

@[simp]
theorem pair_mapUnit_inv (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E) (a : C) :
    ((F.pair G).mapUnit a).inv = ((F.mapUnit a).inv, (G.mapUnit a).inv) := (rfl)

@[simp]
theorem pair_mapComp_hom (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E)
    {a b c : C} (m : Loose a b) (n : Loose b c) :
    ((F.pair G).mapComp m n).hom = ((F.mapComp m n).hom, (G.mapComp m n).hom) := (rfl)

@[simp]
theorem pair_mapComp_inv (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E)
    {a b c : C} (m : Loose a b) (n : Loose b c) :
    ((F.pair G).mapComp m n).inv = ((F.mapComp m n).inv, (G.mapComp m n).inv) := (rfl)

/-- Pairing followed by the first projection returns the first double functor. -/
@[simp]
theorem pair_comp_fst (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E) :
    (F.pair G).comp (fst D E).toPseudoDoubleFunctor = F := by
  apply ext_toLax
  apply LaxDoubleFunctor.hext
  · exact PrelaxDoubleFunctor.hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  · intro a
    exact heq_of_eq (by
      rw [toLax_mapUnit, comp_mapUnit, CellIso.trans_hom,
        PrelaxDoubleFunctor.mapGlobularIso_hom]
      simp [fst, pair, PrelaxDoubleFunctor.mapGlobular_def]
      rfl)
  · intro a b c m n
    exact heq_of_eq (by
      rw [toLax_mapComp, comp_mapComp, CellIso.trans_hom,
        PrelaxDoubleFunctor.mapGlobularIso_hom]
      simp [fst, pair, PrelaxDoubleFunctor.mapGlobular_def]
      rfl)

/-- Pairing followed by the second projection returns the second double functor. -/
@[simp]
theorem pair_comp_snd (F : PseudoDoubleFunctor C D) (G : PseudoDoubleFunctor C E) :
    (F.pair G).comp (snd D E).toPseudoDoubleFunctor = G := by
  apply ext_toLax
  apply LaxDoubleFunctor.hext
  · exact PrelaxDoubleFunctor.hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  · intro a
    exact heq_of_eq (by
      rw [toLax_mapUnit, comp_mapUnit, CellIso.trans_hom,
        PrelaxDoubleFunctor.mapGlobularIso_hom]
      simp [snd, pair, PrelaxDoubleFunctor.mapGlobular_def]
      rfl)
  · intro a b c m n
    exact heq_of_eq (by
      rw [toLax_mapComp, comp_mapComp, CellIso.trans_hom,
        PrelaxDoubleFunctor.mapGlobularIso_hom]
      simp [snd, pair, PrelaxDoubleFunctor.mapGlobular_def]
      rfl)

/-- A double functor into a product is the pairing of its projections. -/
@[simp]
theorem pair_fst_snd (F : PseudoDoubleFunctor C (D × E)) :
    (F.comp (fst D E).toPseudoDoubleFunctor).pair
      (F.comp (snd D E).toPseudoDoubleFunctor) = F := by
  apply ext_toLax
  apply LaxDoubleFunctor.hext
  · exact PrelaxDoubleFunctor.hext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  · intro a
    exact heq_of_eq (by
      simp only [toLax_mapUnit, pair_mapUnit_hom, comp_mapUnit, CellIso.trans_hom,
        PrelaxDoubleFunctor.mapGlobularIso_hom]
      simp [fst, snd, PrelaxDoubleFunctor.mapGlobular_def]
      rfl)
  · intro a b c m n
    exact heq_of_eq (by
      simp only [toLax_mapComp, pair_mapComp_hom, comp_mapComp, CellIso.trans_hom,
        PrelaxDoubleFunctor.mapGlobularIso_hom]
      simp [fst, snd, PrelaxDoubleFunctor.mapGlobular_def]
      rfl)

-- Exposed so the frames of the loose component lemma compute.
/-- Pair tight transformations componentwise. -/
@[expose] def pairTrans {F F' : PseudoDoubleFunctor C D} {G G' : PseudoDoubleFunctor C E}
    (τ : F ⟶ F') (σ : G ⟶ G') : F.pair G ⟶ F'.pair G' where
  app a := (τ.app a, σ.app a)
  naturality {_ _} f := CategoryTheory.Prod.hom_ext (τ.naturality f) (σ.naturality f)
  appLoose m := (τ.appLoose m, σ.appLoose m)
  naturality_cell α := Prod.ext (τ.naturality_cell α) (σ.naturality_cell α)
  mapUnit_compat a := Prod.ext (τ.mapUnit_compat a) (σ.mapUnit_compat a)
  mapComp_compat m n := Prod.ext (τ.mapComp_compat m n) (σ.mapComp_compat m n)

@[simp]
theorem pairTrans_app {F F' : PseudoDoubleFunctor C D} {G G' : PseudoDoubleFunctor C E}
    (τ : F ⟶ F') (σ : G ⟶ G') (a : C) : (pairTrans τ σ).app a = (τ.app a, σ.app a) := (rfl)

@[simp]
theorem pairTrans_appLoose {F F' : PseudoDoubleFunctor C D} {G G' : PseudoDoubleFunctor C E}
    (τ : F ⟶ F') (σ : G ⟶ G') {a b : C} (m : Loose a b) :
    (pairTrans τ σ).appLoose m = (τ.appLoose m, σ.appLoose m) := (rfl)

variable (C D E)

-- The object map must compute in the types of the morphism formulas.
/-- Pairing as a functor on the categories of double functors and tight transformations. -/
@[expose] def pairFunctor :
    PseudoDoubleFunctor C D × PseudoDoubleFunctor C E ⥤ PseudoDoubleFunctor C (D × E) where
  obj F := F.1.pair F.2
  map τ := pairTrans τ.1 τ.2
  map_id _ := LaxTightTrans.ext_toPrelax
    (PrelaxTightTrans.ext' (fun _ ↦ rfl) (fun _ ↦ HEq.rfl))
  map_comp _ _ := LaxTightTrans.ext_toPrelax
    (PrelaxTightTrans.ext' (fun _ ↦ rfl) (fun _ ↦ HEq.rfl))

-- The object map must compute in the types of the morphism formulas.
/-- Postcomposition with the two projections as a functor on hom-categories. -/
@[expose] def projectFunctor :
    PseudoDoubleFunctor C (D × E) ⥤ PseudoDoubleFunctor C D × PseudoDoubleFunctor C E where
  obj F := (F.comp (fst D E).toPseudoDoubleFunctor, F.comp (snd D E).toPseudoDoubleFunctor)
  map τ := (whiskerRight τ (fst D E).toPseudoDoubleFunctor,
    whiskerRight τ (snd D E).toPseudoDoubleFunctor)
  map_id _ := CategoryTheory.Prod.hom_ext (by simp) (by simp)
  map_comp _ _ := CategoryTheory.Prod.hom_ext (by simp) (by simp)

/-- Projecting and pairing is the identity on the category of double functors into a product. -/
@[simp]
theorem projectFunctor_comp_pairFunctor :
    projectFunctor (C := C) (D := D) (E := E) ⋙ pairFunctor (C := C) (D := D) (E := E) =
      𝟭 (PseudoDoubleFunctor C (D × E)) := by
  apply Functor.hext (fun F ↦ pair_fst_snd F)
  intro F G τ
  apply LaxTightTrans.hext
    (congrArg toLax (pair_fst_snd F)) (congrArg toLax (pair_fst_snd G))
  · intro a
    simp [projectFunctor, pairFunctor, pairTrans]
    rfl
  · intro a b m
    have h₁ : HEq ((whiskerRight τ (fst D E).toPseudoDoubleFunctor).appLoose m)
        (τ.appLoose m).1 := whiskerRight_appLoose_heq τ (fst D E).toPseudoDoubleFunctor m
    have h₂ : HEq ((whiskerRight τ (snd D E).toPseudoDoubleFunctor).appLoose m)
        (τ.appLoose m).2 := whiskerRight_appLoose_heq τ (snd D E).toPseudoDoubleFunctor m
    dsimp only [Functor.comp_map, Functor.id_map, projectFunctor, pairFunctor, pairTrans]
    have hprod {α α' : Type x₁} {β β' : Type x₂}
        {a : α} {a' : α'} {b : β} {b' : β'}
        (ha : HEq a a') (hb : HEq b b') : HEq (a, b) (a', b') := by
      cases ha
      cases hb
      rfl
    exact hprod h₁ h₂

/-- Pairing and projecting is the identity on the product of double-functor categories. -/
@[simp]
theorem pairFunctor_comp_projectFunctor :
    pairFunctor (C := C) (D := D) (E := E) ⋙ projectFunctor (C := C) (D := D) (E := E) =
      𝟭 (PseudoDoubleFunctor C D × PseudoDoubleFunctor C E) := by
  apply Functor.hext (fun F ↦ Prod.ext (pair_comp_fst F.1 F.2) (pair_comp_snd F.1 F.2))
  intro F G τ
  have h₁ : HEq
      (((pairFunctor (C := C) (D := D) (E := E) ⋙
        projectFunctor (C := C) (D := D) (E := E)).map τ).1) τ.1 := by
    apply LaxTightTrans.hext
      (congrArg toLax (pair_comp_fst F.1 F.2)) (congrArg toLax (pair_comp_fst G.1 G.2))
    · intro a
      simp [projectFunctor, pairFunctor, pairTrans]
      rfl
    · intro a b m
      exact whiskerRight_appLoose_heq (pairTrans τ.1 τ.2) (fst D E).toPseudoDoubleFunctor m
  have h₂ : HEq
      (((pairFunctor (C := C) (D := D) (E := E) ⋙
        projectFunctor (C := C) (D := D) (E := E)).map τ).2) τ.2 := by
    apply LaxTightTrans.hext
      (congrArg toLax (pair_comp_snd F.1 F.2)) (congrArg toLax (pair_comp_snd G.1 G.2))
    · intro a
      simp [projectFunctor, pairFunctor, pairTrans]
      rfl
    · intro a b m
      exact whiskerRight_appLoose_heq (pairTrans τ.1 τ.2) (snd D E).toPseudoDoubleFunctor m
  have hprod {α α' : Type (max u₃ w₃ v₁ x₁)} {β β' : Type (max u₃ w₃ v₂ x₂)}
      {a : α} {a' : α'} {b : β} {b' : β'}
      (ha : HEq a a') (hb : HEq b b') : HEq (a, b) (a', b') := by
    cases ha
    cases hb
    rfl
  exact hprod h₁ h₂

-- Exposed so the hom-category isomorphism retains its computational object maps.
/-- The binary product represents pairs of double functors and pairs of tight transformations. -/
@[expose] def prodIso : IsoCat (PseudoDoubleFunctor C (D × E))
    (PseudoDoubleFunctor C D × PseudoDoubleFunctor C E) where
  functor := projectFunctor (C := C) (D := D) (E := E)
  inverse := pairFunctor (C := C) (D := D) (E := E)
  unit_eq := (projectFunctor_comp_pairFunctor (C := C) (D := D) (E := E)).symm
  counit_eq := pairFunctor_comp_projectFunctor (C := C) (D := D) (E := E)

@[simp]
theorem _root_.TauCeti.PseudoDoubleFunctor.pairFunctor_obj
    (F : PseudoDoubleFunctor C D × PseudoDoubleFunctor C E) :
    (pairFunctor (C := C) (D := D) (E := E)).obj F = F.1.pair F.2 := (rfl)

@[simp]
theorem pairFunctor_map {F G : PseudoDoubleFunctor C D × PseudoDoubleFunctor C E} (τ : F ⟶ G) :
    (pairFunctor (C := C) (D := D) (E := E)).map τ = pairTrans τ.1 τ.2 := (rfl)

@[simp]
theorem projectFunctor_obj (F : PseudoDoubleFunctor C (D × E)) :
    (projectFunctor (C := C) (D := D) (E := E)).obj F =
      (F.comp (fst D E).toPseudoDoubleFunctor, F.comp (snd D E).toPseudoDoubleFunctor) := (rfl)

@[simp]
theorem projectFunctor_map {F G : PseudoDoubleFunctor C (D × E)} (τ : F ⟶ G) :
    (projectFunctor (C := C) (D := D) (E := E)).map τ =
      (whiskerRight τ (fst D E).toPseudoDoubleFunctor,
        whiskerRight τ (snd D E).toPseudoDoubleFunctor) := (rfl)

@[simp]
theorem prodIso_functor : (prodIso (C := C) (D := D) (E := E)).functor =
    projectFunctor (C := C) (D := D) (E := E) := (rfl)

@[simp]
theorem prodIso_inverse : (prodIso (C := C) (D := D) (E := E)).inverse =
    pairFunctor (C := C) (D := D) (E := E) := (rfl)

/-- The diagonal double functor is strict. -/
@[expose] def diag : StrictPseudoDoubleFunctor D (D × D) where
  __ := (id D).pair (id D)
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso a := by
    dsimp only [pair, id, PrelaxDoubleFunctor.id]
    apply CellIso.ext_hom
    simp
    rfl
  mapComp_eq_eqToIso m n := by
    dsimp only [pair, id, PrelaxDoubleFunctor.id]
    apply CellIso.ext_hom
    simp
    rfl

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
