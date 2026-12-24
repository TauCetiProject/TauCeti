/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Equivalence
public import TauCeti.CategoryTheory.Bicategory.Biequivalence
import TauCeti.CategoryTheory.Bicategory.Functor.Prelax
import TauCeti.CategoryTheory.Bicategory.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Iso.HEq

/-!
# Comparing singleton inclusion and recursive reduction

Singleton inclusion followed by recursive path reduction is the identity on the
represented generator bicategory, including its unit and composition comparisons.
In the other direction, the recursive path comparisons form a strong transformation
with identity object components. These comparisons give a biequivalence between the
generator and path bicategories, without any strictness assumption on the chosen
composites. Only a horizontal representation is required; transposition gives the
vertical comparison, and the construction allows an empty vertical generating quiver.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Proposition 2.7 and Remark 3.5.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory.HorizontalRepresentation

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

variable {O : Type u} {H : Quiver.{h} O} {V : Category.{v} O}
  {D : StrictDoubleCategory.{s} O (pathCategory O H) V}
  (R : D.HorizontalRepresentation)

/-- Singleton inclusion followed by recursive reduction is the identity
pseudofunctor, including both comparison isomorphisms. -/
@[simp]
theorem singletonPseudofunctor_comp_repPseudofunctor :
    R.singletonPseudofunctor.comp R.repPseudofunctor =
      Pseudofunctor.id R.GeneratorBicategory := by
  refine Pseudofunctor.hext ?_ ?_ ?_
  · refine PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) ?_
    rintro ⟨a⟩ ⟨b⟩ f g α
    apply heq_of_eq
    apply InducedCategory.hom_ext
    rw [Pseudofunctor.comp_map₂, R.repPseudofunctor_map₂_hom,
      BicategoryInductionData.inclusion_map₂]
    have hf : R.repIso (R.singletonPseudofunctor.map f).edge = Iso.refl _ :=
      R.repIso_cons_nil f
    have hg : R.repIso (R.singletonPseudofunctor.map g).edge = Iso.refl _ :=
      R.repIso_cons_nil g
    rw [hf, hg, Iso.refl_inv, Iso.refl_hom]
    exact (Category.id_comp _).trans (Category.comp_id α.hom)
  · rintro ⟨a⟩
    apply heq_of_eq
    apply Iso.ext
    apply InducedCategory.hom_ext
    rw [Pseudofunctor.comp_mapId_hom, Pseudofunctor.id_mapId, Iso.refl_hom,
      InducedCategory.comp_hom, R.repPseudofunctor_map₂_hom, R.repPseudofunctor_mapId,
      Iso.refl_hom, InducedCategory.id_hom, BicategoryInductionData.inclusion_mapId,
      inductionData_mapUnit]
    have hnil : R.repIso (HorizontalGlobular.edge (𝟙 (R.singletonPseudofunctor.obj ⟨a⟩))) =
        R.unitIso a :=
      R.repIso_nil a
    have hunit : R.repIso (R.singletonPseudofunctor.map (𝟙 ⟨a⟩)).edge = Iso.refl _ :=
      R.repIso_cons_nil (R.unit a)
    rw [hnil, hunit, Iso.refl_inv, Iso.symm_hom]
    exact (Category.comp_id _).trans ((Category.id_comp _).trans (R.unitIso a).inv_hom_id)
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ f g
    apply heq_of_eq
    apply Iso.ext
    apply InducedCategory.hom_ext
    rw [Pseudofunctor.comp_mapComp_hom, Pseudofunctor.id_mapComp, Iso.refl_hom,
      InducedCategory.comp_hom, R.repPseudofunctor_map₂_hom, R.repPseudofunctor_mapComp,
      BicategoryInductionData.inclusion_mapComp, inductionData_mapMul]
    have hmul : R.repIso (R.singletonPseudofunctor.map (f ≫ g)).edge = Iso.refl _ :=
      R.repIso_cons_nil (R.mul f g)
    have hpair : R.repIso (R.singletonPseudofunctor.map f ≫ R.singletonPseudofunctor.map g).edge =
        R.mulIso f g :=
      R.repIso_cons_cons_nil f g
    have hcomp : R.repCompIso (R.singletonPseudofunctor.map f) (R.singletonPseudofunctor.map g) =
        Iso.refl _ :=
      R.repCompIso_singleton f g
    rw [hmul, hpair, hcomp, Iso.refl_inv, Iso.refl_hom, Iso.symm_hom, InducedCategory.id_hom]
    exact (Category.comp_id _).trans ((Category.id_comp _).trans (R.mulIso f g).inv_hom_id)

private theorem rep_singleton_mapId_hom (a : D.HorizontalBicategory) :
    ((R.repPseudofunctor.comp R.singletonPseudofunctor).mapId a).hom =
      (R.unitIso a.obj).inv := by
  rcases a with ⟨a⟩
  rw [Pseudofunctor.comp_mapId_hom, R.repPseudofunctor_mapId, Iso.refl_hom,
    BicategoryInductionData.inclusion_mapId, inductionData_mapUnit, Iso.symm_hom]
  exact (congrArg (· ≫ (R.unitIso a).inv) (R.singletonPseudofunctor.map₂_id _)).trans
    (Category.id_comp _)

private theorem rep_singleton_mapComp_hom {a b c : D.HorizontalBicategory}
    (p : a ⟶ b) (q : b ⟶ c) :
    ((R.repPseudofunctor.comp R.singletonPseudofunctor).mapComp p q).hom =
      (R.repIso (p ≫ q).edge).inv ≫
        (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  rcases c with ⟨c⟩
  rw [Pseudofunctor.comp_mapComp_hom, R.repPseudofunctor_mapComp,
    BicategoryInductionData.inclusion_map₂, R.repCompIso_hom_hom,
    BicategoryInductionData.inclusion_mapComp, inductionData_mapMul, Iso.symm_hom]
  exact (Category.assoc _ _ _).trans <| congrArg ((R.repIso (p ≫ q).edge).inv ≫ ·) <|
    (Category.assoc _ _ _).trans <|
      (congrArg ((D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom ≫ ·)
        (R.mulIso (R.rep p.edge) (R.rep q.edge)).hom_inv_id).trans (Category.comp_id _)

/-- The recursive path comparison with the unitors required for identity object components.
Its explicit path endpoints let it be used independently of the strong transformation. -/
def repComparisonNaturality {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    p ≫ 𝟙 b ≅ 𝟙 a ≫ (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj) :=
  (ρ_ p) ≪≫ R.repIso p.edge ≪≫
    (@leftUnitor D.HorizontalBicategory _ a b
      (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj)).symm

/-- The recursive comparison is the path isomorphism flanked by unitors. -/
theorem repComparisonNaturality_def {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    R.repComparisonNaturality p = (ρ_ p) ≪≫ R.repIso p.edge ≪≫
      (@leftUnitor D.HorizontalBicategory _ a b
        (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj)).symm := (rfl)

/-- The underlying cell of the unitor-flanked recursive comparison. -/
@[simp]
theorem repComparisonNaturality_hom {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    (R.repComparisonNaturality p).hom =
      (ρ_ p).hom ≫ (R.repIso p.edge).hom ≫
        (@leftUnitor D.HorizontalBicategory _ a b
          (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj)).inv := (rfl)

private theorem repComparisonStrongTrans_naturality_naturality
    {a b : D.HorizontalBicategory} {p q : a ⟶ b}
    (α : p ⟶ q) :
    α ▷ 𝟙 b ≫ (R.repComparisonNaturality q).hom =
      (R.repComparisonNaturality p).hom ≫
        𝟙 a ◁ (R.repPseudofunctor.comp R.singletonPseudofunctor).map₂ α := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  rw [Pseudofunctor.comp_map₂, BicategoryInductionData.inclusion_map₂,
    R.repPseudofunctor_map₂_hom]
  simp only [repComparisonNaturality_hom, Category.assoc, rightUnitor_naturality_assoc]
  refine congrArg ((ρ_ p).hom ≫ ·) ?_
  let p' : (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨b⟩ := ⟨(R.rep p.edge).toPath⟩
  let q' : (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨b⟩ := ⟨(R.rep q.edge).toPath⟩
  calc α ≫ (R.repIso q.edge).hom ≫ (λ_ q').inv
      = (R.repIso p.edge).hom ≫ ((R.repIso p.edge).inv ≫ α ≫ (R.repIso q.edge).hom) ≫
          (λ_ q').inv := by simp only [Iso.hom_inv_id_assoc, Category.assoc]
    _ = (R.repIso p.edge).hom ≫ (λ_ p').inv ≫
          𝟙 (⟨a⟩ : D.HorizontalBicategory) ◁
            ((R.repIso p.edge).inv ≫ α ≫ (R.repIso q.edge).hom) := by
        exact congrArg ((R.repIso p.edge).hom ≫ ·)
          (leftUnitor_inv_naturality (B := D.HorizontalBicategory)
            (f := p') (g := q') ((R.repIso p.edge).inv ≫ α ≫ (R.repIso q.edge).hom))

private theorem repComparisonStrongTrans_naturality_id (a : D.HorizontalBicategory) :
    (R.repComparisonNaturality (𝟙 a)).hom ≫
        𝟙 a ◁ ((R.repPseudofunctor.comp R.singletonPseudofunctor).mapId a).hom =
      𝟙 (𝟙 a) ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv := by
  rcases a with ⟨a⟩
  rw [R.rep_singleton_mapId_hom]
  simp only [repComparisonNaturality_hom, HorizontalBicategory.id_edge,
    Quiver.pathCategory_id, R.repIso_nil, Category.assoc]
  let u : (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨a⟩ := ⟨(R.unit a).toPath⟩
  have hnat : (λ_ u).inv ≫ 𝟙 (⟨a⟩ : D.HorizontalBicategory) ◁ (R.unitIso a).inv =
      (R.unitIso a).inv ≫ (λ_ (𝟙 (⟨a⟩ : D.HorizontalBicategory))).inv :=
    (leftUnitor_inv_naturality (B := D.HorizontalBicategory) (f := u)
      (g := 𝟙 (⟨a⟩ : D.HorizontalBicategory)) (R.unitIso a).inv).symm
  have hc : (R.unitIso a).hom ≫ (λ_ u).inv ≫
      𝟙 (⟨a⟩ : D.HorizontalBicategory) ◁ (R.unitIso a).inv =
      (λ_ (𝟙 (⟨a⟩ : D.HorizontalBicategory))).inv := by
    rw [hnat, Iso.hom_inv_id_assoc]
  have hid := rightUnitor_trans_leftUnitor_symm_naturality_id (B := D.HorizontalBicategory)
    (a := (⟨a⟩ : D.HorizontalBicategory))
    (𝟙 (𝟙 (⟨a⟩ : D.HorizontalBicategory))) (𝟙 (𝟙 (⟨a⟩ : D.HorizontalBicategory))) rfl rfl
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeft_id, Category.comp_id] at hid
  exact (congrArg ((ρ_ (𝟙 (⟨a⟩ : D.HorizontalBicategory))).hom ≫ ·) hc).trans hid

private theorem repComparisonStrongTrans_naturality_comp
    {a b c : D.HorizontalBicategory} (p : a ⟶ b) (q : b ⟶ c) :
    (R.repComparisonNaturality (p ≫ q)).hom ≫
        𝟙 a ◁ ((R.repPseudofunctor.comp R.singletonPseudofunctor).mapComp p q).hom =
      𝟙 (p ≫ q) ▷ 𝟙 c ≫ (α_ p q (𝟙 c)).hom ≫
        p ◁ (R.repComparisonNaturality q).hom ≫
          (α_ p (𝟙 b) (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular b.obj c.obj)).inv ≫
            (R.repComparisonNaturality p).hom ▷
              (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular b.obj c.obj) ≫
                (α_ (𝟙 a) (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj)
                  (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular b.obj c.obj)).hom := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  rcases c with ⟨c⟩
  rw [R.rep_singleton_mapComp_hom]
  let p' : (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨b⟩ := ⟨(R.rep p.edge).toPath⟩
  let q' : (⟨b⟩ : D.HorizontalBicategory) ⟶ ⟨c⟩ := ⟨(R.rep q.edge).toPath⟩
  let pq' : (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨c⟩ := ⟨(R.rep (p ≫ q).edge).toPath⟩
  have hnat : (λ_ pq').inv ≫ 𝟙 (⟨a⟩ : D.HorizontalBicategory) ◁
      ((R.repIso (p ≫ q).edge).inv ≫ (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom) =
      ((R.repIso (p ≫ q).edge).inv ≫ (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom) ≫
        (λ_ (p' ≫ q')).inv :=
    (leftUnitor_inv_naturality (B := D.HorizontalBicategory) (f := pq') (g := p' ≫ q')
      ((R.repIso (p ≫ q).edge).inv ≫ (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom)).symm
  have hlhs : (R.repIso (p ≫ q).edge).hom ≫ (λ_ pq').inv ≫
      𝟙 (⟨a⟩ : D.HorizontalBicategory) ◁
        ((R.repIso (p ≫ q).edge).inv ≫ (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom) =
      p ◁ (R.repIso q.edge).hom ≫ (R.repIso p.edge).hom ▷ q' ≫ (λ_ (p' ≫ q')).inv := by
    rw [hnat, ← Category.assoc, Iso.hom_inv_id_assoc, D.hCompIso_hom_eq_whisker,
      ← whisker_exchange, Category.assoc]
    rfl
  simp only [repComparisonNaturality_hom, whiskerRight_id, Category.id_comp,
    whiskerLeft_rightUnitor, whiskerLeft_comp, Iso.inv_hom_id_assoc,
    comp_whiskerRight, leftUnitor_inv_whiskerRight, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, triangle_assoc_comp_right_assoc, whiskerLeft_inv_hom_assoc,
    Iso.hom_inv_id_assoc]
  exact congrArg ((ρ_ (p ≫ q)).hom ≫ ·) hlhs

/-- Recursive path comparisons form a strong transformation from the identity
to reduction followed by singleton inclusion, with identity object components.
The body is exposed so its components compute in the dependent naturality-isomorphism type. -/
@[expose]
def repComparisonStrongTrans : Pseudofunctor.StrongTrans (Pseudofunctor.id D.HorizontalBicategory)
    (R.repPseudofunctor.comp R.singletonPseudofunctor) where
  app a := 𝟙 a
  naturality p := R.repComparisonNaturality p
  naturality_naturality α := by exact R.repComparisonStrongTrans_naturality_naturality α
  naturality_id a := by exact R.repComparisonStrongTrans_naturality_id a
  naturality_comp p q := by exact R.repComparisonStrongTrans_naturality_comp p q

/-- The comparison is the identity on every object of the path bicategory. -/
@[simp]
theorem repComparisonStrongTrans_app (a : D.HorizontalBicategory) :
    (R.repComparisonStrongTrans).app a = 𝟙 a := (rfl)

/-- The naturality isomorphism is the recursive path comparison, flanked by unitors. -/
@[simp]
theorem repComparisonStrongTrans_naturality {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    (R.repComparisonStrongTrans).naturality p = R.repComparisonNaturality p := (rfl)

/-- Singleton inclusion followed by reduction fixes every generator 2-cell. -/
@[simp]
theorem singletonPseudofunctor_comp_repPseudofunctor_map₂
    {a b : R.GeneratorBicategory} {f g : a ⟶ b} (η : f ⟶ g) :
    (R.singletonPseudofunctor.comp R.repPseudofunctor).map₂ η = η :=
  eq_of_heq (congr_arg_heq (fun F : R.GeneratorBicategory ⥤ᵖ R.GeneratorBicategory ↦ F.map₂ η)
    R.singletonPseudofunctor_comp_repPseudofunctor)

/-- The identity comparison of singleton inclusion followed by reduction is reflexive. -/
theorem singletonPseudofunctor_comp_repPseudofunctor_mapId (a : R.GeneratorBicategory) :
    (R.singletonPseudofunctor.comp R.repPseudofunctor).mapId a = Iso.refl (𝟙 a) :=
  eq_of_heq (congr_arg_heq (fun F : R.GeneratorBicategory ⥤ᵖ R.GeneratorBicategory ↦ F.mapId a)
    R.singletonPseudofunctor_comp_repPseudofunctor)

/-- The composition comparison of singleton inclusion followed by reduction is reflexive. -/
theorem singletonPseudofunctor_comp_repPseudofunctor_mapComp
    {a b c : R.GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    (R.singletonPseudofunctor.comp R.repPseudofunctor).mapComp f g = Iso.refl (f ≫ g) :=
  eq_of_heq (congr_arg_heq
    (fun F : R.GeneratorBicategory ⥤ᵖ R.GeneratorBicategory ↦ F.mapComp f g)
    R.singletonPseudofunctor_comp_repPseudofunctor)

/-- The represented generator bicategory and its strict path bicategory are biequivalent.
The forward map includes singleton paths, and the inverse recursively reduces paths.
The body is exposed so these maps compute in the types of the unit and counit. -/
@[expose, simps functor inverse]
def pathBiequivalence : Biequivalence R.GeneratorBicategory D.HorizontalBicategory where
  functor := R.singletonPseudofunctor
  inverse := R.repPseudofunctor
  -- Give the record its pseudofunctors before elaborating the dependent naturality fields.
  unitEquiv :=
    (show Pseudofunctor.StrongTrans (Pseudofunctor.id R.GeneratorBicategory)
        (R.singletonPseudofunctor.comp R.repPseudofunctor) from
      { app a := 𝟙 a
        naturality f := (ρ_ f) ≪≫ (λ_ f).symm
        naturality_naturality η := by
          rw [R.singletonPseudofunctor_comp_repPseudofunctor_map₂]
          exact (Pseudofunctor.StrongTrans.id
            (Pseudofunctor.id R.GeneratorBicategory)).naturality_naturality η
        naturality_id a := by
          rw [R.singletonPseudofunctor_comp_repPseudofunctor_mapId]
          exact (Pseudofunctor.StrongTrans.id
            (Pseudofunctor.id R.GeneratorBicategory)).naturality_id a
        naturality_comp f g := by
          rw [R.singletonPseudofunctor_comp_repPseudofunctor_mapComp]
          exact (Pseudofunctor.StrongTrans.id
            (Pseudofunctor.id R.GeneratorBicategory)).naturality_comp f g }).equivalenceMk
      (fun a ↦ 𝟙 a) (fun a ↦ (ρ_ (𝟙 a)).symm) (fun a ↦ ρ_ (𝟙 a))
      (fun a ↦ (Bicategory.Equivalence.id a).left_triangle)
  counitEquiv := (R.repComparisonStrongTrans.equivalenceMk (fun a ↦ 𝟙 a)
    (fun a ↦ (ρ_ (𝟙 a)).symm) (fun a ↦ ρ_ (𝟙 a))
    (fun a ↦ (Bicategory.Equivalence.id a).left_triangle)).symm

/-- The unit transformation has identity object components. -/
@[simp]
theorem pathBiequivalence_unitEquiv_hom_app (a : R.GeneratorBicategory) :
    R.pathBiequivalence.unitEquiv.hom.app a = 𝟙 a := (rfl)

/-- The inverse unit transformation has identity object components. -/
@[simp]
theorem pathBiequivalence_unitEquiv_inv_app (a : R.GeneratorBicategory) :
    R.pathBiequivalence.unitEquiv.inv.app a = 𝟙 a := (rfl)

/-- The unit naturality is the canonical comparison between right and left units. -/
@[simp]
theorem pathBiequivalence_unitEquiv_hom_naturality {a b : R.GeneratorBicategory}
    (f : a ⟶ b) :
    R.pathBiequivalence.unitEquiv.hom.naturality f = (ρ_ f) ≪≫ (λ_ f).symm := (rfl)

/-- The inverse unit naturality is the inverse mate of the unit naturality. -/
theorem pathBiequivalence_unitEquiv_inv_naturality {a b : R.GeneratorBicategory}
    (f : a ⟶ b) :
    R.pathBiequivalence.unitEquiv.inv.naturality f =
      ((Bicategory.Equivalence.id a).mateIsoEquiv (Bicategory.Equivalence.id b)
        ((ρ_ f) ≪≫ (λ_ f).symm)).symm := (rfl)

/-- The inverse unit naturality reduces to `(ρ_ f) ≪≫ (λ_ f).symm`. -/
@[simp]
theorem pathBiequivalence_unitEquiv_inv_naturality_eq {a b : R.GeneratorBicategory}
    (f : a ⟶ b) :
    R.pathBiequivalence.unitEquiv.inv.naturality f = (ρ_ f) ≪≫ (λ_ f).symm := by
  have h1 : (ρ_ f) ≪≫ (λ_ f).symm = ρ_ f ≪≫ Iso.refl f ≪≫ (λ_ f).symm := by
    apply Iso.ext
    simp
  have h2 := congrArg Iso.symm
    (Bicategory.Equivalence.mateIsoEquiv_id_rightUnitor_trans_iso_trans_leftUnitor_symm
      (Iso.refl f))
  have h3 : (λ_ f ≪≫ Iso.refl f ≪≫ (ρ_ f).symm).symm = ρ_ f ≪≫ (λ_ f).symm := by
    simp
  exact (R.pathBiequivalence_unitEquiv_inv_naturality f).trans <|
    (congrArg (fun e : f ≫ 𝟙 b ≅ 𝟙 a ≫ f ↦
      ((Bicategory.Equivalence.id a).mateIsoEquiv (Bicategory.Equivalence.id b) e).symm)
      h1).trans (h2.trans h3)

/-- The unit modification of `R.pathBiequivalence.unitEquiv` has inverse right-unitor components. -/
@[simp]
theorem pathBiequivalence_unitEquiv_unit_hom_as_app (a : R.GeneratorBicategory) :
    R.pathBiequivalence.unitEquiv.unit.hom.as.app a = (ρ_ (𝟙 a)).inv := (rfl)

/-- The inverse modification component is the opposite right-unitor map. -/
@[simp]
theorem pathBiequivalence_unitEquiv_unit_inv_as_app (a : R.GeneratorBicategory) :
    R.pathBiequivalence.unitEquiv.unit.inv.as.app a = (ρ_ (𝟙 a)).hom := (rfl)

/-- The counit modification of `R.pathBiequivalence.unitEquiv` has right-unitor components. -/
@[simp]
theorem pathBiequivalence_unitEquiv_counit_hom_as_app (a : R.GeneratorBicategory) :
    R.pathBiequivalence.unitEquiv.counit.hom.as.app a = (ρ_ (𝟙 a)).hom := (rfl)

/-- The inverse modification component is the opposite right-unitor map. -/
@[simp]
theorem pathBiequivalence_unitEquiv_counit_inv_as_app (a : R.GeneratorBicategory) :
    R.pathBiequivalence.unitEquiv.counit.inv.as.app a = (ρ_ (𝟙 a)).inv := (rfl)

/-- The unit adjoint equivalence of `R.pathBiequivalence` agrees heterogeneously with the
identity equivalence on `Pseudofunctor.id R.GeneratorBicategory`. -/
theorem pathBiequivalence_unitEquiv_heq_id :
    HEq R.pathBiequivalence.unitEquiv
      (Bicategory.Equivalence.id (Pseudofunctor.id R.GeneratorBicategory)) := by
  have heq : R.singletonPseudofunctor.comp R.repPseudofunctor =
      Pseudofunctor.id R.GeneratorBicategory :=
    R.singletonPseudofunctor_comp_repPseudofunctor
  have hhom : HEq R.pathBiequivalence.unitEquiv.hom
      (Bicategory.Equivalence.id (Pseudofunctor.id R.GeneratorBicategory)).hom := by
    refine Pseudofunctor.StrongTrans.hext rfl heq (fun _ ↦ ?_) fun {a b} f ↦ ?_
    · exact HEq.rfl
    · refine Iso.hext _ _ rfl rfl ?_
      rw [R.pathBiequivalence_unitEquiv_hom_naturality]
      exact HEq.rfl
  have hinv : HEq R.pathBiequivalence.unitEquiv.inv
      (Bicategory.Equivalence.id (Pseudofunctor.id R.GeneratorBicategory)).inv := by
    refine Pseudofunctor.StrongTrans.hext heq rfl (fun _ ↦ ?_) fun {a b} f ↦ ?_
    · exact HEq.rfl
    · refine Iso.hext _ _ rfl rfl ?_
      rw [R.pathBiequivalence_unitEquiv_inv_naturality_eq]
      exact HEq.rfl
  refine Bicategory.Equivalence.hext rfl heq hhom hinv ?_ ?_
  · refine Pseudofunctor.StrongTrans.iso_hext rfl rfl HEq.rfl
      (Bicategory.comp_heq rfl heq rfl hhom hinv)
      fun a ↦ heq_of_eq (R.pathBiequivalence_unitEquiv_unit_hom_as_app a)
  · refine Pseudofunctor.StrongTrans.iso_hext heq heq (Bicategory.comp_heq heq rfl heq hinv hhom)
      (congr_arg_heq (fun K : R.GeneratorBicategory ⥤ᵖ R.GeneratorBicategory ↦ 𝟙 K) heq)
      fun a ↦ heq_of_eq (R.pathBiequivalence_unitEquiv_counit_hom_as_app a)

/-- The counit transformation has identity object components. -/
@[simp]
theorem pathBiequivalence_counitEquiv_hom_app (a : D.HorizontalBicategory) :
    R.pathBiequivalence.counitEquiv.hom.app a = 𝟙 a := (rfl)

/-- The counit naturality is the inverse mate of the recursive comparison. -/
theorem pathBiequivalence_counitEquiv_hom_naturality {a b : D.HorizontalBicategory}
    (p : a ⟶ b) :
    R.pathBiequivalence.counitEquiv.hom.naturality p =
      ((Bicategory.Equivalence.id a).mateIsoEquiv (Bicategory.Equivalence.id b)
        (R.repComparisonStrongTrans.naturality p)).symm := (rfl)

/-- The counit naturality reduces to `(ρ_ _) ≪≫ (R.repIso p.edge).symm ≪≫ (λ_ p).symm`. -/
@[simp]
theorem pathBiequivalence_counitEquiv_hom_naturality_eq {a b : D.HorizontalBicategory}
    (p : a ⟶ b) :
    R.pathBiequivalence.counitEquiv.hom.naturality p =
      ρ_ (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj) ≪≫
        (R.repIso p.edge).symm ≪≫ (λ_ p).symm := by
  rw [R.pathBiequivalence_counitEquiv_hom_naturality,
    R.repComparisonStrongTrans_naturality, R.repComparisonNaturality_def]
  let p' : a ⟶ b := ⟨(R.rep p.edge).toPath⟩
  let e : p ≅ p' := R.repIso p.edge
  have h1 := congrArg Iso.symm
    (Bicategory.Equivalence.mateIsoEquiv_id_rightUnitor_trans_iso_trans_leftUnitor_symm e)
  have h2 : (λ_ p ≪≫ e ≪≫ (ρ_ p').symm).symm = ρ_ p' ≪≫ e.symm ≪≫ (λ_ p).symm := by
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  exact h1.trans h2

/-- The unit modification of `R.pathBiequivalence.counitEquiv` has inverse right-unitor
components. -/
@[simp]
theorem pathBiequivalence_counitEquiv_unit_hom_as_app (a : D.HorizontalBicategory) :
    R.pathBiequivalence.counitEquiv.unit.hom.as.app a = (ρ_ (𝟙 a)).inv := (rfl)

/-- The inverse modification component is the opposite right-unitor map. -/
@[simp]
theorem pathBiequivalence_counitEquiv_unit_inv_as_app (a : D.HorizontalBicategory) :
    R.pathBiequivalence.counitEquiv.unit.inv.as.app a = (ρ_ (𝟙 a)).hom := (rfl)

/-- The counit modification of `R.pathBiequivalence.counitEquiv` has right-unitor components. -/
@[simp]
theorem pathBiequivalence_counitEquiv_counit_hom_as_app (a : D.HorizontalBicategory) :
    R.pathBiequivalence.counitEquiv.counit.hom.as.app a = (ρ_ (𝟙 a)).hom := (rfl)

/-- The inverse modification component is the opposite right-unitor map. -/
@[simp]
theorem pathBiequivalence_counitEquiv_counit_inv_as_app (a : D.HorizontalBicategory) :
    R.pathBiequivalence.counitEquiv.counit.inv.as.app a = (ρ_ (𝟙 a)).inv := (rfl)

/-- The inverse of the counit is the strong transformation of recursive path comparisons. -/
@[simp]
theorem pathBiequivalence_counitEquiv_inv :
    (R.pathBiequivalence).counitEquiv.inv = R.repComparisonStrongTrans := (rfl)

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
