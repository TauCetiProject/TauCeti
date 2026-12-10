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
  · refine PrelaxFunctor.hext (fun a ↦ rfl) (fun f ↦ HEq.rfl) ?_
    intro a b f g α
    apply heq_of_eq
    apply InducedCategory.hom_ext
    -- Compute the composite prelax map and the singleton inclusion's object wrappers.
    change ((R.repFunctor a.obj b.obj).map α.hom).hom = α.hom
    erw [R.repFunctor_map_hom]
    simp only [inductionData, Quiver.Hom.toPath, R.repIso_cons_nil, Iso.refl_hom,
      Iso.refl_inv]
    exact (Category.id_comp _).trans (Category.comp_id α.hom)
  · intro a
    apply heq_of_eq
    rw [Pseudofunctor.comp_mapId]
    apply Iso.ext
    apply InducedCategory.hom_ext
    -- Inclusion has the inverse nullary comparison; reduction conjugates it by repIso.
    change ((R.repIso (R.unit a.obj).toPath).inv ≫ (R.unitIso a.obj).inv ≫
      (R.repIso Quiver.Path.nil).hom) ≫ 𝟙 _ = 𝟙 _
    simp only [Quiver.Hom.toPath, R.repIso_cons_nil, R.repIso_nil,
      Iso.refl_inv, Category.comp_id]
    exact (Category.id_comp _).trans (R.unitIso a.obj).inv_hom_id
  · intro a b c f g
    apply heq_of_eq
    rw [Pseudofunctor.comp_mapComp]
    apply Iso.ext
    apply InducedCategory.hom_ext
    -- Inclusion uses the inverse binary comparison, and reduction on two singletons
    -- already chooses their binary composite, so its composition comparison is reflexive.
    let fp := @Quiver.Hom.toPath O H a.obj b.obj f
    let gp := @Quiver.Hom.toPath O H b.obj c.obj g
    change ((R.repIso (@Quiver.Hom.toPath O H a.obj c.obj (R.mul f g))).inv ≫
      (R.mulIso f g).inv ≫ (R.repIso (fp.comp gp)).hom) ≫
        (R.repCompIso (⟨fp⟩ : D.HorizontalGlobular a.obj b.obj)
          (⟨gp⟩ : D.HorizontalGlobular b.obj c.obj)).hom.hom =
            𝟙 (⟨@Quiver.Hom.toPath O H a.obj c.obj (R.mul f g)⟩ : D.HorizontalGlobular a.obj c.obj)
    rw [R.repCompIso_singleton]
    dsimp only [fp, gp, Quiver.Hom.toPath, InducedCategory.id_hom]
    erw [R.repIso_cons_nil, R.repIso_cons_cons_nil]
    simp only [Iso.refl_inv]
    -- The induced identity cell is the globular identity after removing the wrapper.
    change (𝟙 _ ≫ (R.mulIso f g).inv ≫ (R.mulIso f g).hom) ≫ 𝟙 _ = 𝟙 _
    exact (Category.comp_id _).trans
      ((Category.id_comp _).trans (R.mulIso f g).inv_hom_id)

private theorem rep_singleton_mapComp_hom {a b c : D.HorizontalBicategory}
    (p : a ⟶ b) (q : b ⟶ c) :
    ((R.repPseudofunctor.comp R.singletonPseudofunctor).mapComp p q).hom =
      (R.repIso (p ≫ q).edge).inv ≫
        (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom := by
  rw [Pseudofunctor.comp_mapComp, R.repPseudofunctor_mapComp]
  -- Singleton inclusion forgets the induced hom wrapper and uses the inverse binary comparison.
  change (R.repCompIso p q).hom.hom ≫ (R.mulIso (R.rep p.edge) (R.rep q.edge)).inv = _
  rw [R.repCompIso_hom_hom]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

private def repUnitNaturality {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    p ≫ 𝟙 b ≅ 𝟙 a ≫ (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj) :=
  (ρ_ p) ≪≫ R.repIso p.edge ≪≫
    (@leftUnitor D.HorizontalBicategory _ a b
      (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj)).symm

private theorem repUnit_naturality {a b : D.HorizontalBicategory} {p q : a ⟶ b}
    (α : p ⟶ q) :
    α ▷ 𝟙 b ≫ (R.repUnitNaturality q).hom =
      (R.repUnitNaturality p).hom ≫
        𝟙 a ◁ (R.repPseudofunctor.comp R.singletonPseudofunctor).map₂ α := by
  -- Compute the action of the composite on 2-cells, with its unchanged object map.
  change α ▷ 𝟙 b ≫ ((ρ_ q) ≪≫ R.repIso q.edge ≪≫
      (@leftUnitor D.HorizontalBicategory _ a b
        (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj)).symm).hom =
    ((ρ_ p) ≪≫ R.repIso p.edge ≪≫
      (@leftUnitor D.HorizontalBicategory _ a b
        (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj)).symm).hom ≫
      𝟙 a ◁ ((R.repIso p.edge).inv ≫ α ≫ (R.repIso q.edge).hom)
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  simp only [rightUnitor_naturality_assoc, leftUnitor_inv_naturality]
  simp

private theorem repUnit_id (a : D.HorizontalBicategory) :
    (R.repUnitNaturality (𝟙 a)).hom ≫
        𝟙 a ◁ ((R.repPseudofunctor.comp R.singletonPseudofunctor).mapId a).hom =
      𝟙 (𝟙 a) ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv := by
  have hid : ((R.repPseudofunctor.comp R.singletonPseudofunctor).mapId a).hom =
      (R.unitIso a.obj).inv := by
    rw [Pseudofunctor.comp_mapId, R.repPseudofunctor_mapId]
    -- The induced identity forgets to the identity globular cell.
    change 𝟙 _ ≫ (R.unitIso a.obj).inv = (R.unitIso a.obj).inv
    exact Category.id_comp _
  rw [hid]
  dsimp only [repUnitNaturality]
  -- At the empty path, the recursive comparison is exactly the nullary comparison.
  erw [R.repIso_nil]
  change ((ρ_ (𝟙 a)) ≪≫ R.unitIso a.obj ≪≫
      (@leftUnitor D.HorizontalBicategory _ a a
        (⟨(R.unit a.obj).toPath⟩ : D.HorizontalGlobular a.obj a.obj)).symm).hom ≫
        𝟙 a ◁ (R.unitIso a.obj).inv =
    𝟙 (𝟙 a) ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, leftUnitor_inv_naturality]
  erw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeft_id, Category.assoc] using
    (rightUnitor_trans_leftUnitor_symm_naturality_id (B := D.HorizontalBicategory)
      (𝟙 (𝟙 a)) (𝟙 (𝟙 a)) rfl rfl)

private theorem repUnit_comp {a b c : D.HorizontalBicategory} (p : a ⟶ b) (q : b ⟶ c) :
    (R.repUnitNaturality (p ≫ q)).hom ≫
        𝟙 a ◁ ((R.repPseudofunctor.comp R.singletonPseudofunctor).mapComp p q).hom =
      𝟙 (p ≫ q) ▷ 𝟙 c ≫ (α_ p q (𝟙 c)).hom ≫
        p ◁ (R.repUnitNaturality q).hom ≫
          (α_ p (𝟙 b) (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular b.obj c.obj)).inv ≫
            (R.repUnitNaturality p).hom ▷
              (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular b.obj c.obj) ≫
                (α_ (𝟙 a) (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj)
                  (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular b.obj c.obj)).hom := by
  rw [R.rep_singleton_mapComp_hom]
  -- The naturality constraints have identity object components and compare p with [rep p].
  change ((ρ_ (p ≫ q)) ≪≫ R.repIso (p ≫ q).edge ≪≫
      (@leftUnitor D.HorizontalBicategory _ a c
        (⟨(R.rep (p ≫ q).edge).toPath⟩ : D.HorizontalGlobular a.obj c.obj)).symm).hom ≫
        𝟙 a ◁ ((R.repIso (p ≫ q).edge).inv ≫
          (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom) =
    𝟙 (p ≫ q) ▷ 𝟙 c ≫ (α_ p q (𝟙 c)).hom ≫
      p ◁ ((ρ_ q).hom ≫ (R.repIso q.edge).hom ≫
        (@leftUnitor D.HorizontalBicategory _ b c
          (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular b.obj c.obj)).inv) ≫
      (α_ p (𝟙 b) (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular b.obj c.obj)).inv ≫
      ((ρ_ p).hom ≫ (R.repIso p.edge).hom ≫
        (@leftUnitor D.HorizontalBicategory _ a b
          (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj)).inv) ▷
            (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular b.obj c.obj) ≫
      (α_ (𝟙 a) (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj)
        (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular b.obj c.obj)).hom
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    leftUnitor_inv_naturality]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
  have hpaste : (D.hCompIso (R.repIso p.edge) (R.repIso q.edge)).hom =
      (R.repIso p.edge).hom ▷ q ≫
        (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj) ◁
          (R.repIso q.edge).hom := by
    apply HorizontalGlobular.hom_ext
    erw [hCompIso_hom, hCompHom_cell, HorizontalBicategory.hComp_cell]
  rw [hpaste]
  simp only [Quiver.pathCategory_comp, Quiver.Path.comp_toPath_eq_cons,
    HorizontalBicategory.comp_edge, whiskerRight_id, Category.id_comp, Iso.hom_inv_id,
    whiskerLeft_rightUnitor, id_whiskerLeft, whiskerLeft_comp, Iso.inv_hom_id_assoc,
    comp_whiskerRight, leftUnitor_inv_whiskerRight, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, triangle_assoc_comp_right_assoc, whiskerLeft_inv_hom_assoc,
    Iso.hom_inv_id_assoc]
  erw [← leftUnitor_inv_naturality]
  have h := congrArg (fun η ↦ η ≫
    (@leftUnitor D.HorizontalBicategory _ a c
      ((⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj) ≫
        (⟨(R.rep q.edge).toPath⟩ : D.HorizontalGlobular b.obj c.obj))).inv)
    (whisker_exchange (B := D.HorizontalBicategory)
      (R.repIso p.edge).hom (R.repIso q.edge).hom).symm
  exact congrArg ((ρ_ (p ≫ q)).hom ≫ ·) (h.trans (Category.assoc _ _ _))

/-- Recursive path comparisons form a strong transformation from the identity
to reduction followed by singleton inclusion, with identity object components.
The body is exposed so its components compute in the dependent naturality-isomorphism type. -/
@[expose]
def repUnit : Pseudofunctor.StrongTrans (Pseudofunctor.id D.HorizontalBicategory)
    (R.repPseudofunctor.comp R.singletonPseudofunctor) where
  app a := 𝟙 a
  naturality {a b} p := by
    -- Compute the unchanged object map before identifying the singleton boundary.
    change (p ≫ 𝟙 b) ≅ (𝟙 a ≫
      (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj))
    exact (ρ_ p) ≪≫ R.repIso p.edge ≪≫
      (@leftUnitor D.HorizontalBicategory _ a b
        (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj)).symm
  naturality_naturality α := by exact R.repUnit_naturality α
  naturality_id a := by exact R.repUnit_id a
  naturality_comp p q := by exact R.repUnit_comp p q

/-- The comparison is the identity on every object of the path bicategory. -/
@[simp]
theorem repUnit_app (a : D.HorizontalBicategory) : (R.repUnit).app a = 𝟙 a := (rfl)

/-- The naturality isomorphism is the recursive path comparison, flanked by unitors. -/
@[simp]
theorem repUnit_naturality_iso {a b : D.HorizontalBicategory} (p : a ⟶ b) :
    (R.repUnit).naturality p = (ρ_ p) ≪≫ R.repIso p.edge ≪≫
      (@leftUnitor D.HorizontalBicategory _ a b
        (⟨(R.rep p.edge).toPath⟩ : D.HorizontalGlobular a.obj b.obj)).symm := (rfl)

/-- The represented generator bicategory and its strict path bicategory are biequivalent.
The forward map includes singleton paths, and the inverse recursively reduces paths.
The body is exposed so these maps compute in the types of the unit and counit. -/
@[expose, simps functor inverse]
def pathBiequivalence : Biequivalence R.GeneratorBicategory D.HorizontalBicategory where
  functor := R.singletonPseudofunctor
  inverse := R.repPseudofunctor
  unitEquiv := by
    rw [R.singletonPseudofunctor_comp_repPseudofunctor]
    exact Bicategory.Equivalence.id _
  counitEquiv := (R.repUnit.equivalenceMk (fun a ↦ 𝟙 a)
    (fun a ↦ (ρ_ (𝟙 a)).symm) (fun a ↦ ρ_ (𝟙 a))
    (fun a ↦ (Bicategory.Equivalence.id a).left_triangle)).symm

/-- The inverse of the counit is the strong transformation of recursive path comparisons. -/
@[simp]
theorem pathBiequivalence_counitEquiv_inv :
    (R.pathBiequivalence).counitEquiv.inv = R.repUnit := (rfl)

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
