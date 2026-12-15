/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Pasting
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Bicategory

/-!
# The vertical bicategory of adjunction squares

Vertical globular evaluation is compatible with whiskering and coherence in the
2-cell dual of the bicategory of specified adjunctions. The comparison on two
paths is the reversed inverse of the comparison of their evaluated adjunctions.
Evaluation and singleton insertion are strictly inverse strict 2-functors on
the generator bicategory, identifying it with the 2-cell dual of specified
adjunctions. Thus the reversed left component and its conjugate right component
belong to one comparison, retaining the specified units and counits.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Example 3.10.
* Mathlib's bicategory of specified adjunctions, by Joël Riou, and its strict
  pseudofunctor constructors, by Calle Sönne.
-/

public section

universe w v u

namespace TauCeti.Bicategory.leftAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B]

private theorem verticalPath_map_associator
    {a b c d : (leftAdjointDoubleCategory B).VerticalBicategory}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (verticalEvaluation B a.obj d.obj).map (α_ f g h).hom =
      (Path.evalAdjunctionComp (f ≫ g).edge h.edge).symm.op.hom ≫
        (@CategoryTheory.Bicategory.whiskerRight (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨c.obj⟩) (Co.co ⟨d.obj⟩) _ _
          (Path.evalAdjunctionComp f.edge g.edge).symm.op.hom
          (Opposite.op h.edge.evalAdjunction)) ≫
        (@CategoryTheory.Bicategory.associator (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Co.co ⟨c.obj⟩) (Co.co ⟨d.obj⟩)
          (Opposite.op f.edge.evalAdjunction) (Opposite.op g.edge.evalAdjunction)
          (Opposite.op h.edge.evalAdjunction)).hom ≫
        (@CategoryTheory.Bicategory.whiskerLeft (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Co.co ⟨d.obj⟩)
          (Opposite.op f.edge.evalAdjunction) _ _
          (Path.evalAdjunctionComp g.edge h.edge).symm.op.inv) ≫
        (Path.evalAdjunctionComp f.edge (g ≫ h).edge).symm.op.inv := by
  apply Quiver.Hom.unop_inj
  have hlhs : ((verticalEvaluation B a.obj d.obj).map (α_ f g h).hom).unop =
      eqToHom (congrArg Path.evalAdjunction
        (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ f.edge g.edge h.edge).symm) := by
    rw [CategoryTheory.Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToHom_map]
    -- `verticalEvaluation_obj` (`rfl`), `Opposite.unop_op`, and proof irrelevance align `eqToHom`.
    exact (CategoryTheory.eqToHom_unop _).trans rfl
  have hrhs :
      ((Path.evalAdjunctionComp (f ≫ g).edge h.edge).symm.op.hom ≫
        (@CategoryTheory.Bicategory.whiskerRight (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨c.obj⟩) (Co.co ⟨d.obj⟩) _ _
          (Path.evalAdjunctionComp f.edge g.edge).symm.op.hom
          (Opposite.op h.edge.evalAdjunction)) ≫
        (@CategoryTheory.Bicategory.associator (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Co.co ⟨c.obj⟩) (Co.co ⟨d.obj⟩)
          (Opposite.op f.edge.evalAdjunction) (Opposite.op g.edge.evalAdjunction)
          (Opposite.op h.edge.evalAdjunction)).hom ≫
        (@CategoryTheory.Bicategory.whiskerLeft (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Co.co ⟨d.obj⟩)
          (Opposite.op f.edge.evalAdjunction) _ _
          (Path.evalAdjunctionComp g.edge h.edge).symm.op.inv) ≫
        (Path.evalAdjunctionComp f.edge (g ≫ h).edge).symm.op.inv).unop =
      ((((Path.evalAdjunctionComp f.edge (g ≫ h).edge).hom ≫
        f.edge.evalAdjunction ◁ (Path.evalAdjunctionComp g.edge h.edge).hom) ≫
          (α_ f.edge.evalAdjunction g.edge.evalAdjunction h.edge.evalAdjunction).inv) ≫
            (Path.evalAdjunctionComp f.edge g.edge).inv ▷ h.edge.evalAdjunction) ≫
              (Path.evalAdjunctionComp (f ≫ g).edge h.edge).inv := by
    rw [Co.unop_comp₂, Co.unop_comp₂, Co.unop_comp₂, Co.unop_comp₂, Co.unop_whiskerLeft,
      Co.unop_whiskerRight, Co.unop_associator_hom]
    simp only [Iso.op_hom, Iso.op_inv, Iso.symm_hom, Iso.symm_inv, Quiver.Hom.unop_op,
      Opposite.unop_op, Category.assoc]
  have hp := Path.evalAdjunctionComp_assoc_hom f.edge g.edge h.edge
  have hq := congrArg (fun σ ↦ eqToHom (congrArg Path.evalAdjunction
    (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ f.edge g.edge h.edge).symm) ≫ σ ≫
      (α_ f.edge.evalAdjunction g.edge.evalAdjunction h.edge.evalAdjunction).inv ≫
        (Path.evalAdjunctionComp f.edge g.edge).inv ▷ h.edge.evalAdjunction ≫
          (Path.evalAdjunctionComp (f ≫ g).edge h.edge).inv) hp
  have hmid :
      eqToHom (congrArg Path.evalAdjunction
          (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ f.edge g.edge h.edge).symm) =
        ((((Path.evalAdjunctionComp f.edge (g ≫ h).edge).hom ≫
          f.edge.evalAdjunction ◁ (Path.evalAdjunctionComp g.edge h.edge).hom) ≫
            (α_ f.edge.evalAdjunction g.edge.evalAdjunction h.edge.evalAdjunction).inv) ≫
              (Path.evalAdjunctionComp f.edge g.edge).inv ▷ h.edge.evalAdjunction) ≫
                (Path.evalAdjunctionComp (f ≫ g).edge h.edge).inv := by
    simpa [Category.assoc, ← comp_whiskerRight] using hq.symm
  exact hlhs.trans (hmid.trans hrhs.symm)

private theorem verticalPath_map_leftUnitor
    {a b : (leftAdjointDoubleCategory B).VerticalBicategory} (f : a ⟶ b) :
    (verticalEvaluation B a.obj b.obj).map (λ_ f).hom =
      (Path.evalAdjunctionComp (𝟙 a : a ⟶ a).edge f.edge).symm.op.hom ≫
        (@CategoryTheory.Bicategory.whiskerRight (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) _ _
          (𝟙 (𝟙 (Co.co (⟨a.obj⟩ : Adj B)))) (Opposite.op f.edge.evalAdjunction)) ≫
        (@CategoryTheory.Bicategory.leftUnitor (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Opposite.op f.edge.evalAdjunction)).hom := by
  apply Quiver.Hom.unop_inj
  have hlhs : ((verticalEvaluation B a.obj b.obj).map (λ_ f).hom).unop =
      eqToHom (congrArg Path.evalAdjunction
        (@Path.nil_comp B (adjunctionQuiver B) _ _ f.edge).symm) := by
    rw [CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToHom_map]
    -- `verticalEvaluation_obj` (`rfl`), `Opposite.unop_op`, and proof irrelevance align `eqToHom`.
    exact (CategoryTheory.eqToHom_unop _).trans rfl
  have hrhs :
      ((Path.evalAdjunctionComp (𝟙 a : a ⟶ a).edge f.edge).symm.op.hom ≫
        (@CategoryTheory.Bicategory.whiskerRight (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) _ _
          (𝟙 (𝟙 (Co.co (⟨a.obj⟩ : Adj B)))) (Opposite.op f.edge.evalAdjunction)) ≫
        (@CategoryTheory.Bicategory.leftUnitor (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Opposite.op f.edge.evalAdjunction)).hom).unop =
      ((λ_ f.edge.evalAdjunction).inv ≫ 𝟙 _ ▷ f.edge.evalAdjunction) ≫
        (Path.evalAdjunctionComp (@Path.nil B (adjunctionQuiver B) a.obj) f.edge).inv :=
    -- `Co.unop_comp₂`, `Co.unop_whiskerRight`, `Co.unop_leftUnitor_hom`, `Co.unop_id₂`, and
    -- `HorizontalBicategory.id_edge` (`rfl`).
    rfl
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  simp [Path.nil_evalAdjunctionComp]
  rfl

private theorem verticalPath_map_rightUnitor
    {a b : (leftAdjointDoubleCategory B).VerticalBicategory} (f : a ⟶ b) :
    (verticalEvaluation B a.obj b.obj).map (ρ_ f).hom =
      (Path.evalAdjunctionComp f.edge (𝟙 b : b ⟶ b).edge).symm.op.hom ≫
        (@CategoryTheory.Bicategory.whiskerLeft (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Co.co ⟨b.obj⟩)
          (Opposite.op f.edge.evalAdjunction) _ _ (𝟙 (𝟙 (Co.co (⟨b.obj⟩ : Adj B))))) ≫
        (@CategoryTheory.Bicategory.rightUnitor (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Opposite.op f.edge.evalAdjunction)).hom := by
  apply Quiver.Hom.unop_inj
  have hlhs : ((verticalEvaluation B a.obj b.obj).map (ρ_ f).hom).unop =
      𝟙 f.edge.evalAdjunction := by
    rw [CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToHom_map]
    -- `verticalEvaluation_obj`, `Path.comp_nil`, and `Opposite.unop_op` align domain/codomain.
    exact (CategoryTheory.eqToHom_unop _).trans (eqToHom_refl _ _)
  have hrhs :
      ((Path.evalAdjunctionComp f.edge (𝟙 b : b ⟶ b).edge).symm.op.hom ≫
        (@CategoryTheory.Bicategory.whiskerLeft (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Co.co ⟨b.obj⟩)
          (Opposite.op f.edge.evalAdjunction) _ _ (𝟙 (𝟙 (Co.co (⟨b.obj⟩ : Adj B))))) ≫
        (@CategoryTheory.Bicategory.rightUnitor (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Opposite.op f.edge.evalAdjunction)).hom).unop =
      ((ρ_ f.edge.evalAdjunction).inv ≫ f.edge.evalAdjunction ◁ 𝟙 _) ≫
        (Path.evalAdjunctionComp f.edge (@Path.nil B (adjunctionQuiver B) b.obj)).inv :=
    -- `Co.unop_comp₂`, `Co.unop_whiskerLeft`, `Co.unop_rightUnitor_hom`, `Co.unop_id₂`, and
    -- `HorizontalBicategory.id_edge` (`rfl`).
    rfl
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  simp [whiskerLeft_id, Path.evalAdjunctionComp_nil]
  rfl

private theorem verticalPath_map_whiskerLeft
    {a b c : (leftAdjointDoubleCategory B).VerticalBicategory}
    (f : a ⟶ b) {g h : b ⟶ c} (α : g ⟶ h) :
    (verticalEvaluation B a.obj c.obj).map (f ◁ α) =
      (Path.evalAdjunctionComp f.edge g.edge).symm.op.hom ≫
        (@CategoryTheory.Bicategory.whiskerLeft (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Co.co ⟨c.obj⟩)
          (Opposite.op f.edge.evalAdjunction) _ _ ((verticalEvaluation B b.obj c.obj).map α)) ≫
        (Path.evalAdjunctionComp f.edge h.edge).symm.op.inv := by
  have hw : f ◁ α = ((leftAdjointDoubleCategory B).transpose.hWhiskerLeft f.edge).map α :=
    HorizontalGlobular.hom_ext
      ((HorizontalBicategory.whiskerLeft_cell f α).trans
        (hWhiskerLeft_map_cell (D := (leftAdjointDoubleCategory B).transpose) f.edge α).symm)
  have hlhs : ((verticalEvaluation B a.obj c.obj).map (f ◁ α)).unop =
      ((verticalEvaluation B a.obj c.obj).map
        (((leftAdjointDoubleCategory B).transpose.hWhiskerLeft f.edge).map α)).unop :=
    congrArg (fun x ↦ ((verticalEvaluation B a.obj c.obj).map x).unop) hw
  have hrhs :
      ((Path.evalAdjunctionComp f.edge g.edge).symm.op.hom ≫
        (@CategoryTheory.Bicategory.whiskerLeft (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Co.co ⟨c.obj⟩)
          (Opposite.op f.edge.evalAdjunction) _ _ ((verticalEvaluation B b.obj c.obj).map α)) ≫
        (Path.evalAdjunctionComp f.edge h.edge).symm.op.inv).unop =
      (Path.evalAdjunctionComp f.edge h.edge).hom ≫
        f.edge.evalAdjunction ◁ ((verticalEvaluation B b.obj c.obj).map α).unop ≫
          (Path.evalAdjunctionComp f.edge g.edge).inv :=
    -- `Co.unop_comp₂`, `Co.unop_whiskerLeft`, `Iso.op_{hom,inv}`, `Iso.symm_{hom,inv}`, and
    -- `Quiver.Hom.unop_op` (`rfl`), up to `Category.assoc`.
    Category.assoc (Path.evalAdjunctionComp f.edge h.edge).hom
      (f.edge.evalAdjunction ◁ ((verticalEvaluation B b.obj c.obj).map α).unop)
      (Path.evalAdjunctionComp f.edge g.edge).inv
  apply Quiver.Hom.unop_inj
  exact hlhs.trans ((verticalEvaluation_hWhiskerLeft ⟨f.edge⟩ α).trans hrhs.symm)

private theorem verticalPath_map_whiskerRight
    {a b c : (leftAdjointDoubleCategory B).VerticalBicategory}
    {f g : a ⟶ b} (α : f ⟶ g) (h : b ⟶ c) :
    (verticalEvaluation B a.obj c.obj).map (α ▷ h) =
      (Path.evalAdjunctionComp f.edge h.edge).symm.op.hom ≫
        (@CategoryTheory.Bicategory.whiskerRight (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Co.co ⟨c.obj⟩) _ _
          ((verticalEvaluation B a.obj b.obj).map α) (Opposite.op h.edge.evalAdjunction)) ≫
        (Path.evalAdjunctionComp g.edge h.edge).symm.op.inv := by
  have hw : α ▷ h = ((leftAdjointDoubleCategory B).transpose.hWhiskerRight h.edge).map α :=
    HorizontalGlobular.hom_ext
      ((HorizontalBicategory.whiskerRight_cell α h).trans
        (hWhiskerRight_map_cell (D := (leftAdjointDoubleCategory B).transpose) h.edge α).symm)
  have hlhs : ((verticalEvaluation B a.obj c.obj).map (α ▷ h)).unop =
      ((verticalEvaluation B a.obj c.obj).map
        (((leftAdjointDoubleCategory B).transpose.hWhiskerRight h.edge).map α)).unop :=
    congrArg (fun x ↦ ((verticalEvaluation B a.obj c.obj).map x).unop) hw
  have hrhs :
      ((Path.evalAdjunctionComp f.edge h.edge).symm.op.hom ≫
        (@CategoryTheory.Bicategory.whiskerRight (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Co.co ⟨c.obj⟩) _ _
          ((verticalEvaluation B a.obj b.obj).map α) (Opposite.op h.edge.evalAdjunction)) ≫
        (Path.evalAdjunctionComp g.edge h.edge).symm.op.inv).unop =
      (Path.evalAdjunctionComp g.edge h.edge).hom ≫
        ((verticalEvaluation B a.obj b.obj).map α).unop ▷ h.edge.evalAdjunction ≫
          (Path.evalAdjunctionComp f.edge h.edge).inv :=
    -- `Co.unop_comp₂`, `Co.unop_whiskerRight`, `Iso.op_{hom,inv}`, `Iso.symm_{hom,inv}`, and
    -- `Quiver.Hom.unop_op` (`rfl`), up to `Category.assoc`.
    Category.assoc (Path.evalAdjunctionComp g.edge h.edge).hom
      (((verticalEvaluation B a.obj b.obj).map α).unop ▷ h.edge.evalAdjunction)
      (Path.evalAdjunctionComp f.edge h.edge).inv
  apply Quiver.Hom.unop_inj
  exact hlhs.trans ((verticalEvaluation_hWhiskerRight α ⟨h.edge⟩).trans hrhs.symm)

/-- Evaluate the strict vertical path bicategory in the 2-cell dual of specified
adjunctions. Its comparisons retain the units and counits of every path composite.
The object and arrow maps compute because they index the mapped cells. -/
@[expose]
def verticalPathEvaluation :
    (leftAdjointDoubleCategory B).VerticalBicategory ⥤ᵖ Co (Adj B) where
  obj a := Co.co ⟨a.obj⟩
  map p := Opposite.op p.edge.evalAdjunction
  map₂ {a b} {_ _} α := (verticalEvaluation B a.obj b.obj).map α
  map₂_id p := (verticalEvaluation B _ _).map_id p
  map₂_comp α β := (verticalEvaluation B _ _).map_comp α β
  mapId a := Iso.refl _
  mapComp f g := (Path.evalAdjunctionComp f.edge g.edge).symm.op
  map₂_whisker_left := by
    intro _ _ _ f _ _ α
    exact verticalPath_map_whiskerLeft B f α
  map₂_whisker_right α h := by exact verticalPath_map_whiskerRight B α h
  map₂_associator f g h := by exact verticalPath_map_associator B f g h
  map₂_left_unitor f := by exact verticalPath_map_leftUnitor B f
  map₂_right_unitor f := by exact verticalPath_map_rightUnitor B f

@[simp]
theorem verticalPathEvaluation_obj (a : (leftAdjointDoubleCategory B).VerticalBicategory) :
    (verticalPathEvaluation B).obj a = Co.co (⟨a.obj⟩ : Adj B) := (rfl)

@[simp]
theorem verticalPathEvaluation_map {a b : (leftAdjointDoubleCategory B).VerticalBicategory}
    (p : a ⟶ b) : (verticalPathEvaluation B).map p = Opposite.op p.edge.evalAdjunction := (rfl)

/-- On each hom-category evaluation is the original functor of reversed conjugate pairs. -/
@[simp]
theorem verticalPathEvaluation_mapFunctor
    (a b : (leftAdjointDoubleCategory B).VerticalBicategory) :
    (verticalPathEvaluation B).mapFunctor a b = verticalEvaluation B a.obj b.obj := (rfl)

/-- The path composition comparison is the opposite of the inverse adjunction comparison. -/
@[simp]
theorem verticalPathEvaluation_mapComp
    {a b c : (leftAdjointDoubleCategory B).VerticalBicategory} (p : a ⟶ b) (q : b ⟶ c) :
    (verticalPathEvaluation B).mapComp p q =
      (Path.evalAdjunctionComp p.edge q.edge).symm.op := (rfl)

@[simp]
theorem verticalPathEvaluation_mapId
    (a : (leftAdjointDoubleCategory B).VerticalBicategory) :
    (verticalPathEvaluation B).mapId a = Iso.refl _ := (rfl)

private abbrev verticalGeneratorEvaluationAux :
    (verticalRepresentation B).GeneratorBicategory ⥤ᵖ Co (Adj B) :=
  (verticalRepresentation B).singletonPseudofunctor.comp (verticalPathEvaluation B)

private theorem verticalGeneratorEvaluationAux_mapId
    (a : (verticalRepresentation B).GeneratorBicategory) :
    (verticalGeneratorEvaluationAux B).mapId a = Iso.refl _ := by
  apply Iso.ext
  have hid : ((verticalRepresentation B).singletonPseudofunctor.comp
      (verticalPathEvaluation B)).mapId a =
      (verticalPathEvaluation B).map₂Iso
          ((verticalRepresentation B).singletonPseudofunctor.mapId a) ≪≫
        (verticalPathEvaluation B).mapId
          ((verticalRepresentation B).singletonPseudofunctor.obj a) :=
    Pseudofunctor.comp_mapId _ _ a
  have h2 : ((verticalPathEvaluation B).map₂Iso
      ((verticalRepresentation B).singletonPseudofunctor.mapId a)).hom =
      𝟙 (Opposite.op (Adj.Hom.mk (Adjunction.id a.obj)) :
        ((⟨a.obj⟩ : Adj B) ⟶ ⟨a.obj⟩)ᵒᵖ) :=
    (PrelaxFunctor.map₂Iso_hom _ _).trans (verticalRepresentation_unitIso_inv B a.obj)
  exact (congrArg Iso.hom hid).trans ((Iso.trans_hom _ _).trans
    ((congrArg₂ (· ≫ ·) h2 rfl).trans (Category.id_comp _)))

private theorem verticalGeneratorEvaluationAux_mapComp
    {a b c : (verticalRepresentation B).GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    (verticalGeneratorEvaluationAux B).mapComp f g = Iso.refl _ := by
  apply Iso.ext
  have hcomp : ((verticalRepresentation B).singletonPseudofunctor.comp
      (verticalPathEvaluation B)).mapComp f g =
      (verticalPathEvaluation B).map₂Iso
          ((verticalRepresentation B).singletonPseudofunctor.mapComp f g) ≪≫
        (verticalPathEvaluation B).mapComp
          ((verticalRepresentation B).singletonPseudofunctor.map f)
          ((verticalRepresentation B).singletonPseudofunctor.map g) :=
    Pseudofunctor.comp_mapComp _ _ f g
  have h2 : ((verticalPathEvaluation B).map₂Iso
      ((verticalRepresentation B).singletonPseudofunctor.mapComp f g)).hom =
      𝟙 (Opposite.op (Adj.Hom.mk (f.adj.comp g.adj)) : ((⟨a.obj⟩ : Adj B) ⟶ ⟨c.obj⟩)ᵒᵖ) :=
    (PrelaxFunctor.map₂Iso_hom _ _).trans (verticalRepresentation_mulIso_inv B f g)
  have h3 : ((verticalPathEvaluation B).mapComp
      ((verticalRepresentation B).singletonPseudofunctor.map f)
      ((verticalRepresentation B).singletonPseudofunctor.map g)).hom =
      𝟙 (Opposite.op (Adj.Hom.mk (f.adj.comp g.adj)) : ((⟨a.obj⟩ : Adj B) ⟶ ⟨c.obj⟩)ᵒᵖ) :=
    congrArg (fun e : _ ≅ _ ↦ e.symm.op.hom) (Path.evalAdjunctionComp_toPath_toPath f g)
  exact (congrArg Iso.hom hcomp).trans ((Iso.trans_hom _ _).trans
    ((congrArg₂ (· ≫ ·) h2 h3).trans (Category.id_comp _)))

/-- Evaluation identifies the vertical generator bicategory with the 2-cell dual of
specified adjunctions, strictly preserving composition, identities and coherence.
Its object and arrow maps compute in dependent cell types. -/
@[expose]
def verticalGeneratorEvaluation : StrictPseudofunctor
    (verticalRepresentation B).GeneratorBicategory (Co (Adj B)) where
  __ := (verticalRepresentation B).singletonPseudofunctor.comp (verticalPathEvaluation B)
  map_id _ := rfl
  map_comp _ _ := rfl
  mapId_eq_eqToIso a := by exact verticalGeneratorEvaluationAux_mapId B a
  mapComp_eq_eqToIso f g := by exact verticalGeneratorEvaluationAux_mapComp B f g

@[simp]
theorem verticalGeneratorEvaluation_obj (a : (verticalRepresentation B).GeneratorBicategory) :
    (verticalGeneratorEvaluation B).obj a = Co.co (⟨a.obj⟩ : Adj B) := (rfl)

@[simp]
theorem verticalGeneratorEvaluation_map
    {a b : (verticalRepresentation B).GeneratorBicategory} (f : a ⟶ b) :
    (verticalGeneratorEvaluation B).map f = Opposite.op f := (rfl)

/-- The cell map keeps the reversed left component and its conjugate right component. -/
@[simp]
theorem verticalGeneratorEvaluation_map₂
    {a b : (verticalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorEvaluation B).map₂ α = (verticalEvaluation B a.obj b.obj).map α.hom :=
  (rfl)

@[simp]
theorem verticalGeneratorEvaluation_mapId
    (a : (verticalRepresentation B).GeneratorBicategory) :
    (verticalGeneratorEvaluation B).mapId a = Iso.refl _ :=
  verticalGeneratorEvaluationAux_mapId B a

@[simp]
theorem verticalGeneratorEvaluation_mapComp
    {a b c : (verticalRepresentation B).GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    (verticalGeneratorEvaluation B).mapComp f g = Iso.refl _ :=
  verticalGeneratorEvaluationAux_mapComp B f g

/-- Each reversed conjugate pair is represented by exactly one singleton globular cell. -/
def fullyFaithfulVerticalGeneratorEvaluation
    (a b : (verticalRepresentation B).GeneratorBicategory) :
    ((verticalGeneratorEvaluation B).mapFunctor a b).FullyFaithful where
  preimage α := InducedCategory.homMk
    ((fullyFaithfulVerticalEvaluation B a.obj b.obj).preimage α)
  map_preimage {X Y} α := by
    exact (fullyFaithfulVerticalEvaluation B a.obj b.obj).map_preimage
      (X := ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) a.obj b.obj X⟩)
      (Y := ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) a.obj b.obj Y⟩) α
  preimage_map α := by
    apply InducedCategory.hom_ext
    exact (fullyFaithfulVerticalEvaluation B a.obj b.obj).preimage_map α.hom

instance (a b : (verticalRepresentation B).GeneratorBicategory) :
    ((verticalGeneratorEvaluation B).mapFunctor a b).Full :=
  (fullyFaithfulVerticalGeneratorEvaluation B a b).full

instance (a b : (verticalRepresentation B).GeneratorBicategory) :
    ((verticalGeneratorEvaluation B).mapFunctor a b).Faithful :=
  (fullyFaithfulVerticalGeneratorEvaluation B a b).faithful

variable {B}

/-- Vertical singleton evaluation sends the generator associator to the associator in the
2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_associator_hom {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    (verticalEvaluation B a d).map
        (@CategoryTheory.Bicategory.associator (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom.hom =
      (@CategoryTheory.Bicategory.associator (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Co.co ⟨c⟩) (Co.co ⟨d⟩)
        (Opposite.op F₁) (Opposite.op F₂) (Opposite.op F₃)).hom := by
  have ha := ((verticalGeneratorEvaluation B).map₂_associator_hom_heq
      (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩) F₁ F₂ F₃).trans
    (Bicategory.associator_hom_heq rfl rfl rfl rfl
      (heq_of_eq (verticalGeneratorEvaluation_map (B := B) (a := ⟨a⟩) (b := ⟨b⟩) F₁))
      (heq_of_eq (verticalGeneratorEvaluation_map (B := B) (a := ⟨b⟩) (b := ⟨c⟩) F₂))
      (heq_of_eq (verticalGeneratorEvaluation_map (B := B) (a := ⟨c⟩) (b := ⟨d⟩) F₃)))
  exact (verticalGeneratorEvaluation_map₂ B _).symm.trans (eq_of_heq ha)

/-- Vertical singleton evaluation sends the generator left unitor to the left unitor in the
2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_leftUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (verticalEvaluation B a b).map
        (@CategoryTheory.Bicategory.leftUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ F).hom.hom =
      (@CategoryTheory.Bicategory.leftUnitor (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Opposite.op F)).hom := by
  have ha := ((verticalGeneratorEvaluation B).map₂_leftUnitor_hom_heq
      (a := ⟨a⟩) (b := ⟨b⟩) F).trans
    (Bicategory.leftUnitor_hom_heq rfl rfl
      (heq_of_eq (verticalGeneratorEvaluation_map (B := B) (a := ⟨a⟩) (b := ⟨b⟩) F)))
  exact (verticalGeneratorEvaluation_map₂ B _).symm.trans (eq_of_heq ha)

/-- Vertical singleton evaluation sends the generator right unitor to the right unitor in the
2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_rightUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (verticalEvaluation B a b).map
        (@CategoryTheory.Bicategory.rightUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ F).hom.hom =
      (@CategoryTheory.Bicategory.rightUnitor (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Opposite.op F)).hom := by
  have ha := ((verticalGeneratorEvaluation B).map₂_rightUnitor_hom_heq
      (a := ⟨a⟩) (b := ⟨b⟩) F).trans
    (Bicategory.rightUnitor_hom_heq rfl rfl
      (heq_of_eq (verticalGeneratorEvaluation_map (B := B) (a := ⟨a⟩) (b := ⟨b⟩) F)))
  exact (verticalGeneratorEvaluation_map₂ B _).symm.trans (eq_of_heq ha)

/-- The reversed left component of the vertical left unitor cell of `L(B)` on a specified
adjunction `F` is `(λ_ F.l).inv`. -/
theorem verticalCellEquiv_verticalLeftUnitor_hom {a b : B} (F : Adj.Hom a b) :
    verticalCellEquiv
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (𝟙 (⟨a⟩ : Adj B) ≫ F : (⟨a⟩ : Adj B) ⟶ ⟨b⟩))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F)
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.leftUnitor
            (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      (λ_ F.l).inv := by
  let α :
      (⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (𝟙 (⟨a⟩ : Adj B) ≫ F : (⟨a⟩ : Adj B) ⟶ ⟨b⟩)⟩ :
        (leftAdjointDoubleCategory B).VerticalGlobular a b) ⟶
      ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F⟩ :=
    (@CategoryTheory.Bicategory.leftUnitor
      (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom.hom
  have h1 : verticalCellEquiv
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (𝟙 (⟨a⟩ : Adj B) ≫ F : (⟨a⟩ : Adj B) ⟶ ⟨b⟩))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F)
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.leftUnitor
            (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      ((verticalEvaluation B a b).map α).unop.τl :=
    (congrArg (verticalCellEquiv _ _) (VerticalGlobular.homEquiv_apply α)).symm.trans
      (verticalEvaluation_map_τl B α).symm
  have hτ := congrArg (fun σ ↦ σ.unop.τl) (verticalEvaluation_map_leftUnitor_hom F)
  -- `Co.unop_leftUnitor_hom` (`rfl`) aligns `((λ_ _).hom).unop` with `(λ_ F).inv`.
  exact h1.trans (hτ.trans (Adj.leftUnitor_inv_τl F))

/-- The reversed left component of the vertical right unitor cell of `L(B)` on a specified
adjunction `F` is `(ρ_ F.l).inv`. -/
theorem verticalCellEquiv_verticalRightUnitor_hom {a b : B} (F : Adj.Hom a b) :
    verticalCellEquiv
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (F ≫ 𝟙 (⟨b⟩ : Adj B) : (⟨a⟩ : Adj B) ⟶ ⟨b⟩))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F)
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.rightUnitor
            (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      (ρ_ F.l).inv := by
  let α :
      (⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (F ≫ 𝟙 (⟨b⟩ : Adj B) : (⟨a⟩ : Adj B) ⟶ ⟨b⟩)⟩ :
        (leftAdjointDoubleCategory B).VerticalGlobular a b) ⟶
      ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F⟩ :=
    (@CategoryTheory.Bicategory.rightUnitor
      (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom.hom
  have h1 : verticalCellEquiv
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (F ≫ 𝟙 (⟨b⟩ : Adj B) : (⟨a⟩ : Adj B) ⟶ ⟨b⟩))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F)
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.rightUnitor
            (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      ((verticalEvaluation B a b).map α).unop.τl :=
    (congrArg (verticalCellEquiv _ _) (VerticalGlobular.homEquiv_apply α)).symm.trans
      (verticalEvaluation_map_τl B α).symm
  have hτ := congrArg (fun σ ↦ σ.unop.τl) (verticalEvaluation_map_rightUnitor_hom F)
  -- `Co.unop_rightUnitor_hom` (`rfl`) aligns `((ρ_ _).hom).unop` with `(ρ_ F).inv`.
  exact h1.trans (hτ.trans (Adj.rightUnitor_inv_τl F))

variable (B)

/-- Insert a specified adjunction and reversed conjugate pair as a singleton vertical square.
The object and arrow maps compute in dependent cell types. -/
@[expose]
def verticalGeneratorInclusion : StrictPseudofunctor (Co (Adj B))
    (verticalRepresentation B).GeneratorBicategory :=
  (verticalGeneratorEvaluation B).sectionOf (fullyFaithfulVerticalGeneratorEvaluation B)
    (fun a ↦ ⟨a.unco.obj⟩) (fun f ↦ Opposite.unop f)
    (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
theorem verticalGeneratorInclusion_obj (a : Co (Adj B)) :
    ((verticalGeneratorInclusion B).obj a).obj = a.unco.obj := (rfl)

@[simp]
theorem verticalGeneratorInclusion_map {a b : Co (Adj B)} (f : a ⟶ b) :
    (verticalGeneratorInclusion B).map f = Opposite.unop f := (rfl)

/-- Removing the inserted singleton boundaries recovers the original 2-cell. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂
    {a b : Co (Adj B)} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorEvaluation B).map₂ ((verticalGeneratorInclusion B).map₂ α) = α :=
  eq_of_heq (StrictPseudofunctor.map₂_sectionOf_map₂_heq (verticalGeneratorEvaluation B)
    (fullyFaithfulVerticalGeneratorEvaluation B) (fun a ↦ ⟨a.unco.obj⟩)
    (fun f ↦ Opposite.unop f) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) α)

/-- Insertion reinstates the horizontal unitors around the reversed left component. -/
@[simp]
theorem verticalGeneratorInclusion_map₂_cell
    {a b : Co (Adj B)} {f g : a ⟶ b} (α : f ⟶ g) :
    ((verticalGeneratorInclusion B).map₂ α).hom.cell =
      (verticalCellEquiv
        (@Quiver.Hom.toPath B (adjunctionQuiver B) a.unco.obj b.unco.obj (Opposite.unop f))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) a.unco.obj b.unco.obj (Opposite.unop g))).symm
        α.unop.τl := by
  apply (verticalCellEquiv
    (@Quiver.Hom.toPath B (adjunctionQuiver B) a.unco.obj b.unco.obj (Opposite.unop f))
    (@Quiver.Hom.toPath B (adjunctionQuiver B) a.unco.obj b.unco.obj (Opposite.unop g))).injective
  let φ :
      (⟨@Quiver.Hom.toPath B (adjunctionQuiver B) a.unco.obj b.unco.obj (Opposite.unop f)⟩ :
        (leftAdjointDoubleCategory B).VerticalGlobular a.unco.obj b.unco.obj) ⟶
      ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) a.unco.obj b.unco.obj (Opposite.unop g)⟩ :=
    ((verticalGeneratorInclusion B).map₂ α).hom
  have h1 :
      (verticalCellEquiv
        (@Quiver.Hom.toPath B (adjunctionQuiver B) a.unco.obj b.unco.obj (Opposite.unop f))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) a.unco.obj b.unco.obj (Opposite.unop g)))
        ((verticalGeneratorInclusion B).map₂ α).hom.cell =
      ((verticalEvaluation B a.unco.obj b.unco.obj).map φ).unop.τl :=
    (congrArg (verticalCellEquiv _ _) (VerticalGlobular.homEquiv_apply φ)).symm.trans
      (verticalEvaluation_map_τl B φ).symm
  have hτ : ((verticalEvaluation B a.unco.obj b.unco.obj).map φ).unop.τl = α.unop.τl :=
    -- `verticalGeneratorEvaluation_map₂` aligns `(verticalGeneratorEvaluation B).map₂` with
    -- `verticalEvaluation`.
    congrArg (fun σ ↦ σ.unop.τl)
      (verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂ B α)
  exact (h1.trans hτ).trans (Equiv.apply_symm_apply
    (verticalCellEquiv
      (@Quiver.Hom.toPath B (adjunctionQuiver B) a.unco.obj b.unco.obj (Opposite.unop f))
      (@Quiver.Hom.toPath B (adjunctionQuiver B) a.unco.obj b.unco.obj (Opposite.unop g)))
    α.unop.τl).symm

/-- Reinsert the singleton boundaries of an evaluated globular square. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem verticalGeneratorInclusion_verticalGeneratorEvaluation_map₂
    {a b : (verticalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorInclusion B).map₂ ((verticalGeneratorEvaluation B).map₂ α) = α :=
  eq_of_heq (StrictPseudofunctor.sectionOf_map₂_map₂_heq (verticalGeneratorEvaluation B)
    (fullyFaithfulVerticalGeneratorEvaluation B) (fun a ↦ ⟨a.unco.obj⟩)
    (fun f ↦ Opposite.unop f) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) α)

/-- Evaluation after insertion is the identity, including all comparison data. -/
@[simp]
theorem verticalGeneratorInclusion_comp_verticalGeneratorEvaluation :
    (verticalGeneratorInclusion B).comp (verticalGeneratorEvaluation B) =
      StrictPseudofunctor.id (Co (Adj B)) :=
  StrictPseudofunctor.sectionOf_comp_self (verticalGeneratorEvaluation B)
    (fullyFaithfulVerticalGeneratorEvaluation B) (fun a ↦ ⟨a.unco.obj⟩)
    (fun f ↦ Opposite.unop f) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- Insertion after evaluation recovers the full vertical generator bicategory. -/
@[simp]
theorem verticalGeneratorEvaluation_comp_verticalGeneratorInclusion :
    (verticalGeneratorEvaluation B).comp (verticalGeneratorInclusion B) =
      StrictPseudofunctor.id (verticalRepresentation B).GeneratorBicategory :=
  StrictPseudofunctor.comp_sectionOf_self (verticalGeneratorEvaluation B)
    (fullyFaithfulVerticalGeneratorEvaluation B) (fun a ↦ ⟨a.unco.obj⟩)
    (fun f ↦ Opposite.unop f) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

end TauCeti.Bicategory.leftAdjointDoubleCategory
