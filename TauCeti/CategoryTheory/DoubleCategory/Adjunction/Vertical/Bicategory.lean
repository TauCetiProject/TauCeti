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

section CoUnop

variable {C : Type*} [CategoryTheory.Bicategory C]

private theorem co_unop_whiskerLeft_rhs
    {a b c : Co C} (f : a.unco ⟶ b.unco) {g h : b.unco ⟶ c.unco} {fg fh : a.unco ⟶ c.unco}
    (e₁ : fg ≅ f ≫ g) (e₂ : fh ≅ f ≫ h)
    (α : (Opposite.op g : b ⟶ c) ⟶ Opposite.op h) :
    ((e₁.symm.op.hom : (Opposite.op fg : a ⟶ c) ⟶ Opposite.op (f ≫ g)) ≫
      whiskerLeft (B := Co C) (a := a) (b := b) (c := c) (Opposite.op f) α ≫
      e₂.symm.op.inv).unop =
      e₂.hom ≫ f ◁ α.unop ≫ e₁.inv := by
  simp only [unop_comp, Co.unop_whiskerLeft, Iso.op_hom, Iso.op_inv, Iso.symm_hom,
    Iso.symm_inv, Quiver.Hom.unop_op, Opposite.unop_op, Category.assoc]

private theorem co_unop_whiskerRight_rhs
    {a b c : Co C} {f g : a.unco ⟶ b.unco} {fh gh : a.unco ⟶ c.unco} (h : b.unco ⟶ c.unco)
    (e₁ : fh ≅ f ≫ h) (e₂ : gh ≅ g ≫ h)
    (α : (Opposite.op f : a ⟶ b) ⟶ Opposite.op g) :
    ((e₁.symm.op.hom : (Opposite.op fh : a ⟶ c) ⟶ Opposite.op (f ≫ h)) ≫
      whiskerRight (B := Co C) (a := a) (b := b) (c := c) α (Opposite.op h) ≫
      e₂.symm.op.inv).unop =
      e₂.hom ≫ α.unop ▷ h ≫ e₁.inv := by
  simp only [unop_comp, Co.unop_whiskerRight, Iso.op_hom, Iso.op_inv, Iso.symm_hom,
    Iso.symm_inv, Quiver.Hom.unop_op, Opposite.unop_op, Category.assoc]

private theorem co_unop_associator_rhs
    {a b c d : Co C} {f : a.unco ⟶ b.unco} {g : b.unco ⟶ c.unco} {h : c.unco ⟶ d.unco}
    {fg : a.unco ⟶ c.unco} {gh : b.unco ⟶ d.unco} {fgh₁ fgh₂ : a.unco ⟶ d.unco}
    (e₁₂ : fg ≅ f ≫ g) (e₂₃ : gh ≅ g ≫ h)
    (e₁₂_₃ : fgh₁ ≅ fg ≫ h) (e₁_₂₃ : fgh₂ ≅ f ≫ gh) :
    ((e₁₂_₃.symm.op.hom : (Opposite.op fgh₁ : a ⟶ d) ⟶ Opposite.op (fg ≫ h)) ≫
      whiskerRight (B := Co C) (a := a) (b := c) (c := d) e₁₂.symm.op.hom (Opposite.op h) ≫
      (associator (B := Co C) (a := a) (b := b) (c := c) (d := d)
        (Opposite.op f) (Opposite.op g) (Opposite.op h)).hom ≫
      whiskerLeft (B := Co C) (a := a) (b := b) (c := d) (Opposite.op f) e₂₃.symm.op.inv ≫
      e₁_₂₃.symm.op.inv).unop =
      e₁_₂₃.hom ≫ f ◁ e₂₃.hom ≫ (α_ f g h).inv ≫ e₁₂.inv ▷ h ≫ e₁₂_₃.inv := by
  simp only [unop_comp, Co.unop_whiskerLeft, Co.unop_whiskerRight, Co.unop_associator_hom,
    Iso.op_hom, Iso.op_inv, Iso.symm_hom, Iso.symm_inv, Quiver.Hom.unop_op, Opposite.unop_op,
    Category.assoc]

private theorem co_unop_leftUnitor_rhs
    {a b : Co C} {f f' : a.unco ⟶ b.unco} (e : f' ≅ 𝟙 a.unco ≫ f) :
    ((e.symm.op.hom : (Opposite.op f' : a ⟶ b) ⟶ Opposite.op (𝟙 a.unco ≫ f)) ≫
      whiskerRight (B := Co C) (a := a) (b := a) (c := b)
        (𝟙 (Opposite.op (𝟙 a.unco))) (Opposite.op f) ≫
      (leftUnitor (B := Co C) (a := a) (b := b) (Opposite.op f)).hom).unop =
      (λ_ f).inv ≫ e.inv := by
  simp only [unop_comp, Co.unop_whiskerRight, Co.unop_leftUnitor_hom, unop_id,
    Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op, Opposite.unop_op,
    id_whiskerRight, Category.assoc]
  exact congrArg ((λ_ f).inv ≫ ·) (Category.id_comp e.inv)

private theorem co_unop_rightUnitor_rhs
    {a b : Co C} {f f' : a.unco ⟶ b.unco} (e : f' ≅ f ≫ 𝟙 b.unco) :
    ((e.symm.op.hom : (Opposite.op f' : a ⟶ b) ⟶ Opposite.op (f ≫ 𝟙 b.unco)) ≫
      whiskerLeft (B := Co C) (a := a) (b := b) (c := b)
        (Opposite.op f) (𝟙 (Opposite.op (𝟙 b.unco))) ≫
      (rightUnitor (B := Co C) (a := a) (b := b) (Opposite.op f)).hom).unop =
      (ρ_ f).inv ≫ e.inv := by
  simp only [unop_comp, Co.unop_whiskerLeft, Co.unop_rightUnitor_hom, unop_id,
    Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op, Opposite.unop_op,
    whiskerLeft_id, Category.assoc]
  exact congrArg ((ρ_ f).inv ≫ ·) (Category.id_comp e.inv)

end CoUnop

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B]

private theorem verticalEvaluation_map_eqToHom_unop
    {a b : (leftAdjointDoubleCategory B).VerticalBicategory} {f g : a ⟶ b} (h : f = g) :
    ((verticalEvaluation B a.obj b.obj).map (eqToHom h)).unop =
      eqToHom (congrArg Path.evalAdjunction (congrArg HorizontalGlobular.edge h).symm) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, (verticalEvaluation B a.obj b.obj).map_id]
  exact unop_id

private theorem verticalPath_assoc_unop {a b c d : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c)
    (r : @Path B (adjunctionQuiver B) c d) :
    eqToHom (congrArg Path.evalAdjunction
        (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ p q r).symm) =
      (Path.evalAdjunctionComp p (@Path.comp B (adjunctionQuiver B) _ _ _ q r)).hom ≫
        p.evalAdjunction ◁ (Path.evalAdjunctionComp q r).hom ≫
        (α_ p.evalAdjunction q.evalAdjunction r.evalAdjunction).inv ≫
        (Path.evalAdjunctionComp p q).inv ▷ r.evalAdjunction ≫
        (Path.evalAdjunctionComp (@Path.comp B (adjunctionQuiver B) _ _ _ p q) r).inv := by
  have hp := congrArg (fun σ ↦
    eqToHom (congrArg Path.evalAdjunction
      (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ p q r).symm) ≫ σ ≫
      (α_ p.evalAdjunction q.evalAdjunction r.evalAdjunction).inv ≫
      (Path.evalAdjunctionComp p q).inv ▷ r.evalAdjunction ≫
      (Path.evalAdjunctionComp (@Path.comp B (adjunctionQuiver B) _ _ _ p q) r).inv)
    (Path.evalAdjunctionComp_assoc_hom p q r)
  simpa [Category.assoc, ← comp_whiskerRight] using hp.symm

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
  map₂_whisker_left {a b c} f g h α := by
    have hw : f ◁ α =
        ((leftAdjointDoubleCategory B).transpose.hWhiskerLeft f.edge).map α :=
      HorizontalGlobular.hom_ext
        ((HorizontalBicategory.whiskerLeft_cell f α).trans
          ((leftAdjointDoubleCategory B).transpose.hWhiskerLeft_map_cell f.edge α).symm)
    apply Quiver.Hom.unop_inj
    rw [hw]
    exact (verticalEvaluation_hWhiskerLeft f α).trans
      (co_unop_whiskerLeft_rhs (C := Adj B) (a := Co.co ⟨a.obj⟩) (b := Co.co ⟨b.obj⟩)
        (c := Co.co ⟨c.obj⟩) f.edge.evalAdjunction
        (Path.evalAdjunctionComp f.edge g.edge)
        (Path.evalAdjunctionComp f.edge h.edge)
        ((verticalEvaluation B b.obj c.obj).map α)).symm
  map₂_whisker_right {a b c} {f g} α h := by
    have hw : α ▷ h =
        ((leftAdjointDoubleCategory B).transpose.hWhiskerRight h.edge).map α :=
      HorizontalGlobular.hom_ext
        ((HorizontalBicategory.whiskerRight_cell α h).trans
          ((leftAdjointDoubleCategory B).transpose.hWhiskerRight_map_cell h.edge α).symm)
    apply Quiver.Hom.unop_inj
    rw [hw]
    exact (verticalEvaluation_hWhiskerRight α h).trans
      (co_unop_whiskerRight_rhs (C := Adj B) (a := Co.co ⟨a.obj⟩) (b := Co.co ⟨b.obj⟩)
        (c := Co.co ⟨c.obj⟩) h.edge.evalAdjunction
        (Path.evalAdjunctionComp f.edge h.edge)
        (Path.evalAdjunctionComp g.edge h.edge)
        ((verticalEvaluation B a.obj b.obj).map α)).symm
  map₂_associator {a b c d} f g h := by
    apply Quiver.Hom.unop_inj
    rw [Bicategory.Strict.associator_eqToIso, eqToIso.hom, verticalEvaluation_map_eqToHom_unop]
    exact (verticalPath_assoc_unop B f.edge g.edge h.edge).trans
      (co_unop_associator_rhs (C := Adj B) (a := Co.co ⟨a.obj⟩) (b := Co.co ⟨b.obj⟩)
        (c := Co.co ⟨c.obj⟩) (d := Co.co ⟨d.obj⟩)
        (Path.evalAdjunctionComp f.edge g.edge) (Path.evalAdjunctionComp g.edge h.edge)
        (Path.evalAdjunctionComp (f ≫ g).edge h.edge)
        (Path.evalAdjunctionComp f.edge (g ≫ h).edge)).symm
  map₂_left_unitor {a b} f := by
    apply Quiver.Hom.unop_inj
    rw [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, verticalEvaluation_map_eqToHom_unop]
    refine Eq.trans ?_ (co_unop_leftUnitor_rhs (C := Adj B) (a := Co.co ⟨a.obj⟩)
      (b := Co.co ⟨b.obj⟩)
      (Path.evalAdjunctionComp (@Path.nil B (adjunctionQuiver B) a.obj) f.edge)).symm
    simp only [Path.nil_evalAdjunctionComp, Iso.trans_inv, Iso.symm_inv, eqToIso.inv,
      Iso.inv_hom_id_assoc]
    -- `((𝟙 a) ≫ f).edge` reduces definitionally to `Path.nil.comp f.edge`.
    rfl
  map₂_right_unitor {a b} f := by
    apply Quiver.Hom.unop_inj
    rw [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, verticalEvaluation_map_eqToHom_unop]
    refine Eq.trans ?_ (co_unop_rightUnitor_rhs (C := Adj B) (a := Co.co ⟨a.obj⟩)
      (b := Co.co ⟨b.obj⟩)
      (Path.evalAdjunctionComp f.edge (@Path.nil B (adjunctionQuiver B) b.obj))).symm
    simp only [Path.evalAdjunctionComp_nil, Iso.symm_inv, Iso.inv_hom_id, Path.comp_nil]
    exact eqToHom_refl _ _

@[simp]
theorem verticalPathEvaluation_obj (a : (leftAdjointDoubleCategory B).VerticalBicategory) :
    (verticalPathEvaluation B).obj a = Co.co (⟨a.obj⟩ : Adj B) := (rfl)

@[simp]
theorem verticalPathEvaluation_map {a b : (leftAdjointDoubleCategory B).VerticalBicategory}
    (p : a ⟶ b) : (verticalPathEvaluation B).map p = Opposite.op p.edge.evalAdjunction := (rfl)

/-- On `2`-cells, `verticalPathEvaluation` is the existing vertical globular evaluation. -/
@[simp]
theorem verticalPathEvaluation_map₂ {a b : (leftAdjointDoubleCategory B).VerticalBicategory}
    {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalPathEvaluation B).map₂ α = (verticalEvaluation B a.obj b.obj).map α := (rfl)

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
  have h₁ : (verticalPathEvaluation B).map₂Iso
      ((verticalRepresentation B).singletonPseudofunctor.mapId a) = Iso.refl _ := by
    apply Iso.ext
    rw [PrelaxFunctor.map₂Iso_hom, verticalPathEvaluation_map₂, Iso.refl_hom]
    dsimp only [HorizontalRepresentation.singletonPseudofunctor]
    rw [BicategoryInductionData.inclusion_mapId, HorizontalRepresentation.inductionData_mapUnit,
      Iso.symm_hom]
    exact verticalRepresentation_unitIso_inv B a.obj
  have h₂ : (verticalPathEvaluation B).mapId
      ((verticalRepresentation B).singletonPseudofunctor.obj a) = Iso.refl _ :=
    verticalPathEvaluation_mapId B _
  dsimp only [verticalGeneratorEvaluationAux]
  rw [Pseudofunctor.comp_mapId, h₁, h₂]
  exact Iso.ext (Category.id_comp _)

private theorem verticalGeneratorEvaluationAux_mapComp
    {a b c : (verticalRepresentation B).GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    (verticalGeneratorEvaluationAux B).mapComp f g = Iso.refl _ := by
  have h₁ : (verticalPathEvaluation B).map₂Iso
      ((verticalRepresentation B).singletonPseudofunctor.mapComp f g) = Iso.refl _ := by
    apply Iso.ext
    rw [PrelaxFunctor.map₂Iso_hom, verticalPathEvaluation_map₂, Iso.refl_hom]
    dsimp only [HorizontalRepresentation.singletonPseudofunctor]
    rw [BicategoryInductionData.inclusion_mapComp, HorizontalRepresentation.inductionData_mapMul,
      Iso.symm_hom]
    exact verticalRepresentation_mulIso_inv B f g
  have h₂ : (verticalPathEvaluation B).mapComp
      ((verticalRepresentation B).singletonPseudofunctor.map f)
      ((verticalRepresentation B).singletonPseudofunctor.map g) = Iso.refl _ := by
    apply Iso.ext
    rw [verticalPathEvaluation_mapComp, Iso.op_hom, Iso.symm_hom, Iso.refl_hom]
    exact (congrArg (fun e ↦ e.inv.op) (Path.evalAdjunctionComp_toPath_toPath f g)).trans op_id
  dsimp only [verticalGeneratorEvaluationAux]
  rw [Pseudofunctor.comp_mapComp, h₁, h₂]
  exact Iso.ext (Category.id_comp _)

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
  have hτ := congrArg (fun σ ↦ σ.unop.τl) (verticalEvaluation_map_leftUnitor_hom F)
  -- `singletonFunctor`, `verticalEvaluation`, and `Co` wrap endpoints semireducibly.
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply,
    Co.unop_leftUnitor_hom, Adj.leftUnitor_inv_τl] at hτ
  exact hτ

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
  have hτ := congrArg (fun σ ↦ σ.unop.τl) (verticalEvaluation_map_rightUnitor_hom F)
  -- `singletonFunctor`, `verticalEvaluation`, and `Co` wrap endpoints semireducibly.
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply,
    Co.unop_rightUnitor_hom, Adj.rightUnitor_inv_τl] at hτ
  exact hτ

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
  apply (verticalCellEquiv _ _).injective
  have h := congrArg (fun σ ↦ σ.unop.τl)
    (verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂ B α)
  rw [verticalGeneratorEvaluation_map₂] at h
  -- `verticalGeneratorInclusion` wraps `inductionData.map` endpoints around `f` and `g`.
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply] at h
  exact h.trans (Equiv.apply_symm_apply _ _).symm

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
