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
  have hl : ((verticalEvaluation B a.obj d.obj).map (α_ f g h).hom).unop =
      eqToHom (congrArg Path.evalAdjunction
        (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ f.edge g.edge h.edge).symm) := by
    rw [CategoryTheory.Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToHom_map]
    -- `verticalEvaluation` and `Opposite` hom-category wrappers are opaque to `rw`.
    erw [CategoryTheory.eqToHom_unop]
    rfl
  apply Quiver.Hom.unop_inj
  refine hl.trans ?_
  dsimp only [verticalEvaluation]
  -- Unfold `Co` and `Opposite` hom-category wrappers around the associator and comparisons.
  have hr : ((Path.evalAdjunctionComp (f ≫ g).edge h.edge).symm.op.hom ≫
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
    erw [Co.unop_comp₂, Co.unop_comp₂, Co.unop_comp₂, Co.unop_comp₂,
      Co.unop_whiskerLeft, Co.unop_whiskerRight, Co.unop_associator_hom]
    simp only [Iso.op_hom, Iso.op_inv, Iso.symm_hom, Iso.symm_inv, Quiver.Hom.unop_op,
      Opposite.unop_op, Category.assoc]
  refine Eq.trans ?_ hr.symm
  have hp := congrArg (fun σ ↦
    eqToHom (congrArg Path.evalAdjunction
      (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ f.edge g.edge h.edge).symm) ≫ σ ≫
      (α_ f.edge.evalAdjunction g.edge.evalAdjunction h.edge.evalAdjunction).inv ≫
      (Path.evalAdjunctionComp f.edge g.edge).inv ▷ h.edge.evalAdjunction ≫
      (Path.evalAdjunctionComp (f ≫ g).edge h.edge).inv)
    (Path.evalAdjunctionComp_assoc_hom f.edge g.edge h.edge)
  simpa [Category.assoc, ← comp_whiskerRight] using hp.symm

private theorem verticalPath_map_leftUnitor
    {a b : (leftAdjointDoubleCategory B).VerticalBicategory} (f : a ⟶ b) :
    (verticalEvaluation B a.obj b.obj).map (λ_ f).hom =
      (Path.evalAdjunctionComp (𝟙 a : a ⟶ a).edge f.edge).symm.op.hom ≫
        (@CategoryTheory.Bicategory.whiskerRight (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) _ _
          (𝟙 (𝟙 (Co.co (⟨a.obj⟩ : Adj B)))) (Opposite.op f.edge.evalAdjunction)) ≫
        (@CategoryTheory.Bicategory.leftUnitor (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Opposite.op f.edge.evalAdjunction)).hom := by
  have hl : ((verticalEvaluation B a.obj b.obj).map (λ_ f).hom).unop =
      eqToHom (congrArg Path.evalAdjunction
        (@Path.nil_comp B (adjunctionQuiver B) _ _ f.edge).symm) := by
    rw [CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToHom_map]
    -- `verticalEvaluation` and `Opposite` hom-category wrappers are opaque to `rw`.
    erw [CategoryTheory.eqToHom_unop]
    rfl
  apply Quiver.Hom.unop_inj
  refine hl.trans ?_
  dsimp only [verticalEvaluation]
  -- Unfold `Co` and `Opposite` hom-category wrappers around the left unitor and comparison.
  have hr : ((Path.evalAdjunctionComp (𝟙 a : a ⟶ a).edge f.edge).symm.op.hom ≫
      (@CategoryTheory.Bicategory.whiskerRight (Co (Adj B)) _
        (Co.co ⟨a.obj⟩) (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) _ _
        (𝟙 (𝟙 (Co.co (⟨a.obj⟩ : Adj B)))) (Opposite.op f.edge.evalAdjunction)) ≫
      (@CategoryTheory.Bicategory.leftUnitor (Co (Adj B)) _
        (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Opposite.op f.edge.evalAdjunction)).hom).unop =
      ((λ_ f.edge.evalAdjunction).inv ≫ 𝟙 _ ▷ f.edge.evalAdjunction) ≫
        (Path.evalAdjunctionComp (@Path.nil B (adjunctionQuiver B) a.obj) f.edge).inv := by
    erw [Co.unop_comp₂, Co.unop_comp₂, Co.unop_whiskerRight, Co.unop_leftUnitor_hom,
      Co.unop_id₂]
    rfl
  refine Eq.trans ?_ hr.symm
  simp only [Path.nil_evalAdjunctionComp, id_whiskerRight, Category.comp_id, Iso.trans_inv,
    Iso.symm_inv, eqToIso.inv, Iso.inv_hom_id_assoc]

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
      HorizontalGlobular.hom_ext rfl
    apply Quiver.Hom.unop_inj
    rw [hw]
    dsimp only [verticalEvaluation]
    -- Unfold `Co`, `Opposite`, and `hWhiskerLeft` endpoint wrappers on the target.
    erw [verticalEvaluation_hWhiskerLeft f α, Co.unop_comp₂, Co.unop_comp₂, Co.unop_whiskerLeft]
    simp only [Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op, Opposite.unop_op, Category.assoc]
    rfl
  map₂_whisker_right {a b c} {f g} α h := by
    have hw : α ▷ h =
        ((leftAdjointDoubleCategory B).transpose.hWhiskerRight h.edge).map α :=
      HorizontalGlobular.hom_ext rfl
    apply Quiver.Hom.unop_inj
    rw [hw]
    dsimp only [verticalEvaluation]
    -- Unfold `Co`, `Opposite`, and `hWhiskerRight` endpoint wrappers on the target.
    erw [verticalEvaluation_hWhiskerRight α h, Co.unop_comp₂, Co.unop_comp₂, Co.unop_whiskerRight]
    simp only [Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op, Opposite.unop_op, Category.assoc]
    rfl
  map₂_associator f g h := by exact verticalPath_map_associator B f g h
  map₂_left_unitor f := by exact verticalPath_map_leftUnitor B f
  map₂_right_unitor {a b} f := by
    have hl : ((verticalEvaluation B a.obj b.obj).map (ρ_ f).hom).unop =
        eqToHom (congrArg Path.evalAdjunction
          (@Path.comp_nil B (adjunctionQuiver B) _ _ f.edge).symm) := by
      rw [CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToHom_map]
      -- `verticalEvaluation` and `Opposite` hom-category wrappers are opaque to `rw`.
      erw [CategoryTheory.eqToHom_unop]
      rfl
    apply Quiver.Hom.unop_inj
    refine hl.trans ?_
    dsimp only [verticalEvaluation]
    -- Unfold `Co` and `Opposite` hom-category wrappers around the right unitor and comparison.
    have hr : ((Path.evalAdjunctionComp f.edge (𝟙 b : b ⟶ b).edge).symm.op.hom ≫
        (@CategoryTheory.Bicategory.whiskerLeft (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Co.co ⟨b.obj⟩)
          (Opposite.op f.edge.evalAdjunction) _ _ (𝟙 (𝟙 (Co.co (⟨b.obj⟩ : Adj B))))) ≫
        (@CategoryTheory.Bicategory.rightUnitor (Co (Adj B)) _
          (Co.co ⟨a.obj⟩) (Co.co ⟨b.obj⟩) (Opposite.op f.edge.evalAdjunction)).hom).unop =
        ((ρ_ f.edge.evalAdjunction).inv ≫ f.edge.evalAdjunction ◁ 𝟙 _) ≫
          (Path.evalAdjunctionComp f.edge (@Path.nil B (adjunctionQuiver B) b.obj)).inv := by
      erw [Co.unop_comp₂, Co.unop_comp₂, Co.unop_whiskerLeft, Co.unop_rightUnitor_hom,
        Co.unop_id₂]
      rfl
    refine Eq.trans ?_ hr.symm
    simp only [Path.comp_nil, whiskerLeft_id, Category.comp_id,
      Path.evalAdjunctionComp_nil, Iso.symm_inv, Iso.inv_hom_id]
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
  apply Iso.ext
  dsimp only [verticalGeneratorEvaluationAux,
    StrictDoubleCategory.HorizontalRepresentation.singletonPseudofunctor]
  rw [Pseudofunctor.comp_mapId]
  -- `Pseudofunctor.comp` wraps `map₂Iso` and `mapId` at default transparency.
  erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
    BicategoryInductionData.inclusion_mapId,
    StrictDoubleCategory.HorizontalRepresentation.inductionData_mapUnit, Iso.symm_hom,
    verticalPathEvaluation_map₂, verticalPathEvaluation_mapId, Iso.refl_hom,
    verticalRepresentation_unitIso_inv, Category.id_comp]

private theorem verticalGeneratorEvaluationAux_mapComp
    {a b c : (verticalRepresentation B).GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    (verticalGeneratorEvaluationAux B).mapComp f g = Iso.refl _ := by
  apply Iso.ext
  dsimp only [verticalGeneratorEvaluationAux,
    StrictDoubleCategory.HorizontalRepresentation.singletonPseudofunctor]
  rw [Pseudofunctor.comp_mapComp]
  -- `Pseudofunctor.comp` wraps `map₂Iso` and `mapComp` at default transparency.
  erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
    BicategoryInductionData.inclusion_mapComp,
    StrictDoubleCategory.HorizontalRepresentation.inductionData_mapMul, Iso.symm_hom,
    verticalPathEvaluation_map₂, verticalPathEvaluation_mapComp,
    verticalRepresentation_mulIso_inv, Category.id_comp,
    Path.evalAdjunctionComp_toPath_toPath, Iso.refl_symm, Iso.op_refl, Iso.refl_hom]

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
