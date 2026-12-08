/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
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

private theorem verticalPath_whiskerLeft
    {a b c : (leftAdjointDoubleCategory B).VerticalBicategory}
    (f : a ⟶ b) {g h : b ⟶ c} (α : g ⟶ h) :
    ((verticalEvaluation B a.obj c.obj).map (f ◁ α)).unop =
      (Path.evalAdjunctionComp f.edge h.edge).hom ≫
        f.edge.evalAdjunction ◁ ((verticalEvaluation B b.obj c.obj).map α).unop ≫
          (Path.evalAdjunctionComp f.edge g.edge).inv := by
  have hp := verticalEvaluation_vComp (𝟙 f) α
  erw [(verticalEvaluation B _ _).map_id, unop_id, id_whiskerRight,
    Category.id_comp] at hp
  exact hp

private theorem verticalPath_whiskerRight
    {a b c : (leftAdjointDoubleCategory B).VerticalBicategory}
    {f g : a ⟶ b} (α : f ⟶ g) (h : b ⟶ c) :
    ((verticalEvaluation B a.obj c.obj).map (α ▷ h)).unop =
      (Path.evalAdjunctionComp g.edge h.edge).hom ≫
        ((verticalEvaluation B a.obj b.obj).map α).unop ▷ h.edge.evalAdjunction ≫
          (Path.evalAdjunctionComp f.edge h.edge).inv := by
  have hp := verticalEvaluation_vComp α (𝟙 h)
  erw [(verticalEvaluation B _ _).map_id, unop_id, whiskerLeft_id,
    Category.id_comp] at hp
  have he : (leftAdjointDoubleCategory B).transpose.hCompFunctor.map
      (Prod.mkHom α (𝟙 h)) = α ▷ h := by
    apply HorizontalGlobular.hom_ext
    erw [hCompFunctor_map_cell, DoubleCategoryStruct.transpose_hComp]
  -- Reduce the globular wrappers so the evaluated endpoints agree in the local functor.
  erw [he] at hp
  dsimp only [hCompFunctor, verticalEvaluation] at hp ⊢
  exact hp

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
  rw [CategoryTheory.Bicategory.Strict.associator_eqToIso]
  simp only [eqToIso.hom]
  rw [eqToHom_map]
  dsimp only [verticalEvaluation]
  erw [CategoryTheory.eqToHom_unop]
  -- Evaluate the equality of paths and reverse the target's coherence maps.
  change eqToHom (congrArg Path.evalAdjunction
    (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ f.edge g.edge h.edge).symm) =
    ((((Path.evalAdjunctionComp f.edge (g ≫ h).edge).hom ≫
      f.edge.evalAdjunction ◁ (Path.evalAdjunctionComp g.edge h.edge).hom) ≫
        (α_ f.edge.evalAdjunction g.edge.evalAdjunction h.edge.evalAdjunction).inv) ≫
          (Path.evalAdjunctionComp f.edge g.edge).inv ▷ h.edge.evalAdjunction) ≫
            (Path.evalAdjunctionComp (f ≫ g).edge h.edge).inv
  have hp := Path.evalAdjunctionComp_assoc_hom f.edge g.edge h.edge
  have hq := congrArg (fun σ ↦ eqToHom (congrArg Path.evalAdjunction
    (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ f.edge g.edge h.edge).symm) ≫ σ ≫
      (α_ f.edge.evalAdjunction g.edge.evalAdjunction h.edge.evalAdjunction).inv ≫
        (Path.evalAdjunctionComp f.edge g.edge).inv ▷ h.edge.evalAdjunction ≫
          (Path.evalAdjunctionComp (f ≫ g).edge h.edge).inv) hp
  simpa [Category.assoc, ← comp_whiskerRight] using hq.symm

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
  rw [CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso]
  simp only [eqToIso.hom]
  rw [eqToHom_map]
  dsimp only [verticalEvaluation]
  erw [CategoryTheory.eqToHom_unop]
  -- Compute the reversed left unitor and the identity comparison.
  change eqToHom (congrArg Path.evalAdjunction
    (@Path.nil_comp B (adjunctionQuiver B) _ _ f.edge).symm) = ((λ_ f.edge.evalAdjunction).inv ≫
    𝟙 _ ▷ f.edge.evalAdjunction) ≫
    (Path.evalAdjunctionComp (@Path.nil B (adjunctionQuiver B) a.obj) f.edge).inv
  simp [Path.nil_evalAdjunctionComp]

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
    apply Quiver.Hom.unop_inj
    -- Compute the opposite hom-category operations after fixing the evaluated endpoints.
    change ((verticalEvaluation B a.obj c.obj).map (f ◁ α)).unop =
      ((Path.evalAdjunctionComp f.edge h.edge).hom ≫
        f.edge.evalAdjunction ◁ ((verticalEvaluation B b.obj c.obj).map α).unop) ≫
          (Path.evalAdjunctionComp f.edge g.edge).inv
    erw [Category.assoc]
    exact verticalPath_whiskerLeft B f α
  map₂_whisker_right {a b c} {f g} α h := by
    apply Quiver.Hom.unop_inj
    -- Opposite composition reverses the two comparison factors.
    change ((verticalEvaluation B a.obj c.obj).map (α ▷ h)).unop =
      ((Path.evalAdjunctionComp g.edge h.edge).hom ≫
        ((verticalEvaluation B a.obj b.obj).map α).unop ▷ h.edge.evalAdjunction) ≫
          (Path.evalAdjunctionComp f.edge h.edge).inv
    erw [Category.assoc]
    exact verticalPath_whiskerRight B α h
  map₂_associator f g h := by exact verticalPath_map_associator B f g h
  map₂_left_unitor f := by exact verticalPath_map_leftUnitor B f
  map₂_right_unitor {a b} f := by
    apply Quiver.Hom.unop_inj
    rw [CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso]
    simp only [eqToIso.hom]
    rw [eqToHom_map]
    dsimp only [verticalEvaluation]
    erw [CategoryTheory.eqToHom_unop]
    -- Compute the reversed right unitor and the identity comparison.
    change eqToHom (congrArg Path.evalAdjunction
      (@Path.comp_nil B (adjunctionQuiver B) _ _ f.edge).symm) =
      ((ρ_ f.edge.evalAdjunction).inv ≫ f.edge.evalAdjunction ◁ 𝟙 _) ≫
      (Path.evalAdjunctionComp f.edge (@Path.nil B (adjunctionQuiver B) b.obj)).inv
    simp only [Path.comp_nil, whiskerLeft_id, Category.comp_id,
      Path.evalAdjunctionComp_nil, Iso.symm_inv, Iso.inv_hom_id]
    erw [eqToHom_refl]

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
  dsimp only [verticalGeneratorEvaluationAux]
  rw [Pseudofunctor.comp_mapId]
  erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom]
  -- Singleton inclusion uses the inverse nullary representation comparison.
  change (verticalEvaluation B a.obj a.obj).map
    ((verticalRepresentation B).unitIso a.obj).inv ≫ 𝟙 _ = 𝟙 _
  erw [verticalRepresentation_unitIso_inv, Category.id_comp]
  rfl

private theorem verticalGeneratorEvaluationAux_mapComp
    {a b c : (verticalRepresentation B).GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    (verticalGeneratorEvaluationAux B).mapComp f g = Iso.refl _ := by
  apply Iso.ext
  dsimp only [verticalGeneratorEvaluationAux]
  rw [Pseudofunctor.comp_mapComp]
  erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom]
  -- Reduce singleton inclusion before evaluating the binary comparison.
  change (verticalEvaluation B a.obj c.obj).map
    ((verticalRepresentation B).mulIso f g).inv ≫
      (Path.evalAdjunctionComp
        (@Quiver.Hom.toPath B (adjunctionQuiver B) a.obj b.obj f)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) b.obj c.obj g)).symm.op.hom = 𝟙 _
  erw [verticalRepresentation_mulIso_inv, Path.evalAdjunctionComp_cons_toPath, Category.id_comp]
  rfl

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

private theorem verticalPreimage_whiskerLeft {a b c : Co (Adj B)} (f : a ⟶ b) {g g' : b ⟶ c}
    (α : g ⟶ g') :
    (fullyFaithfulVerticalGeneratorEvaluation B ⟨a.unco.obj⟩ ⟨c.unco.obj⟩).preimage
      (X := Opposite.unop (f ≫ g)) (Y := Opposite.unop (f ≫ g')) (f ◁ α) =
      @CategoryTheory.Bicategory.whiskerLeft (verticalRepresentation B).GeneratorBicategory
        _ ⟨a.unco.obj⟩ ⟨b.unco.obj⟩ ⟨c.unco.obj⟩
        (Opposite.unop f) (Opposite.unop g) (Opposite.unop g')
        ((fullyFaithfulVerticalGeneratorEvaluation B ⟨b.unco.obj⟩ ⟨c.unco.obj⟩).preimage
          (X := Opposite.unop g) (Y := Opposite.unop g') α) := by
  have hp := Pseudofunctor.preimage_whiskerLeft
    (verticalGeneratorEvaluation B).toPseudofunctor (fullyFaithfulVerticalGeneratorEvaluation B)
    (a := ⟨a.unco.obj⟩) (b := ⟨b.unco.obj⟩) (c := ⟨c.unco.obj⟩)
    (Opposite.unop f) (g := (Opposite.unop g)) (g' := Opposite.unop g') α
  simp only [verticalGeneratorEvaluation_mapComp, Iso.refl_hom, Iso.refl_inv] at hp
  erw [Category.id_comp, Category.comp_id] at hp
  exact hp

private theorem verticalPreimage_whiskerRight {a b c : Co (Adj B)}
    {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) :
    (fullyFaithfulVerticalGeneratorEvaluation B ⟨a.unco.obj⟩ ⟨c.unco.obj⟩).preimage
      (X := Opposite.unop (f ≫ g)) (Y := Opposite.unop (f' ≫ g)) (α ▷ g) =
      @CategoryTheory.Bicategory.whiskerRight (verticalRepresentation B).GeneratorBicategory
        _ ⟨a.unco.obj⟩ ⟨b.unco.obj⟩ ⟨c.unco.obj⟩ (Opposite.unop f) (Opposite.unop f')
        ((fullyFaithfulVerticalGeneratorEvaluation B ⟨a.unco.obj⟩ ⟨b.unco.obj⟩).preimage
          (X := Opposite.unop f) (Y := Opposite.unop f') α) (Opposite.unop g) := by
  have hp := Pseudofunctor.preimage_whiskerRight
    (verticalGeneratorEvaluation B).toPseudofunctor (fullyFaithfulVerticalGeneratorEvaluation B)
    (a := ⟨a.unco.obj⟩) (b := ⟨b.unco.obj⟩) (c := ⟨c.unco.obj⟩)
    (f := (Opposite.unop f)) (f' := Opposite.unop f') α (Opposite.unop g)
  simp only [verticalGeneratorEvaluation_mapComp, Iso.refl_hom, Iso.refl_inv] at hp
  erw [Category.id_comp, Category.comp_id] at hp
  exact hp

private theorem verticalPreimage_leftUnitor {a b : Co (Adj B)} (f : a ⟶ b) :
    (fullyFaithfulVerticalGeneratorEvaluation B ⟨a.unco.obj⟩ ⟨b.unco.obj⟩).preimage
      (X := 𝟙 (⟨a.unco.obj⟩ : Adj B) ≫ Opposite.unop f)
      (Y := Opposite.unop f) (λ_ f).hom =
        (@CategoryTheory.Bicategory.leftUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨a.unco.obj⟩ ⟨b.unco.obj⟩ (Opposite.unop f)).hom := by
  have hp := Pseudofunctor.preimage_leftUnitor
    (verticalGeneratorEvaluation B).toPseudofunctor (fullyFaithfulVerticalGeneratorEvaluation B)
    (a := ⟨a.unco.obj⟩) (b := ⟨b.unco.obj⟩)
    (Opposite.unop f)
  simp only [verticalGeneratorEvaluation_mapComp, verticalGeneratorEvaluation_mapId,
    Iso.refl_hom] at hp
  erw [id_whiskerRight, Category.id_comp, Category.id_comp] at hp
  exact hp

private theorem verticalPreimage_rightUnitor {a b : Co (Adj B)} (f : a ⟶ b) :
    (fullyFaithfulVerticalGeneratorEvaluation B ⟨a.unco.obj⟩ ⟨b.unco.obj⟩).preimage
      (X := Opposite.unop (f ≫ 𝟙 b)) (Y := Opposite.unop f) (ρ_ f).hom =
        (@CategoryTheory.Bicategory.rightUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨a.unco.obj⟩ ⟨b.unco.obj⟩ (Opposite.unop f)).hom := by
  have hp := Pseudofunctor.preimage_rightUnitor
    (verticalGeneratorEvaluation B).toPseudofunctor (fullyFaithfulVerticalGeneratorEvaluation B)
    (a := ⟨a.unco.obj⟩) (b := ⟨b.unco.obj⟩)
    (Opposite.unop f)
  simp only [verticalGeneratorEvaluation_mapComp, verticalGeneratorEvaluation_mapId,
    Iso.refl_hom] at hp
  erw [whiskerLeft_id, Category.id_comp, Category.id_comp] at hp
  exact hp

/-- The associator in the 2-cell dual lifts to the vertical generator associator. -/
private theorem verticalPreimage_associator {a b c d : Co (Adj B)}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (fullyFaithfulVerticalGeneratorEvaluation B ⟨a.unco.obj⟩ ⟨d.unco.obj⟩).preimage
      (X := Opposite.unop ((f ≫ g) ≫ h)) (Y := Opposite.unop (f ≫ g ≫ h)) (α_ f g h).hom =
        (@CategoryTheory.Bicategory.associator (verticalRepresentation B).GeneratorBicategory
          _ ⟨a.unco.obj⟩ ⟨b.unco.obj⟩ ⟨c.unco.obj⟩ ⟨d.unco.obj⟩
          (Opposite.unop f) (Opposite.unop g) (Opposite.unop h)).hom := by
  have hp := Pseudofunctor.preimage_associator
    (verticalGeneratorEvaluation B).toPseudofunctor (fullyFaithfulVerticalGeneratorEvaluation B)
    (a := ⟨a.unco.obj⟩) (b := ⟨b.unco.obj⟩) (c := ⟨c.unco.obj⟩) (d := ⟨d.unco.obj⟩)
    (Opposite.unop f) (Opposite.unop g) (Opposite.unop h)
  simp only [verticalGeneratorEvaluation_mapComp, Iso.refl_hom, Iso.refl_inv] at hp
  erw [id_whiskerRight, whiskerLeft_id,
    Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id] at hp
  exact hp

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
  have hp := verticalPreimage_associator (B := B)
    (a := Co.co (⟨a⟩ : Adj B)) (b := Co.co (⟨b⟩ : Adj B))
    (c := Co.co (⟨c⟩ : Adj B)) (d := Co.co (⟨d⟩ : Adj B))
    (Opposite.op F₁) (Opposite.op F₂) (Opposite.op F₃)
  have ha := congrArg ((verticalGeneratorEvaluation B).mapFunctor ⟨a⟩ ⟨d⟩).map hp
  erw [Functor.FullyFaithful.map_preimage] at ha
  exact ha.symm

/-- Vertical singleton evaluation sends the generator left unitor to the left unitor in the
2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_leftUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (verticalEvaluation B a b).map
        (@CategoryTheory.Bicategory.leftUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ F).hom.hom =
      (@CategoryTheory.Bicategory.leftUnitor (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Opposite.op F)).hom :=
  (congrArg ((verticalGeneratorEvaluation B).mapFunctor ⟨a⟩ ⟨b⟩).map
    (verticalPreimage_leftUnitor (B := B) (a := Co.co (⟨a⟩ : Adj B))
      (b := Co.co (⟨b⟩ : Adj B)) (Opposite.op F))).symm.trans
    ((fullyFaithfulVerticalGeneratorEvaluation B ⟨a⟩ ⟨b⟩).map_preimage _)

/-- Vertical singleton evaluation sends the generator right unitor to the right unitor in the
2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_rightUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (verticalEvaluation B a b).map
        (@CategoryTheory.Bicategory.rightUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ F).hom.hom =
      (@CategoryTheory.Bicategory.rightUnitor (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Opposite.op F)).hom :=
  (congrArg ((verticalGeneratorEvaluation B).mapFunctor ⟨a⟩ ⟨b⟩).map
    (verticalPreimage_rightUnitor (B := B) (a := Co.co (⟨a⟩ : Adj B))
      (b := Co.co (⟨b⟩ : Adj B)) (Opposite.op F))).symm.trans
    ((fullyFaithfulVerticalGeneratorEvaluation B ⟨a⟩ ⟨b⟩).map_preimage _)

/-- The reversed left component of the vertical left-unitor square of `L(B)` is the inverse
ambient left unitor on `F.l`. -/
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
  have h₁ := (verticalEvaluation_map_τl (B := B)
      (@CategoryTheory.Bicategory.leftUnitor (verticalRepresentation B).GeneratorBicategory
        _ ⟨a⟩ ⟨b⟩ F).hom.hom).trans
    (congrArg (verticalCellEquiv _ _) (VerticalGlobular.homEquiv_apply _))
  exact h₁.symm.trans (hτ.trans ((congrArg Adj.Hom₂.τl
    (Co.unop_leftUnitor_hom (a := Co.co (⟨a⟩ : Adj B)) (b := Co.co (⟨b⟩ : Adj B))
      (Opposite.op F))).trans (Adj.leftUnitor_inv_τl F)))

/-- The reversed left component of the vertical right-unitor square of `L(B)` is the inverse
ambient right unitor on `F.l`. -/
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
  have h₁ := (verticalEvaluation_map_τl (B := B)
      (@CategoryTheory.Bicategory.rightUnitor (verticalRepresentation B).GeneratorBicategory
        _ ⟨a⟩ ⟨b⟩ F).hom.hom).trans
    (congrArg (verticalCellEquiv _ _) (VerticalGlobular.homEquiv_apply _))
  exact h₁.symm.trans (hτ.trans ((congrArg Adj.Hom₂.τl
    (Co.unop_rightUnitor_hom (a := Co.co (⟨a⟩ : Adj B)) (b := Co.co (⟨b⟩ : Adj B))
      (Opposite.op F))).trans (Adj.rightUnitor_inv_τl F)))

variable (B)

/-- Insert a specified adjunction and reversed conjugate pair as a singleton vertical square.
The object and arrow maps compute in dependent cell types. -/
@[expose]
def verticalGeneratorInclusion : StrictPseudofunctor (Co (Adj B))
    (verticalRepresentation B).GeneratorBicategory :=
  StrictPseudofunctor.mk' {
    obj a := ⟨a.unco.obj⟩
    map f := Opposite.unop f
    map₂ {a b} {f g} α :=
      (fullyFaithfulVerticalGeneratorEvaluation B ⟨a.unco.obj⟩ ⟨b.unco.obj⟩).preimage
        (X := Opposite.unop f) (Y := Opposite.unop g) α
    map₂_id {a b} f :=
      (fullyFaithfulVerticalGeneratorEvaluation B ⟨a.unco.obj⟩ ⟨b.unco.obj⟩).preimage_id
        (X := Opposite.unop f)
    map₂_comp {a b} {f g h} α β :=
      (fullyFaithfulVerticalGeneratorEvaluation B ⟨a.unco.obj⟩ ⟨b.unco.obj⟩).preimage_comp
        (X := Opposite.unop f) (Y := Opposite.unop g) (Z := Opposite.unop h) α β
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left f _ _ α := by
      erw [Category.id_comp, Category.comp_id]
      exact verticalPreimage_whiskerLeft f α
    map₂_whisker_right α g := by
      erw [Category.id_comp, Category.comp_id]
      exact verticalPreimage_whiskerRight α g
    map₂_left_unitor f := by
      erw [Category.id_comp]
      exact verticalPreimage_leftUnitor f
    map₂_right_unitor f := by
      erw [Category.id_comp]
      exact verticalPreimage_rightUnitor f
    map₂_associator f g h := by
      erw [Category.id_comp, Category.comp_id]
      exact verticalPreimage_associator f g h }

@[simp]
theorem verticalGeneratorInclusion_obj (a : Co (Adj B)) :
    ((verticalGeneratorInclusion B).obj a).obj = a.unco.obj := (rfl)

@[simp]
theorem verticalGeneratorInclusion_map {a b : Co (Adj B)} (f : a ⟶ b) :
    (verticalGeneratorInclusion B).map f = Opposite.unop f := (rfl)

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
  erw [Equiv.apply_symm_apply]
  have h := congrArg (fun σ ↦ σ.unop.τl)
    ((fullyFaithfulVerticalGeneratorEvaluation B ⟨a.unco.obj⟩ ⟨b.unco.obj⟩).map_preimage
      (X := Opposite.unop f) (Y := Opposite.unop g) α)
  dsimp only [PrelaxFunctor.mapFunctor] at h
  erw [verticalGeneratorEvaluation_map₂, verticalEvaluation_map_τl,
    VerticalGlobular.homEquiv_apply] at h
  exact h

/-- Removing the inserted singleton boundaries recovers the original 2-cell. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂
    {a b : Co (Adj B)} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorEvaluation B).map₂ ((verticalGeneratorInclusion B).map₂ α) = α :=
  (fullyFaithfulVerticalGeneratorEvaluation B ⟨a.unco.obj⟩ ⟨b.unco.obj⟩).map_preimage
    (X := Opposite.unop f) (Y := Opposite.unop g) α

/-- Reinsert the singleton boundaries of an evaluated globular square. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem verticalGeneratorInclusion_verticalGeneratorEvaluation_map₂
    {a b : (verticalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorInclusion B).map₂ ((verticalGeneratorEvaluation B).map₂ α) = α :=
  (fullyFaithfulVerticalGeneratorEvaluation B a b).preimage_map α

/-- Evaluation after insertion is the identity, including all comparison data. -/
@[simp]
theorem verticalGeneratorInclusion_comp_verticalGeneratorEvaluation :
    (verticalGeneratorInclusion B).comp (verticalGeneratorEvaluation B) =
      StrictPseudofunctor.id (Co (Adj B)) := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq (verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂ B α)

/-- Insertion after evaluation recovers the full vertical generator bicategory. -/
@[simp]
theorem verticalGeneratorEvaluation_comp_verticalGeneratorInclusion :
    (verticalGeneratorEvaluation B).comp (verticalGeneratorInclusion B) =
      StrictPseudofunctor.id (verticalRepresentation B).GeneratorBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq ((fullyFaithfulVerticalGeneratorEvaluation B a b).preimage_map α)

end TauCeti.Bicategory.leftAdjointDoubleCategory
