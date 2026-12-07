/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Path
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Recovering a bicategory and its path 2-category from the globular path presentation

The strict path 2-category `TauCeti.Bicategory.Paths B` embeds into the horizontal globular
bicategory of `TauCeti.Bicategory.Paths.implicitDoubleCategory B` via `pathInclusion`, which is a
strict two-sided inverse to `pathEvaluation`.

Similarly, inserting original arrows and 2-cells as singleton horizontal globular cells via
`generatorInclusion` provides a strict two-sided inverse to `generatorEvaluation`, identifying
the represented generator bicategory strictly with `B` (preserving whiskering, unitors,
associators, and strictness). Composing `generatorInclusion` with the singleton inclusion and
`pathEvaluation` recovers `Paths.singleton`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.5, Proposition 2.7, and
  comparisons 2.9–2.10.
* Calle Sönne's strict pseudofunctor constructors in Mathlib.
-/

public section

universe w v u

namespace TauCeti.Bicategory.Paths

open CategoryTheory CategoryTheory.Bicategory Quiver TauCeti.StrictDoubleCategory
open scoped Bicategory

variable (B : Type u) [bicB : Bicategory.{w, v} B]

/-! ### Strict 2-isomorphism between `Paths B` and `HorizontalBicategory` -/

/-- Insert the strict path bicategory into the horizontal globular bicategory of its
empty-vertical double presentation. The object and arrow maps compute in dependent 2-cell
types. -/
@[expose]
def pathInclusion :
    StrictPseudofunctor (Paths B) (implicitDoubleCategory B).HorizontalBicategory :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨a.as⟩
    map p := ⟨p⟩
    map₂ {a b p q} θ := ⟨(pathCellEquiv p q).symm θ⟩
    map₂_id p := by
      apply HorizontalGlobular.hom_ext
      apply (pathCellEquiv p p).injective
      rw [HorizontalGlobular.id_cell, pathCellEquiv_vId, Equiv.apply_symm_apply]
      rfl
    map₂_comp {a b} {p q r} θ₁ θ₂ := by
      apply HorizontalGlobular.hom_ext
      apply (pathCellEquiv p r).injective
      erw [HorizontalGlobular.comp_cell, DoubleCategoryStruct.Cell.cast_rfl, pathCellEquiv_vComp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left {a b c} p {q q'} θ := by
      apply HorizontalGlobular.hom_ext
      apply (pathCellEquiv _ _).injective
      erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell, DoubleCategoryStruct.Cell.cast_rfl,
        HorizontalBicategory.whiskerLeft_cell, pathCellEquiv_hComp, pathCellEquiv_vId,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, Path.id_whiskerRightEval,
        Category.id_comp]
      rfl
    map₂_whisker_right {a b c} {p p'} θ q := by
      apply HorizontalGlobular.hom_ext
      apply (pathCellEquiv _ _).injective
      erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell, DoubleCategoryStruct.Cell.cast_rfl,
        HorizontalBicategory.whiskerRight_cell, pathCellEquiv_hComp, pathCellEquiv_vId,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, Path.whiskerLeftEval_id,
        Category.comp_id]
      rfl }

@[simp]
theorem pathInclusion_obj (a : Paths B) : ((pathInclusion B).obj a).obj = a.as := (rfl)

@[simp]
theorem pathInclusion_map {a b : Paths B} (p : a ⟶ b) : ((pathInclusion B).map p).edge = p := (rfl)

/-- Evaluating an inserted path cell recovers the original 2-cell in `B`. -/
@[simp]
theorem pathInclusion_map₂ {a b : Paths B} {p q : a ⟶ b} (θ : p ⟶ q) :
    pathCellEquiv p q ((pathInclusion B).map₂ θ).cell = θ :=
  (pathCellEquiv p q).apply_symm_apply θ

/-- Evaluating after insertion is the identity strict 2-functor on `Paths B`. -/
@[simp]
theorem pathInclusion_comp_pathEvaluation :
    (pathInclusion B).comp (pathEvaluation B) = StrictPseudofunctor.id (Paths B) := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b p q θ
    exact heq_of_eq (pathInclusion_map₂ B θ)

/-- Insertion after evaluation is the identity strict 2-functor on the horizontal globular
bicategory. -/
@[simp]
theorem pathEvaluation_comp_pathInclusion :
    (pathEvaluation B).comp (pathInclusion B) =
      StrictPseudofunctor.id (implicitDoubleCategory B).HorizontalBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b p q α
    apply heq_of_eq
    apply HorizontalGlobular.hom_ext
    exact (pathCellEquiv p.edge q.edge).symm_apply_apply α.cell

/-! ### Recursive path representation and length-three reduction evaluation -/

variable {B}

/-- Evaluating right whiskering of a horizontal globular cell between nonempty paths by a
singleton path simply whiskers the evaluated 2-cell on the right by that arrow. -/
@[simp]
theorem horizontalEvaluation_hWhiskerRight_toPath {a b c b' d : B} {p : Path a b} {g : b ⟶ c}
    {q : Path a b'} {h : b' ⟶ c}
    (α : (⟨p.cons g⟩ : (implicitDoubleCategory B).HorizontalGlobular a c) ⟶ ⟨q.cons h⟩)
    (f : c ⟶ d) :
    (horizontalEvaluation B a d).map
        (((implicitDoubleCategory B).hWhiskerRight f.toPath).map α) =
      (horizontalEvaluation B a c).map α ▷ f := by
  -- `hWhiskerRight` is bicategorical right whiskering in the horizontal globular bicategory.
  change (pathEvaluation B).map₂
    (@CategoryTheory.Bicategory.whiskerRight (implicitDoubleCategory B).HorizontalBicategory
      _ ⟨a⟩ ⟨c⟩ ⟨d⟩ _ _ α ⟨f.toPath⟩) = _
  rw [(pathEvaluation B).map₂_whisker_right, StrictPseudofunctor.mapComp_eq_eqToIso,
    StrictPseudofunctor.mapComp_eq_eqToIso]
  simp only [pathEvaluation_map₂, eqToIso.hom, eqToIso.inv, Paths.eqToHom_def]
  -- Unfold the evaluated globular endpoints to apply the path-whiskering formula.
  erw [Paths.whiskerRight_toPath]
  -- The strict path projection preserves concatenation definitionally, so its constraints
  -- are reflexive; normalize only these outer comparison transports.
  change 𝟙 _ ≫ (horizontalEvaluation B a c).map α ▷ f ≫ 𝟙 _ = _
  simp

/-- Evaluating the recursive horizontal representation isomorphism gives the equality
isomorphism identifying the evaluated path with its representative. -/
theorem horizontalRepresentation_repIso_hom {a b : B} (p : Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).hom =
      eqToHom (horizontalRepresentation_rep p).symm := by
  induction p with
  | nil =>
    erw [HorizontalRepresentation.repIso_nil, horizontalRepresentation_unitIso_hom]
    rfl
  | cons p f ih =>
    cases p with
    | nil =>
      erw [HorizontalRepresentation.repIso_cons_nil, Iso.refl_hom,
        (horizontalEvaluation B a _).map_id]
      rfl
    | cons p g =>
      erw [HorizontalRepresentation.repIso_cons_cons, Iso.trans_hom, Functor.map_comp,
        horizontalRepresentation_mulIso_hom, Category.comp_id]
      exact (horizontalEvaluation_hWhiskerRight_toPath (q := .nil)
        ((horizontalRepresentation B).repIso (p.cons g)).hom f).trans
        (by
          erw [ih, CategoryTheory.Bicategory.eqToHom_whiskerRight]
          rfl)

/-- Evaluating the inverse recursive horizontal comparison gives the opposite equality map. -/
theorem horizontalRepresentation_repIso_inv {a b : B} (p : Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).inv =
      eqToHom (horizontalRepresentation_rep p) := by
  have h : (horizontalEvaluation B a b).mapIso ((horizontalRepresentation B).repIso p) =
      eqToIso (horizontalRepresentation_rep p).symm :=
    Iso.ext (horizontalRepresentation_repIso_hom p)
  exact congrArg Iso.inv h

/-- Evaluating the right-associated reduction of a length-three horizontal path gives the
ambient associator. -/
@[simp]
theorem horizontalEvaluation_rightReductionIso {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).mapIso
        ((horizontalRepresentation B).rightReductionIso f g h) =
      α_ f g h := by
  apply Iso.ext
  have he : Path.evalComp f.toPath (g.toPath.cons h) = α_ f g h :=
    Path.evalComp_cons_toPath_cons Path.nil f g h
  have he' : Path.evalComp f.toPath (g ≫ h).toPath = Iso.refl (f ≫ g ≫ h) :=
    (Path.evalComp_toPath f.toPath (g ≫ h)).trans (Path.evalCons_cons Path.nil f (g ≫ h))
  rw [Functor.mapIso_hom, HorizontalRepresentation.rightReductionIso_hom]
  erw [Functor.map_comp]
  have hw : (horizontalEvaluation B a d).map
      (((implicitDoubleCategory B).hWhiskerLeft f.toPath).map
        ((horizontalRepresentation B).mulIso g h).hom) =
      Path.whiskerLeftEval f.toPath
        ((horizontalEvaluation B b d).map ((horizontalRepresentation B).mulIso g h).hom) := by
    -- `hWhiskerLeft` is bicategorical left whiskering in `HorizontalBicategory`.
    change pathCellEquiv _ _ (@CategoryTheory.Bicategory.whiskerLeft
      (implicitDoubleCategory B).HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨d⟩
      ({ edge := f.toPath } : (⟨a⟩ : (implicitDoubleCategory B).HorizontalBicategory) ⟶ ⟨b⟩) _ _
      ((horizontalRepresentation B).mulIso g h).hom).cell = _
    exact pathCellEquiv_whiskerLeft
      ({ edge := f.toPath } : (⟨a⟩ : (implicitDoubleCategory B).HorizontalBicategory) ⟶ ⟨b⟩)
      ((horizontalRepresentation B).mulIso g h).hom
  erw [hw, horizontalRepresentation_mulIso_hom, horizontalRepresentation_mulIso_hom,
    Path.whiskerLeftEval_def, he, he']
  simp only [Iso.refl_inv]
  -- Normalize the evaluated singleton endpoints so `simp` cancels the identity factors.
  change ((α_ f g h).hom ≫ f ◁ 𝟙 (g ≫ h) ≫ 𝟙 (f ≫ g ≫ h)) ≫ 𝟙 (f ≫ g ≫ h) = (α_ f g h).hom
  simp

/-! ### Strict 2-isomorphism between `B` and `GeneratorBicategory` -/

private theorem preimage_whiskerLeft {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (α : g ⟶ g') :
    (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨c⟩).preimage (X := f ≫ g) (Y := f ≫ g') (f ◁ α) =
      @CategoryTheory.Bicategory.whiskerLeft (horizontalRepresentation B).GeneratorBicategory
        _ ⟨a⟩ ⟨b⟩ ⟨c⟩ f g g'
        ((fullyFaithfulGeneratorEvaluation B ⟨b⟩ ⟨c⟩).preimage (X := g) (Y := g') α) := by
  have hp := Pseudofunctor.preimage_whiskerLeft
    (generatorEvaluation B).toPseudofunctor (fullyFaithfulGeneratorEvaluation B)
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) f (g := g) (g' := g') α
  simp only [generatorEvaluation_mapComp, Iso.refl_hom, Iso.refl_inv] at hp
  erw [Category.id_comp, Category.comp_id] at hp
  exact hp

private theorem preimage_whiskerRight {a b c : B} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) :
    (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨c⟩).preimage (X := f ≫ g) (Y := f' ≫ g) (α ▷ g) =
      @CategoryTheory.Bicategory.whiskerRight (horizontalRepresentation B).GeneratorBicategory
        _ ⟨a⟩ ⟨b⟩ ⟨c⟩ f f'
        ((fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).preimage (X := f) (Y := f') α) g := by
  have hp := Pseudofunctor.preimage_whiskerRight
    (generatorEvaluation B).toPseudofunctor (fullyFaithfulGeneratorEvaluation B)
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (f := f) (f' := f') α g
  simp only [generatorEvaluation_mapComp, Iso.refl_hom, Iso.refl_inv] at hp
  erw [Category.id_comp, Category.comp_id] at hp
  exact hp

private theorem preimage_leftUnitor {a b : B} (f : a ⟶ b) :
    (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).preimage (X := 𝟙 a ≫ f) (Y := f) (λ_ f).hom =
      (@CategoryTheory.Bicategory.leftUnitor (horizontalRepresentation B).GeneratorBicategory
        _ ⟨a⟩ ⟨b⟩ f).hom := by
  have hp := Pseudofunctor.preimage_leftUnitor
    (generatorEvaluation B).toPseudofunctor (fullyFaithfulGeneratorEvaluation B)
    (a := ⟨a⟩) (b := ⟨b⟩) f
  simp only [generatorEvaluation_mapComp, generatorEvaluation_mapId, Iso.refl_hom] at hp
  erw [CategoryTheory.Bicategory.id_whiskerRight, Category.id_comp, Category.id_comp] at hp
  exact hp

private theorem preimage_rightUnitor {a b : B} (f : a ⟶ b) :
    (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).preimage (X := f ≫ 𝟙 b) (Y := f) (ρ_ f).hom =
      (@CategoryTheory.Bicategory.rightUnitor (horizontalRepresentation B).GeneratorBicategory
        _ ⟨a⟩ ⟨b⟩ f).hom := by
  have hp := Pseudofunctor.preimage_rightUnitor
    (generatorEvaluation B).toPseudofunctor (fullyFaithfulGeneratorEvaluation B)
    (a := ⟨a⟩) (b := ⟨b⟩) f
  simp only [generatorEvaluation_mapComp, generatorEvaluation_mapId, Iso.refl_hom] at hp
  erw [CategoryTheory.Bicategory.whiskerLeft_id, Category.id_comp, Category.id_comp] at hp
  exact hp

private theorem preimage_associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨d⟩).preimage
        (X := (f ≫ g) ≫ h) (Y := f ≫ g ≫ h) (α_ f g h).hom =
      (@CategoryTheory.Bicategory.associator (horizontalRepresentation B).GeneratorBicategory
        _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom := by
  have hp := Pseudofunctor.preimage_associator
    (generatorEvaluation B).toPseudofunctor (fullyFaithfulGeneratorEvaluation B)
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩) f g h
  simp only [generatorEvaluation_mapComp, Iso.refl_hom, Iso.refl_inv] at hp
  erw [CategoryTheory.Bicategory.id_whiskerRight, CategoryTheory.Bicategory.whiskerLeft_id,
    Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id] at hp
  exact hp

/-- Horizontal singleton evaluation sends the generator left unitor to the ambient left
unitor. -/
theorem horizontalEvaluation_map_leftUnitor_hom {a b : B} (f : a ⟶ b) :
    (horizontalEvaluation B a b).map
        (@CategoryTheory.Bicategory.leftUnitor (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ f).hom.hom = (λ_ f).hom := by
  have hl := (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).map_preimage
    (X := 𝟙 a ≫ f) (Y := f) (λ_ f).hom
  rw [preimage_leftUnitor] at hl
  exact hl

/-- Horizontal singleton evaluation sends the generator right unitor to the ambient right
unitor. -/
theorem horizontalEvaluation_map_rightUnitor_hom {a b : B} (f : a ⟶ b) :
    (horizontalEvaluation B a b).map
        (@CategoryTheory.Bicategory.rightUnitor (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ f).hom.hom = (ρ_ f).hom := by
  have hr := (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).map_preimage
    (X := f ≫ 𝟙 b) (Y := f) (ρ_ f).hom
  rw [preimage_rightUnitor] at hr
  exact hr

/-- Horizontal singleton evaluation sends the generator associator to the ambient
associator. -/
theorem horizontalEvaluation_map_associator_hom {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).map
        (@CategoryTheory.Bicategory.associator (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom.hom = (α_ f g h).hom := by
  have ha := (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨d⟩).map_preimage
    (X := (f ≫ g) ≫ h) (Y := f ≫ g ≫ h) (α_ f g h).hom
  rw [preimage_associator] at ha
  exact ha

variable (B)

/-- Insert each original arrow and 2-cell as a singleton horizontal globular square.
The object and arrow maps compute in dependent cell types. -/
@[expose]
def generatorInclusion : StrictPseudofunctor B (horizontalRepresentation B).GeneratorBicategory :=
  StrictPseudofunctor.mk' {
    obj a := ⟨a⟩
    map f := f
    map₂ {a b} {f g} α :=
      (fullyFaithfulGeneratorEvaluation B ⟨a⟩ ⟨b⟩).preimage (X := f) (Y := g) α
    map₂_id f := (fullyFaithfulGeneratorEvaluation B _ _).preimage_id (X := f)
    map₂_comp {a b} {f g h} α β :=
      (fullyFaithfulGeneratorEvaluation B _ _).preimage_comp (X := f) (Y := g) (Z := h) α β
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left f _ _ α := by
      erw [Category.id_comp, Category.comp_id]
      exact preimage_whiskerLeft f α
    map₂_whisker_right α g := by
      erw [Category.id_comp, Category.comp_id]
      exact preimage_whiskerRight α g
    map₂_left_unitor f := by
      erw [Category.id_comp]
      exact preimage_leftUnitor f
    map₂_right_unitor f := by
      erw [Category.id_comp]
      exact preimage_rightUnitor f
    map₂_associator f g h := by
      erw [Category.id_comp, Category.comp_id]
      exact preimage_associator f g h }

@[simp]
theorem generatorInclusion_obj (a : B) : ((generatorInclusion B).obj a).obj = a := (rfl)

@[simp]
theorem generatorInclusion_map {a b : B} (f : a ⟶ b) :
    (generatorInclusion B).map f = f := (rfl)

/-- Removing the inserted singleton boundaries recovers the original 2-cell. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem generatorEvaluation_generatorInclusion_map₂ {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ ((generatorInclusion B).map₂ α) = α :=
  (fullyFaithfulGeneratorEvaluation B _ _).map_preimage (X := f) (Y := g) α

/-- Reinsert the singleton boundaries of an evaluated globular square. -/
-- The evaluation formula is the simp normal form; use cancellation explicitly.
theorem generatorInclusion_generatorEvaluation_map₂
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorInclusion B).map₂ ((generatorEvaluation B).map₂ α) = α :=
  (fullyFaithfulGeneratorEvaluation B a b).preimage_map α

/-- Evaluation after insertion is the identity, including all comparison data. -/
@[simp]
theorem generatorInclusion_comp_generatorEvaluation :
    (generatorInclusion B).comp (generatorEvaluation B) = StrictPseudofunctor.id B := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq (generatorEvaluation_generatorInclusion_map₂ B α)

/-- Insertion after evaluation recovers the full horizontal generator bicategory. -/
@[simp]
theorem generatorEvaluation_comp_generatorInclusion :
    (generatorEvaluation B).comp (generatorInclusion B) =
      StrictPseudofunctor.id (horizontalRepresentation B).GeneratorBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq ((fullyFaithfulGeneratorEvaluation B a b).preimage_map α)

/-- The represented generator bicategory is strict whenever `B` is strict. -/
instance instStrictGeneratorBicategory [Bicategory.Strict B] :
    Bicategory.Strict (horizontalRepresentation B).GeneratorBicategory :=
  (generatorEvaluation B).strict_of_comp_eq_id (generatorInclusion B)
    (generatorEvaluation_comp_generatorInclusion B)

/-- Strictness of the represented generator bicategory is equivalent to strictness of `B`. -/
theorem strict_generatorBicategory_iff :
    Bicategory.Strict (horizontalRepresentation B).GeneratorBicategory ↔ Bicategory.Strict B :=
  ⟨fun _ ↦ (generatorInclusion B).strict_of_comp_eq_id (generatorEvaluation B)
      (generatorInclusion_comp_generatorEvaluation B),
    fun _ ↦ instStrictGeneratorBicategory B⟩

/-! ### Compatibility with `Paths.singleton` -/

private theorem pseudofunctor_hext {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁]
    {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂] {P Q : B₁ ⥤ᵖ B₂}
    (ho : ∀ a, P.obj a = Q.obj a)
    (hm : ∀ {a b : B₁} (f : a ⟶ b), HEq (P.map f) (Q.map f))
    (h₂ : ∀ {a b : B₁} {f g : a ⟶ b} (α : f ⟶ g), HEq (P.map₂ α) (Q.map₂ α))
    (hId : ∀ a, HEq (P.mapId a) (Q.mapId a))
    (hComp : ∀ {a b c : B₁} (f : a ⟶ b) (g : b ⟶ c), HEq (P.mapComp f g) (Q.mapComp f g)) :
    P = Q := by
  rcases P with ⟨⟨⟨⟨Po, Pm⟩, P₂⟩, _, _⟩, PId, PComp, _, _, _, _, _⟩
  rcases Q with ⟨⟨⟨⟨Qo, Qm⟩, Q₂⟩, _, _⟩, QId, QComp, _, _, _, _, _⟩
  obtain rfl : Po = Qo := funext ho
  have hm' : @Pm = @Qm := by funext a b f; exact eq_of_heq (hm f)
  cases hm'
  have h₂' : @P₂ = @Q₂ := by funext a b f g α; exact eq_of_heq (h₂ α)
  cases h₂'
  have hId' : PId = QId := by funext a; exact eq_of_heq (hId a)
  have hComp' : @PComp = @QComp := by funext a b c f g; exact eq_of_heq (hComp f g)
  cases hId'
  cases hComp'
  rfl

/-- Passing from represented generators to `Paths B` via singleton inclusion agrees with
evaluating to `B` and applying `Paths.singleton B`. -/
theorem singletonPseudofunctor_comp_pathEvaluation :
    (horizontalRepresentation B).singletonPseudofunctor.comp (pathEvaluation B).toPseudofunctor =
      (generatorEvaluation B).toPseudofunctor.comp (Paths.singleton B) := by
  refine pseudofunctor_hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) ?_ ?_
  · intro a
    apply heq_of_eq
    apply Iso.ext
    erw [Pseudofunctor.comp_mapId, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      Pseudofunctor.comp_mapId, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.hom, eqToHom_refl,
      generatorEvaluation_mapId, Iso.refl_hom,
      BicategoryInductionData.inclusion_mapId,
      HorizontalRepresentation.inductionData_mapUnit, Iso.symm_hom,
      Paths.comp₂_def, Paths.comp₂_def]
    -- Both composite identity comparisons live in `a.obj ⟶ a.obj` via `Paths.comp₂_def`.
    change ((horizontalEvaluation B a.obj a.obj).map
          ((horizontalRepresentation B).unitIso a.obj).inv ≫
        𝟙 (𝟙 a.obj) : (𝟙 a.obj : a.obj ⟶ a.obj) ⟶ 𝟙 a.obj) =
      (𝟙 (𝟙 a.obj) ≫ 𝟙 (𝟙 a.obj) : (𝟙 a.obj : a.obj ⟶ a.obj) ⟶ 𝟙 a.obj)
    rw [horizontalRepresentation_unitIso_inv]
    rfl
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    erw [Pseudofunctor.comp_mapComp, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      Pseudofunctor.comp_mapComp, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToHom_refl,
      generatorEvaluation_mapComp, Iso.refl_hom,
      BicategoryInductionData.inclusion_mapComp,
      HorizontalRepresentation.inductionData_mapMul, Iso.symm_hom,
      Paths.comp₂_def, Paths.comp₂_def]
    let f' : a.obj ⟶ b.obj := f
    let g' : b.obj ⟶ c.obj := g
    -- Both composite composition comparisons live in `a.obj ⟶ c.obj` via `Paths.comp₂_def`.
    change ((horizontalEvaluation B a.obj c.obj).map
          ((horizontalRepresentation B).mulIso f' g').inv ≫
        𝟙 (f' ≫ g') : f' ≫ g' ⟶ f' ≫ g') =
      (𝟙 (f' ≫ g') ≫ 𝟙 (f' ≫ g') : f' ≫ g' ⟶ f' ≫ g')
    rw [horizontalRepresentation_mulIso_inv]
    rfl

/-- Inserting generators, passing to singleton paths, and evaluating to `Paths B` recovers
`Paths.singleton B`, including its identity and composition comparisons. -/
theorem generatorInclusion_comp_singletonPseudofunctor_comp_pathEvaluation :
    (generatorInclusion B).toPseudofunctor.comp
        ((horizontalRepresentation B).singletonPseudofunctor.comp
          (pathEvaluation B).toPseudofunctor) =
      Paths.singleton B := by
  rw [singletonPseudofunctor_comp_pathEvaluation]
  refine pseudofunctor_hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) ?_ ?_ ?_
  · intro a b f g α
    exact heq_of_eq (generatorEvaluation_generatorInclusion_map₂ B α)
  · intro a
    apply heq_of_eq
    apply Iso.ext
    erw [Pseudofunctor.comp_mapId, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      Pseudofunctor.comp_mapId, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      (generatorInclusion B).mapId_eq_eqToIso a, eqToIso.hom, eqToHom_refl,
      PrelaxFunctor.map₂_id, generatorEvaluation_mapId, Iso.refl_hom,
      Category.id_comp, Category.id_comp]
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    erw [Pseudofunctor.comp_mapComp, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      Pseudofunctor.comp_mapComp, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      (generatorInclusion B).mapComp_eq_eqToIso f g, eqToIso.hom, eqToHom_refl,
      PrelaxFunctor.map₂_id, generatorEvaluation_mapComp, Iso.refl_hom,
      Category.id_comp, Category.id_comp]

end TauCeti.Bicategory.Paths
