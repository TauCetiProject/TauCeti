/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Biequivalence
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Reduction

/-!
# The horizontal bicategory of right-adjoint squares

Horizontal generators and globular right-adjoint squares recover the ambient bicategory.
Evaluation and insertion are strictly inverse strict 2-functors, so the identification
preserves whiskering, unitors and associators without assuming the ambient bicategory strict.
Taking mates commutes with this identification: it changes the unitors on a horizontal
globular square while retaining its underlying 2-cell. In particular, `generatorEvaluation`
strips and `generatorInclusion` inserts the left and inverse right unitors, the derived
path comparisons `repIso` evaluate to equality transports, and the horizontal concatenation
comparisons `repCompIso` evaluate to `Quiver.Path.evalComp`.

The construction uses the represented double isomorphism of mates and the horizontal
comparison for left-adjoint squares, and extends to compatibility with recursive path
reduction (`repPseudofunctor`) at the full pseudofunctor level.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
* Mathlib's mate equivalence, by Yuma Mizuno and Joël Riou, and strict pseudofunctors,
  by Calle Sönne.
-/

public section

universe w v u

namespace TauCeti.Bicategory.rightAdjointDoubleCategory

open CategoryTheory StrictDoubleCategory
open scoped Bicategory Pseudofunctor.StrongTrans

variable (B : Type u) [Bicategory.{w, v} B]

/-- Evaluate a horizontal right-adjoint globular square in the ambient bicategory.
The object and arrow maps compute in dependent 2-cell types. -/
@[expose]
def generatorEvaluation : StrictPseudofunctor
    (horizontalRepresentation B).GeneratorBicategory B :=
  (representedMatesDoubleIso B).inv.horizontalGeneratorPseudofunctor.comp
    (leftAdjointDoubleCategory.generatorEvaluation B)

/-- Insert a 2-cell as a singleton right-adjoint horizontal globular square.
The object and arrow maps compute in dependent 2-cell types. -/
@[expose]
def generatorInclusion : StrictPseudofunctor B
    (horizontalRepresentation B).GeneratorBicategory :=
  (leftAdjointDoubleCategory.generatorInclusion B).comp
    (representedMatesDoubleIso B).hom.horizontalGeneratorPseudofunctor

@[simp]
theorem generatorEvaluation_obj (a : (horizontalRepresentation B).GeneratorBicategory) :
    (generatorEvaluation B).obj a = a.obj := (rfl)

@[simp]
theorem generatorEvaluation_map {a b : (horizontalRepresentation B).GeneratorBicategory}
    (f : a ⟶ b) : (generatorEvaluation B).map f = (f : a.obj ⟶ b.obj) := (rfl)

@[simp]
theorem generatorInclusion_obj (a : B) : ((generatorInclusion B).obj a).obj = a := (rfl)

@[simp]
theorem generatorInclusion_map {a b : B} (f : a ⟶ b) :
    (generatorInclusion B).map f = f := (rfl)

/-- Evaluate the inverse mate as a left-adjoint globular cell. This characterizes the
cell map using the existing horizontal evaluation, without unfolding either 2-functor. -/
@[simp]
theorem generatorEvaluation_map₂
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ α =
      (leftAdjointDoubleCategory.generatorEvaluation B).map₂
        ((representedMatesDoubleIso B).inv.horizontalGeneratorPseudofunctor.map₂ α) := (rfl)

/-- Insertion takes the mate of the corresponding left-adjoint globular square. -/
@[simp]
theorem generatorInclusion_map₂ {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorInclusion B).map₂ α =
      (representedMatesDoubleIso B).hom.horizontalGeneratorPseudofunctor.map₂
        ((leftAdjointDoubleCategory.generatorInclusion B).map₂ α) := (rfl)

/-- Evaluation after insertion fixes every ambient 2-cell. -/
theorem generatorEvaluation_generatorInclusion_map₂ {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ ((generatorInclusion B).map₂ α) = α := by
  have h := congr_arg_heq (fun F ↦ F.map₂
    ((leftAdjointDoubleCategory.generatorInclusion B).map₂ α))
    (representedMatesDoubleIso B).horizontalGeneratorPseudofunctor_hom_inv_id
  exact (congrArg (leftAdjointDoubleCategory.generatorEvaluation B).map₂ (eq_of_heq h)).trans
    (leftAdjointDoubleCategory.generatorEvaluation_generatorInclusion_map₂ B α)

/-- Insertion after evaluation fixes every right-adjoint globular square. -/
theorem generatorInclusion_generatorEvaluation_map₂
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorInclusion B).map₂ ((generatorEvaluation B).map₂ α) = α := by
  have h := leftAdjointDoubleCategory.generatorInclusion_generatorEvaluation_map₂ B
    ((representedMatesDoubleIso B).inv.horizontalGeneratorPseudofunctor.map₂ α)
  exact (congrArg (representedMatesDoubleIso B).hom.horizontalGeneratorPseudofunctor.map₂ h).trans
    (eq_of_heq (congr_arg_heq (fun F ↦ F.map₂ α)
      (representedMatesDoubleIso B).horizontalGeneratorPseudofunctor_inv_hom_id))

/-- Evaluation after insertion is the identity on the full strict 2-functor data. -/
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
    exact heq_of_eq (generatorInclusion_generatorEvaluation_map₂ B α)

/-- Taking mates followed by right-adjoint evaluation is left-adjoint evaluation,
including its action on coherence cells. -/
@[simp]
theorem mates_generatorEvaluation :
    (representedMatesDoubleIso B).hom.horizontalGeneratorPseudofunctor.comp
      (generatorEvaluation B) = leftAdjointDoubleCategory.generatorEvaluation B := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    have hi := (representedMatesDoubleIso B).horizontalGeneratorPseudofunctor_hom_inv_id
    have h := congr_arg_heq (fun F ↦ F.map₂ α) hi
    exact heq_of_eq (congrArg (leftAdjointDoubleCategory.generatorEvaluation B).map₂
      (eq_of_heq h))

/-- The underlying horizontal path functor of the represented mates isomorphism. -/
theorem representedMatesDoubleIso_hom_toStrictDoubleFunctor :
    (representedMatesDoubleIso B).hom.toStrictDoubleFunctor = (matesDoubleIso B).hom :=
    (representedMatesDoubleIso B).toStrictDoubleIso_hom.symm.trans
      (congrArg StrictDoubleIso.hom (representedMatesDoubleIso_toStrictDoubleIso B))

/-- Reducing horizontal paths in `L(B)` and evaluating into `B` equals taking mates on
horizontal globular paths followed by reducing and evaluating in `R(B)`, as an equality
of complete pseudofunctors. -/
theorem mates_horizontal_repPseudofunctor_comp_generatorEvaluation :
    (leftAdjointDoubleCategory.horizontalRepresentation B).repPseudofunctor.comp
        (leftAdjointDoubleCategory.generatorEvaluation B).toPseudofunctor =
      (matesDoubleIso B).hom.mapHorizontalBicategory.toPseudofunctor.comp
        ((horizontalRepresentation B).repPseudofunctor.comp
          (generatorEvaluation B).toPseudofunctor) := by
  have h := (representedMatesDoubleIso B).hom.horizontal.repPseudofunctor_comp_of_comp_eq
    (congrArg (·.toPseudofunctor) (mates_generatorEvaluation B))
  rw [representedMatesDoubleIso_hom_toStrictDoubleFunctor] at h
  exact h

/-- Taking mates on horizontal globular paths intertwines the recursive comparison strong
transformations `repComparisonStrongTrans` of `L(B)` and `R(B)`. -/
theorem mates_horizontal_whiskerRight_repComparisonStrongTrans_heq_whiskerLeft :
    HEq ((matesDoubleIso B).hom.mapHorizontalBicategory.toPseudofunctor.whiskerRight
          (leftAdjointDoubleCategory.horizontalRepresentation B).repComparisonStrongTrans)
      ((matesDoubleIso B).hom.mapHorizontalBicategory.toPseudofunctor.whiskerLeft
        (horizontalRepresentation B).repComparisonStrongTrans) := by
  have h := (representedMatesDoubleIso B).hom.horizontal
    |>.whiskerRight_repComparisonStrongTrans_heq_whiskerLeft
  rw [representedMatesDoubleIso_hom_toStrictDoubleFunctor] at h
  exact h

/-- Taking mates intertwines the generator-level unit adjoint equivalences
`pathBiequivalence.unitEquiv` of `L(B)` and `R(B)`. -/
theorem mates_horizontal_pathBiequivalence_unitEquiv_naturality :
    HEq (((Pseudofunctor.postcomposition
          (representedMatesDoubleIso B).hom.horizontalGeneratorPseudofunctor.toPseudofunctor
          (leftAdjointDoubleCategory.horizontalRepresentation B).GeneratorBicategory).mapEquivalence
          (leftAdjointDoubleCategory.horizontalRepresentation B).pathBiequivalence.unitEquiv))
      ((Pseudofunctor.precomposition
          (representedMatesDoubleIso B).hom.horizontalGeneratorPseudofunctor.toPseudofunctor
          (horizontalRepresentation B).GeneratorBicategory).mapEquivalence
        (horizontalRepresentation B).pathBiequivalence.unitEquiv) :=
  (representedMatesDoubleIso B).hom.horizontal.pathBiequivalence_unitEquiv_naturality

/-- Taking mates intertwines the horizontal path-level counit adjoint equivalences
`pathBiequivalence.counitEquiv` of `L(B)` and `R(B)`. -/
theorem mates_horizontal_pathBiequivalence_counitEquiv_naturality :
    HEq (((matesDoubleIso B).hom.mapHorizontalBicategory.toPseudofunctor.postcomposition
          (leftAdjointDoubleCategory B).HorizontalBicategory).mapEquivalence
          (leftAdjointDoubleCategory.horizontalRepresentation B).pathBiequivalence.counitEquiv)
      (((matesDoubleIso B).hom.mapHorizontalBicategory.toPseudofunctor.precomposition
        (rightAdjointDoubleCategory B).HorizontalBicategory).mapEquivalence
        (horizontalRepresentation B).pathBiequivalence.counitEquiv) := by
  have h := (representedMatesDoubleIso B).hom.horizontal.pathBiequivalence_counitEquiv_naturality
  rw [representedMatesDoubleIso_hom_toStrictDoubleFunctor] at h
  exact h

/-- The cell map of `generatorEvaluation` is horizontal globular evaluation on singleton
paths. -/
theorem generatorEvaluation_map₂_eq_horizontalEvaluation
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ α = (horizontalEvaluation B a.obj b.obj).map α.hom := (rfl)

/-- Evaluating a singleton horizontal globular right-adjoint cell strips the left and right
vertical unitors. -/
theorem generatorEvaluation_map₂_cell
    {a b : (horizontalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ α =
      (@CategoryTheory.Bicategory.leftUnitor B _ a.obj b.obj f).inv ≫
        (α.hom.cell : (rightAdjointDoubleCategory B).Cell
          (@Quiver.Hom.toPath B inferInstance a.obj b.obj f)
          (@Quiver.Hom.toPath B inferInstance a.obj b.obj g)
          (@Quiver.Path.nil B (adjunctionQuiver B) a.obj)
          (@Quiver.Path.nil B (adjunctionQuiver B) b.obj)) ≫
        (@CategoryTheory.Bicategory.rightUnitor B _ a.obj b.obj g).hom :=
  (generatorEvaluation_map₂_eq_horizontalEvaluation B α).trans
    ((horizontalEvaluation_map α.hom).trans (horizontalCellEquiv_apply _ _ _))

/-- Inserting an ambient 2-cell into `rightAdjointDoubleCategory` wraps it in the left and
inverse right unitors. -/
theorem generatorInclusion_map₂_cell {a b : B} {f g : a ⟶ b} (σ : f ⟶ g) :
    ((generatorInclusion B).map₂ σ).hom.cell = (λ_ f).hom ≫ σ ≫ (ρ_ g).inv :=
  (horizontalGlobular_cell (((generatorInclusion B).map₂ σ).hom :
      (⟨f.toPath⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a b) ⟶ ⟨g.toPath⟩)).trans
    (congrArg (fun τ ↦ (λ_ f).hom ≫ τ ≫ (ρ_ g).inv)
      ((generatorEvaluation_map₂_eq_horizontalEvaluation B
          ((generatorInclusion B).map₂ σ)).symm.trans
        (generatorEvaluation_generatorInclusion_map₂ B σ)))

variable {B}

/-- Evaluating the recursive horizontal representation isomorphism in `rightAdjointDoubleCategory`
gives the equality transport from the evaluated path to its representative. -/
@[simp]
theorem horizontalRepresentation_repIso_hom {a b : B} (p : Quiver.Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).hom =
      eqToHom (horizontalRepresentation_rep B p).symm := by
  have hrep : (leftAdjointDoubleCategory.horizontalRepresentation B).rep p =
      (horizontalRepresentation B).rep p :=
    (leftAdjointDoubleCategory.horizontalRepresentation_rep p).trans
      (horizontalRepresentation_rep B p).symm
  have hcell :
      (matesDoubleIso B).hom.map
          ((leftAdjointDoubleCategory.horizontalRepresentation B).repIso p).hom.cell ≍
        ((horizontalRepresentation B).repIso p).hom.cell :=
    (heq_of_eq ((mates_preservesHorizontalRepresentation B).map_repIso_hom p)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..)
  have hcongr : ∀ {f g : a ⟶ b} (_ : f = g)
      {α : (leftAdjointDoubleCategory B).Cell p f.toPath
        (@Quiver.Path.nil B (adjunctionQuiver B) a) (@Quiver.Path.nil B (adjunctionQuiver B) b)}
      {β : (rightAdjointDoubleCategory B).Cell p g.toPath
        (@Quiver.Path.nil B (adjunctionQuiver B) a) (@Quiver.Path.nil B (adjunctionQuiver B) b)},
      (matesDoubleIso B).hom.map α ≍ β →
      horizontalCellEquiv p g.toPath β ≍
        leftAdjointDoubleCategory.horizontalCellEquiv p f.toPath α := by
    rintro f _ rfl α β h
    cases eq_of_heq h
    exact heq_of_eq (horizontalCellEquiv_mates_map p f.toPath α)
  have hev :
      (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).hom ≍
        (leftAdjointDoubleCategory.horizontalEvaluation B a b).map
          ((leftAdjointDoubleCategory.horizontalRepresentation B).repIso p).hom := by
    rw [horizontalEvaluation_map,
      leftAdjointDoubleCategory.horizontalEvaluation_map_eq_horizontalCellEquiv]
    exact hcongr hrep hcell
  have heq : eqToHom (leftAdjointDoubleCategory.horizontalRepresentation_rep p).symm ≍
      eqToHom (horizontalRepresentation_rep B p).symm := by
    have aux : ∀ {x y z : a ⟶ b} (h1 : x = y) (h2 : x = z), eqToHom h1 ≍ eqToHom h2 := by
      rintro x _ _ rfl rfl; rfl
    exact aux _ _
  exact eq_of_heq (hev.trans
    ((heq_of_eq (leftAdjointDoubleCategory.horizontalRepresentation_repIso_hom p)).trans heq))

/-- Evaluating the inverse recursive horizontal comparison gives the opposite equality map. -/
@[simp]
theorem horizontalRepresentation_repIso_inv {a b : B} (p : Quiver.Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).inv =
      eqToHom (horizontalRepresentation_rep B p) := by
  have h : (horizontalEvaluation B a b).mapIso ((horizontalRepresentation B).repIso p) =
      eqToIso (horizontalRepresentation_rep B p).symm :=
    Iso.ext (horizontalRepresentation_repIso_hom p)
  exact congrArg Iso.inv h

/-- The underlying cell of the recursive horizontal representation isomorphism in
`rightAdjointDoubleCategory` is the equality transport flanked by unitors. -/
theorem horizontalRepresentation_repIso_hom_cell {a b : B} (p : Quiver.Path a b) :
    ((horizontalRepresentation B).repIso p).hom.cell =
      (λ_ p.eval).hom ≫ eqToHom (horizontalRepresentation_rep B p).symm ≫
        (ρ_ ((horizontalRepresentation B).rep p)).inv := by
  have h := horizontalGlobular_cell ((horizontalRepresentation B).repIso p).hom
  rw [horizontalRepresentation_repIso_hom] at h
  exact h

/-- The underlying cell of the inverse recursive horizontal comparison is the opposite equality
transport flanked by unitors. -/
theorem horizontalRepresentation_repIso_inv_cell {a b : B} (p : Quiver.Path a b) :
    ((horizontalRepresentation B).repIso p).inv.cell =
      (λ_ ((horizontalRepresentation B).rep p)).hom ≫ eqToHom (horizontalRepresentation_rep B p) ≫
        (ρ_ p.eval).inv := by
  have h := horizontalGlobular_cell ((horizontalRepresentation B).repIso p).inv
  rw [horizontalRepresentation_repIso_inv] at h
  exact h

/-- Horizontal singleton evaluation sends the generator left unitor of `R(B)` to the ambient
left unitor. -/
theorem horizontalEvaluation_map_leftUnitor_hom {a b : B} (f : a ⟶ b) :
    (horizontalEvaluation B a b).map
        (((rightAdjointDoubleCategory B).singletonFunctor a b).map
          (@CategoryTheory.Bicategory.leftUnitor
            (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).hom) =
      (λ_ f).hom :=
  (eq_of_heq (horizontalEvaluation_map_heq_of_mates_map_cell_heq rfl rfl
    ((representedMatesDoubleIso B).hom.horizontal.map_generator_leftUnitor_heq f))).trans
    (leftAdjointDoubleCategory.horizontalEvaluation_map_leftUnitor_hom f)

/-- Horizontal singleton evaluation sends the generator right unitor of `R(B)` to the ambient
right unitor. -/
theorem horizontalEvaluation_map_rightUnitor_hom {a b : B} (f : a ⟶ b) :
    (horizontalEvaluation B a b).map
        (((rightAdjointDoubleCategory B).singletonFunctor a b).map
          (@CategoryTheory.Bicategory.rightUnitor
            (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).hom) =
      (ρ_ f).hom :=
  (eq_of_heq (horizontalEvaluation_map_heq_of_mates_map_cell_heq rfl rfl
    ((representedMatesDoubleIso B).hom.horizontal.map_generator_rightUnitor_heq f))).trans
    (leftAdjointDoubleCategory.horizontalEvaluation_map_rightUnitor_hom f)

/-- Horizontal singleton evaluation sends the generator associator of `R(B)` to the ambient
associator. -/
theorem horizontalEvaluation_map_associator_hom {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).map
        (((rightAdjointDoubleCategory B).singletonFunctor a d).map
          (@CategoryTheory.Bicategory.associator
            (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom) =
      (α_ f g h).hom :=
  (eq_of_heq (horizontalEvaluation_map_heq_of_mates_map_cell_heq rfl rfl
    ((representedMatesDoubleIso B).hom.horizontal.map_generator_associator_heq f g h))).trans
    (leftAdjointDoubleCategory.horizontalEvaluation_map_associator_hom f g h)

/-- The horizontal left unitor cell in `R(B)` is `(λ_ f).hom` flanked by the left unitor of
`𝟙 a ≫ f` and the inverse right unitor of `f`. -/
theorem horizontalLeftUnitor_hom_cell {a b : B} (f : a ⟶ b) :
    (((rightAdjointDoubleCategory B).singletonFunctor a b).map
        (@CategoryTheory.Bicategory.leftUnitor
          (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).hom).cell =
      (λ_ (𝟙 a ≫ f)).hom ≫ (λ_ f).hom ≫ (ρ_ f).inv := by
  have h := horizontalGlobular_cell
    (((rightAdjointDoubleCategory B).singletonFunctor a b).map
      (@CategoryTheory.Bicategory.leftUnitor
        (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).hom)
  -- `singletonFunctor` and `horizontalEvaluation` have semireducible object maps.
  erw [horizontalEvaluation_map_leftUnitor_hom] at h
  exact h

/-- The horizontal right unitor cell in `R(B)` reduces to the outer left unitor of `f ≫ 𝟙 b`. -/
theorem horizontalRightUnitor_hom_cell {a b : B} (f : a ⟶ b) :
    (((rightAdjointDoubleCategory B).singletonFunctor a b).map
        (@CategoryTheory.Bicategory.rightUnitor
          (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).hom).cell =
      (λ_ (f ≫ 𝟙 b)).hom := by
  have h := horizontalGlobular_cell
    (((rightAdjointDoubleCategory B).singletonFunctor a b).map
      (@CategoryTheory.Bicategory.rightUnitor
        (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ f).hom)
  -- `singletonFunctor` and `horizontalEvaluation` have semireducible object maps.
  erw [horizontalEvaluation_map_rightUnitor_hom, Iso.hom_inv_id, Category.comp_id] at h
  exact h

/-- Right-adjoint horizontal evaluation sends `repCompIso` of arbitrary paths to
`Quiver.Path.evalComp`. -/
theorem horizontalEvaluation_repCompIso_hom {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (horizontalEvaluation B a c).map
        ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom =
      eqToHom (horizontalRepresentation_rep B (p.comp q)) ≫
        (Quiver.Path.evalComp p q).hom ≫
        eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep B p).symm
          (horizontalRepresentation_rep B q).symm) := by
  have hev := horizontalEvaluation_map_heq_of_mates_map_cell_heq
    (congrArg Quiver.Hom.toPath
      ((mates_preservesHorizontalRepresentation B).map_rep (p.comp q)))
    (congrArg Quiver.Hom.toPath (congrArg₂ (· ≫ ·)
      ((mates_preservesHorizontalRepresentation B).map_rep p)
      ((mates_preservesHorizontalRepresentation B).map_rep q)))
    (mates_map_horizontalRepresentation_repCompIso_hom_heq p q)
  exact (conj_eqToHom_iff_heq' _ (Quiver.Path.evalComp p q).hom _ _).2
    (hev.trans ((conj_eqToHom_iff_heq' _ (Quiver.Path.evalComp p q).hom _ _).1
      (leftAdjointDoubleCategory.horizontalEvaluation_repCompIso_hom p q)))

/-- Isomorphism form of `rightAdjointDoubleCategory.horizontalEvaluation_repCompIso_hom`. -/
theorem horizontalEvaluation_repCompIso {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (horizontalEvaluation B a c).mapIso
        (((rightAdjointDoubleCategory B).singletonFunctor a c).mapIso
          ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (horizontalRepresentation_rep B (p.comp q)) ≪≫
        Quiver.Path.evalComp p q ≪≫
        eqToIso (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep B p).symm
          (horizontalRepresentation_rep B q).symm) :=
  Iso.ext (horizontalEvaluation_repCompIso_hom p q)

/-- Evaluating the inverse right-adjoint horizontal `repCompIso` yields the inverse
`Quiver.Path.evalComp`. -/
theorem horizontalEvaluation_repCompIso_inv {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (horizontalEvaluation B a c).map
        ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom =
      eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep B p)
          (horizontalRepresentation_rep B q)) ≫
        (Quiver.Path.evalComp p q).inv ≫
        eqToHom (horizontalRepresentation_rep B (p.comp q)).symm := by
  have h := congrArg Iso.inv (horizontalEvaluation_repCompIso (B := B) p q)
  dsimp only [StrictDoubleCategory.singletonFunctor, inducedFunctor_obj] at h
  simpa only [Functor.mapIso_inv, CategoryTheory.inducedFunctor_map, Iso.trans_inv,
    eqToIso.inv, Category.assoc] using h

/-- The underlying cell of the forward horizontal `repCompIso` in `rightAdjointDoubleCategory`
is `Quiver.Path.evalComp.hom` flanked by the evaluation equalities and horizontal globular
unitors. -/
theorem horizontalRepresentation_repCompIso_hom_cell {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell =
      (λ_ ((horizontalRepresentation B).rep (p.comp q))).hom ≫
        (eqToHom (horizontalRepresentation_rep B (p.comp q)) ≫
          (Quiver.Path.evalComp p q).hom ≫
          eqToHom (congrArg₂ (· ≫ ·)
            (horizontalRepresentation_rep B p).symm
            (horizontalRepresentation_rep B q).symm)) ≫
        (ρ_ ((horizontalRepresentation B).rep p ≫
          (horizontalRepresentation B).rep q)).inv := by
  have h := horizontalGlobular_cell ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom
  -- Unfold singleton horizontal representatives (`Path.eval_toPath`) before rewriting evaluation.
  erw [horizontalEvaluation_repCompIso_hom] at h
  exact h

/-- The underlying cell of the inverse horizontal `repCompIso` in `rightAdjointDoubleCategory`
is `Quiver.Path.evalComp.inv` flanked by the evaluation equalities and horizontal globular
unitors. -/
theorem horizontalRepresentation_repCompIso_inv_cell {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell =
      (λ_ ((horizontalRepresentation B).rep p ≫
          (horizontalRepresentation B).rep q)).hom ≫
        (eqToHom (congrArg₂ (· ≫ ·)
            (horizontalRepresentation_rep B p)
            (horizontalRepresentation_rep B q)) ≫
          (Quiver.Path.evalComp p q).inv ≫
          eqToHom (horizontalRepresentation_rep B (p.comp q)).symm) ≫
        (ρ_ ((horizontalRepresentation B).rep (p.comp q))).inv := by
  have h := horizontalGlobular_cell ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom
  -- Unfold singleton horizontal representatives (`Path.eval_toPath`) before rewriting evaluation.
  erw [horizontalEvaluation_repCompIso_inv] at h
  exact h

end TauCeti.Bicategory.rightAdjointDoubleCategory
