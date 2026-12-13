/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Path.Functor
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.DoubleCategory.Globular.OfBicategory.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Evaluation

/-!
# Represented globular paths in a bicategory

The strict path bicategory of a bicategory has a double presentation with empty vertical
generators. Its horizontal representation chooses the original identities and composites.
The nullary and binary comparison cells are identities between equal evaluated arrows,
although their path boundaries are distinct. No vertical representation is required.

The resulting bicategory on horizontal generators recovers the original bicategory,
including its whiskering and coherence maps. Evaluation of the recursive `repIso` comparisons
is an equality transport, and evaluation of the length-three `rightReductionIso` is the
ambient associator. Generator unitors and associators evaluate to those of the original
bicategory.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.5 and comparisons 2.7, 2.9–2.10.
-/

public section

universe w v u

namespace TauCeti.Bicategory.Paths

open CategoryTheory StrictDoubleCategory Quiver
open scoped Bicategory

variable (B : Type u) [bicB : Bicategory.{w, v} B]

-- Remove the object wrapper only inside the double presentation. All operations and laws
-- are those of the existing strict path bicategory, on precisely the same path types.
private abbrev unwrapped : Bicategory.{w, max u v} B where
  toCategoryStruct := (pathCategory B (inferInstance : Quiver B)).toCategoryStruct
  homCategory a b := Paths.homCategory (⟨a⟩ : Paths B) ⟨b⟩
  whiskerLeft {a b c} := @Bicategory.whiskerLeft (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩
  whiskerRight {a b c} := @Bicategory.whiskerRight (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩
  associator {a b c d} := @Bicategory.associator (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
  leftUnitor {a b} := @Bicategory.leftUnitor (Paths B) _ ⟨a⟩ ⟨b⟩
  rightUnitor {a b} := @Bicategory.rightUnitor (Paths B) _ ⟨a⟩ ⟨b⟩
  whiskerLeft_id {a b c} := @Bicategory.whiskerLeft_id (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩
  whiskerLeft_comp {a b c} := @Bicategory.whiskerLeft_comp (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩
  id_whiskerLeft {a b} := @Bicategory.id_whiskerLeft (Paths B) _ ⟨a⟩ ⟨b⟩
  comp_whiskerLeft {a b c d} := @Bicategory.comp_whiskerLeft (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
  id_whiskerRight {a b c} := @Bicategory.id_whiskerRight (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩
  comp_whiskerRight {a b c} := @Bicategory.comp_whiskerRight (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩
  whiskerRight_id {a b} := @Bicategory.whiskerRight_id (Paths B) _ ⟨a⟩ ⟨b⟩
  whiskerRight_comp {a b c d} := @Bicategory.whiskerRight_comp (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
  whisker_assoc {a b c d} := @Bicategory.whisker_assoc (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
  whisker_exchange {a b c} := @Bicategory.whisker_exchange (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩
  pentagon {a b c d e} := @Bicategory.pentagon (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩
  triangle {a b c} := @Bicategory.triangle (Paths B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩

private theorem unwrappedStrict : @Bicategory.Strict B (@unwrapped.{w, v, u} B bicB) := by
  refine @Bicategory.Strict.mk B (@unwrapped.{w, v, u} B bicB) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun {a b} ↦ @Bicategory.Strict.id_comp (Paths B) _ _ ⟨a⟩ ⟨b⟩
  · exact fun {a b} ↦ @Bicategory.Strict.comp_id (Paths B) _ _ ⟨a⟩ ⟨b⟩
  · exact fun {a b c d} ↦ @Bicategory.Strict.assoc (Paths B) _ _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
  · exact fun _ ↦ rfl
  · exact fun _ ↦ rfl
  · exact fun _ _ _ ↦ rfl

/-- The implicit double presentation of paths in `B`, with empty vertical generators.
Its horizontal boundaries are paths of the original 1-cells of `B`. -/
def implicitDoubleCategory :
    ImplicitDoubleCategory.{w} B (inferInstance : Quiver B) (GlobularDouble.emptyQuiver B) := by
  letI := @unwrapped.{w, v, u} B bicB
  letI := @unwrappedStrict.{w, v, u} B bicB
  exact GlobularDouble.doubleCategory B

/-- On a nonempty bicategory, the empty-vertical globular path double presentation admits
no two-directional `Representation`, because it has no vertical generators at all. -/
theorem isEmpty_representation [Nonempty B] :
    IsEmpty (implicitDoubleCategory B).Representation := by
  obtain ⟨a⟩ := ‹Nonempty B›
  let _inst : IsEmpty (@Quiver.Hom B (GlobularDouble.emptyQuiver B) a a) := ⟨fun h ↦ by cases h⟩
  exact (implicitDoubleCategory B).isEmpty_representation_of_isEmpty_vertical_hom
    (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) a)

variable {B} {a b c : B}

/-- A globular path cell is exactly a 2-cell between the evaluated paths in `B`. -/
def pathCellEquiv (p q : Quiver.Path a b) :
    (implicitDoubleCategory B).Cell p q
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) a)
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) b) ≃ (p.eval ⟶ q.eval) := by
  letI := @unwrapped.{w, v, u} B bicB
  letI := @unwrappedStrict.{w, v, u} B bicB
  exact GlobularDouble.cellEquiv B p q

@[simp]
theorem pathCellEquiv_vId (p : Quiver.Path a b) :
    pathCellEquiv p p ((implicitDoubleCategory B).vId p) = 𝟙 p.eval := by
  exact @GlobularDouble.cellEquiv_vId B (@unwrapped B bicB) (unwrappedStrict B) a b p

theorem pathCellEquiv_hId (a : B) :
    pathCellEquiv (.nil : Quiver.Path a a) .nil
      ((implicitDoubleCategory B).hId
        (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) a)) = 𝟙 (𝟙 a) := by
  exact @GlobularDouble.cellEquiv_hId B (@unwrapped B bicB) (unwrappedStrict B) a

@[simp]
theorem pathCellEquiv_vComp {p q r : Quiver.Path a b}
    (α : (implicitDoubleCategory B).Cell p q
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) a)
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) b))
    (β : (implicitDoubleCategory B).Cell q r
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) a)
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) b)) :
    pathCellEquiv p r ((implicitDoubleCategory B).vComp α β) =
      pathCellEquiv p q α ≫ pathCellEquiv q r β := by
  exact @GlobularDouble.cellEquiv_vComp B (@unwrapped B bicB) (unwrappedStrict B) a b p q r α β

/-- Horizontal pasting uses the evaluation comparisons in the strict path bicategory. -/
@[simp]
theorem pathCellEquiv_hComp {p p' : Quiver.Path a b} {q q' : Quiver.Path b c}
    (α : (implicitDoubleCategory B).Cell p p'
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) a)
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) b))
    (β : (implicitDoubleCategory B).Cell q q'
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) b)
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) c)) :
    pathCellEquiv (p.comp q) (p'.comp q') ((implicitDoubleCategory B).hComp α β) =
      Quiver.Path.whiskerRightEval (pathCellEquiv p p' α) q ≫
        Quiver.Path.whiskerLeftEval p' (pathCellEquiv q q' β) := by
  exact @GlobularDouble.cellEquiv_hComp B (@unwrapped B bicB) (unwrappedStrict B)
    a b c p p' q q' α β

variable (B) in
/-- Evaluate horizontal globular paths and their cells in the original bicategory. -/
-- The object map occurs in the types of its mapped cells and comparison isomorphisms.
@[expose]
def horizontalEvaluation (a b : B) :
    (implicitDoubleCategory B).HorizontalGlobular a b ⥤ (a ⟶ b) where
  obj p := p.edge.eval
  map α := pathCellEquiv _ _ α.cell
  map_id p := pathCellEquiv_vId p.edge
  map_comp α β := by
    rw [HorizontalGlobular.comp_cell]
    exact pathCellEquiv_vComp α.cell β.cell

@[simp]
theorem horizontalEvaluation_obj (p : (implicitDoubleCategory B).HorizontalGlobular a b) :
    (horizontalEvaluation B a b).obj p = p.edge.eval := (rfl)

@[simp]
theorem horizontalEvaluation_map {p q : (implicitDoubleCategory B).HorizontalGlobular a b}
    (α : p ⟶ q) :
    (horizontalEvaluation B a b).map α = pathCellEquiv p.edge q.edge α.cell := (rfl)

variable (B) in
/-- Evaluation retains every genuine 2-cell of `B`, and is fully faithful. -/
def fullyFaithfulHorizontalEvaluation (a b : B) :
    (horizontalEvaluation B a b).FullyFaithful where
  preimage α := ⟨(pathCellEquiv _ _).symm α⟩
  map_preimage α := (pathCellEquiv _ _).apply_symm_apply α
  preimage_map α := HorizontalGlobular.hom_ext ((pathCellEquiv _ _).symm_apply_apply α.cell)

instance : (horizontalEvaluation B a b).Full :=
  (fullyFaithfulHorizontalEvaluation B a b).full

instance : (horizontalEvaluation B a b).Faithful :=
  (fullyFaithfulHorizontalEvaluation B a b).faithful

variable (B) in
/-- Forget the double presentation, retaining the original strict path 2-category.
The body is exposed because its object and arrow maps index mapped 2-cells. -/
@[expose]
def pathEvaluation : StrictPseudofunctor
    (implicitDoubleCategory B).HorizontalBicategory (Paths B) :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨a.obj⟩
    map p := p.edge
    map₂ α := pathCellEquiv _ _ α.cell
    map₂_id p := pathCellEquiv_vId p.edge
    map₂_comp α β := by
      rw [HorizontalGlobular.comp_cell]
      exact pathCellEquiv_vComp α.cell β.cell
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left p _ _ α := by
      rw [HorizontalBicategory.whiskerLeft_cell]
      erw [pathCellEquiv_hComp, pathCellEquiv_vId]
      simp only [Quiver.Path.id_whiskerRightEval, Category.id_comp,
        eqToHom_refl, Category.comp_id]
      -- The target whiskering is the existing path whiskering, with the same endpoints.
      rfl
    map₂_whisker_right α q := by
      rw [HorizontalBicategory.whiskerRight_cell]
      erw [pathCellEquiv_hComp, pathCellEquiv_vId]
      simp only [Quiver.Path.whiskerLeftEval_id, Category.comp_id,
        eqToHom_refl, Category.id_comp]
      -- The target whiskering is the existing path whiskering, with the same endpoints.
      rfl }

@[simp]
theorem pathEvaluation_obj (x : (implicitDoubleCategory B).HorizontalBicategory) :
    (pathEvaluation B).obj x = ⟨x.obj⟩ := (rfl)

@[simp]
theorem pathEvaluation_map {x y : (implicitDoubleCategory B).HorizontalBicategory}
    (p : x ⟶ y) : (pathEvaluation B).map p = p.edge := (rfl)

@[simp]
theorem pathEvaluation_map₂ {x y : (implicitDoubleCategory B).HorizontalBicategory}
    {p q : x ⟶ y} (α : p ⟶ q) :
    (pathEvaluation B).map₂ α = pathCellEquiv p.edge q.edge α.cell := (rfl)

@[simp]
theorem pathEvaluation_mapId_hom (x : (implicitDoubleCategory B).HorizontalBicategory) :
    ((pathEvaluation B).mapId x).hom = 𝟙 (𝟙 x.obj) := by
  rw [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.hom]
  exact eqToHom_refl _ _

@[simp]
theorem pathEvaluation_mapComp_hom {x y z : (implicitDoubleCategory B).HorizontalBicategory}
    (p : x ⟶ y) (q : y ⟶ z) :
    ((pathEvaluation B).mapComp p q).hom = 𝟙 (p.edge.comp q.edge).eval := by
  rw [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom]
  exact eqToHom_refl _ _

variable (B) in
/-- Path evaluation is fully faithful on 2-cells, with the same preimages as horizontal
 evaluation in the original bicategory. -/
def fullyFaithfulPathEvaluation (a b : (implicitDoubleCategory B).HorizontalBicategory) :
    ((pathEvaluation B).mapFunctor a b).FullyFaithful where
  preimage α := (fullyFaithfulHorizontalEvaluation B a.obj b.obj).preimage α
  map_preimage α := (fullyFaithfulHorizontalEvaluation B a.obj b.obj).map_preimage α
  preimage_map α := (fullyFaithfulHorizontalEvaluation B a.obj b.obj).preimage_map α

/-- Conjugating a horizontal globular path cell by equality morphisms conjugates its evaluated
2-cell by the induced equality morphisms. -/
theorem pathCellEquiv_eqToHom_comp_eqToHom
    {a b : (implicitDoubleCategory B).HorizontalBicategory}
    {p₁ p₂ q₁ q₂ : a ⟶ b} (hp : p₂ = p₁) (hq : q₁ = q₂) (α : p₁ ⟶ q₁) :
    pathCellEquiv p₂.edge q₂.edge (eqToHom hp ≫ α ≫ eqToHom hq).cell =
      (eqToHom (congrArg (fun p : a ⟶ b ↦ p.edge.eval) hp) :
          p₂.edge.eval ⟶ p₁.edge.eval) ≫
        pathCellEquiv p₁.edge q₁.edge α.cell ≫
          (eqToHom (congrArg (fun q : a ⟶ b ↦ q.edge.eval) hq) :
            q₁.edge.eval ⟶ q₂.edge.eval) := by
  subst hp hq
  simp

variable (B) in
/-- Heterogeneously equal evaluated path cells determine heterogeneously equal horizontal
globular morphisms when their path boundaries agree. -/
theorem hom_heq_of_pathCellEquiv_heq
    {a b : (implicitDoubleCategory B).HorizontalBicategory}
    {p₁ p₂ q₁ q₂ : a ⟶ b} (hp : p₁ = p₂) (hq : q₁ = q₂)
    {α : p₁ ⟶ q₁} {β : p₂ ⟶ q₂}
    (h : HEq (pathCellEquiv p₁.edge q₁.edge α.cell)
      (pathCellEquiv p₂.edge q₂.edge β.cell)) :
    HEq α β := by
  subst hp hq
  exact heq_of_eq (HorizontalGlobular.hom_ext ((pathCellEquiv _ _).injective (eq_of_heq h)))

variable (B) in
/-- Evaluation preserves heterogeneous equality of path cells with equal path boundaries. -/
theorem pathCellEquiv_heq {a b : B}
    {p₁ p₂ q₁ q₂ : Quiver.Path a b} (hp : p₁ = p₂) (hq : q₁ = q₂)
    {α : (implicitDoubleCategory B).Cell p₁ q₁
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) a)
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) b)}
    {β : (implicitDoubleCategory B).Cell p₂ q₂
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) a)
      (@Quiver.Path.nil B (GlobularDouble.emptyQuiver B) b)}
    (h : HEq α β) :
    HEq (pathCellEquiv p₁ q₁ α) (pathCellEquiv p₂ q₂ β) := by
  subst hp hq
  cases h
  rfl

/-- Left whiskering in the globular path 2-category evaluates to `Quiver.Path.whiskerLeftEval`. -/
theorem pathCellEquiv_whiskerLeft
    {a b c : (implicitDoubleCategory B).HorizontalBicategory}
    (p : a ⟶ b) {q q' : b ⟶ c} (α : q ⟶ q') :
    pathCellEquiv (p ≫ q).edge (p ≫ q').edge (p ◁ α).cell =
      Quiver.Path.whiskerLeftEval p.edge (pathCellEquiv q.edge q'.edge α.cell) := by
  have h := (pathEvaluation B).map₂_whisker_left p α
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at h
  have h' := (conj_eqToHom_iff_heq' ..).mp h
  dsimp only [pathEvaluation_map₂, pathEvaluation_map, Paths.whiskerLeft_def] at h'
  exact eq_of_heq h'

/-- Right whiskering in the globular path 2-category evaluates to `Quiver.Path.whiskerRightEval`. -/
theorem pathCellEquiv_whiskerRight
    {a b c : (implicitDoubleCategory B).HorizontalBicategory}
    {p p' : a ⟶ b} (α : p ⟶ p') (q : b ⟶ c) :
    pathCellEquiv (p ≫ q).edge (p' ≫ q).edge (α ▷ q).cell =
      Quiver.Path.whiskerRightEval (pathCellEquiv p.edge p'.edge α.cell) q.edge := by
  have h := (pathEvaluation B).map₂_whisker_right α q
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at h
  have h' := (conj_eqToHom_iff_heq' ..).mp h
  dsimp only [pathEvaluation_map₂, pathEvaluation_map, Paths.whiskerRight_def] at h'
  exact eq_of_heq h'

variable (B) in
/-- Original identities and composition represent horizontal paths. The comparison cells
are the identity 2-cells of their evaluations, with different path boundaries. -/
-- Chosen generators occur in the boundary types of the comparison cells.
@[expose]
def horizontalRepresentation : (implicitDoubleCategory B).HorizontalRepresentation where
  unit a := 𝟙 a
  mul f g := f ≫ g
  unitIso a := (fullyFaithfulHorizontalEvaluation B a a).preimageIso (Iso.refl (𝟙 a))
  mulIso {a _ c} f g :=
    (fullyFaithfulHorizontalEvaluation B a c).preimageIso (Iso.refl (f ≫ g))

@[simp]
theorem horizontalRepresentation_unit (a : B) :
    (horizontalRepresentation B).unit a = 𝟙 a := (rfl)

@[simp]
theorem horizontalRepresentation_mul (f : a ⟶ b) (g : b ⟶ c) :
    (horizontalRepresentation B).mul f g = f ≫ g := (rfl)

/-- The empty path and the singleton identity are compared by the identity 2-cell of `B`. -/
theorem horizontalRepresentation_unitIso_hom (a : B) :
    (horizontalEvaluation B a a).map ((horizontalRepresentation B).unitIso a).hom =
      𝟙 (𝟙 a) := by
  dsimp only [horizontalRepresentation, Functor.FullyFaithful.preimageIso]
  exact (fullyFaithfulHorizontalEvaluation B a a).map_preimage _

theorem horizontalRepresentation_unitIso_inv (a : B) :
    (horizontalEvaluation B a a).map ((horizontalRepresentation B).unitIso a).inv =
      𝟙 (𝟙 a) := by
  dsimp only [horizontalRepresentation, Functor.FullyFaithful.preimageIso]
  exact (fullyFaithfulHorizontalEvaluation B a a).map_preimage _

/-- The binary representation comparison evaluates to the identity on the composite. -/
theorem horizontalRepresentation_mulIso_hom (f : a ⟶ b) (g : b ⟶ c) :
    (horizontalEvaluation B a c).map ((horizontalRepresentation B).mulIso f g).hom =
      𝟙 (f ≫ g) := by
  dsimp only [horizontalRepresentation, Functor.FullyFaithful.preimageIso]
  exact (fullyFaithfulHorizontalEvaluation B a c).map_preimage _

theorem horizontalRepresentation_mulIso_inv (f : a ⟶ b) (g : b ⟶ c) :
    (horizontalEvaluation B a c).map ((horizontalRepresentation B).mulIso f g).inv =
      𝟙 (f ≫ g) := by
  dsimp only [horizontalRepresentation, Functor.FullyFaithful.preimageIso]
  exact (fullyFaithfulHorizontalEvaluation B a c).map_preimage _

/-- The recursively chosen representative of a path is its left-associated evaluation. -/
@[simp]
theorem horizontalRepresentation_rep (p : Quiver.Path a b) :
    (horizontalRepresentation B).rep p = p.eval :=
  (horizontalRepresentation B).rep_eq_eval (fun _ ↦ rfl) (fun _ _ ↦ rfl) p

/-! ### Recursive path representation and length-three reduction evaluation -/

variable (B) in
/-- Horizontal evaluation preserves path pasting and the chosen representation comparisons. -/
@[expose]
def horizontalPathEvaluation : (horizontalRepresentation B).PathEvaluation where
  unit_eq _ := rfl
  mul_eq _ _ := rfl
  map {a b} {_ _} α := (horizontalEvaluation B a b).map α
  map_id p := (horizontalEvaluation B _ _).map_id p
  map_comp α β := (horizontalEvaluation B _ _).map_comp α β
  map_whiskerLeft {_ _ _} p {_ _} α := pathCellEquiv_whiskerLeft ⟨p⟩ α
  map_whiskerRight {_ _ _} {_ _} α r := pathCellEquiv_whiskerRight α ⟨r⟩
  map_unitIso_hom a := horizontalRepresentation_unitIso_hom a
  map_mulIso_hom f g := horizontalRepresentation_mulIso_hom f g

/-- Evaluating right whiskering of a horizontal globular cell between nonempty paths by a
singleton path simply whiskers the evaluated 2-cell on the right by that arrow. -/
@[simp]
theorem horizontalEvaluation_hWhiskerRight_toPath {a b c b' d : B} {p : Path a b} {g : b ⟶ c}
    {q : Path a b'} {h : b' ⟶ c}
    (α : (⟨p.cons g⟩ : (implicitDoubleCategory B).HorizontalGlobular a c) ⟶ ⟨q.cons h⟩)
    (f : c ⟶ d) :
    (horizontalEvaluation B a d).map
        (((implicitDoubleCategory B).hWhiskerRight f.toPath).map α) =
      (horizontalEvaluation B a c).map α ▷ f :=
  (horizontalPathEvaluation B).map_whiskerRight_toPath α f

/-- Evaluating the recursive horizontal representation isomorphism gives the equality
isomorphism identifying the evaluated path with its representative. -/
theorem horizontalRepresentation_repIso_hom {a b : B} (p : Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).hom =
      eqToHom (horizontalRepresentation_rep p).symm :=
  (horizontalPathEvaluation B).map_repIso_hom p

/-- Evaluating the inverse recursive horizontal comparison gives the opposite equality map. -/
theorem horizontalRepresentation_repIso_inv {a b : B} (p : Path a b) :
    (horizontalEvaluation B a b).map ((horizontalRepresentation B).repIso p).inv =
      eqToHom (horizontalRepresentation_rep p) :=
  (horizontalPathEvaluation B).map_repIso_inv p

/-- Evaluating the right-associated reduction of a length-three horizontal path gives the
ambient associator. -/
@[simp]
theorem horizontalEvaluation_rightReductionIso {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).mapIso
        ((horizontalRepresentation B).rightReductionIso f g h) =
      α_ f g h := by
  have he := (horizontalPathEvaluation B).map_rightReductionIso f g h
  -- Chosen composites are ambient composites, so the final equality is reflexive.
  change (horizontalEvaluation B a d).mapIso
    ((horizontalRepresentation B).rightReductionIso f g h) = (α_ f g h) ≪≫ Iso.refl _ at he
  simpa only [Iso.trans_refl] using he

variable (B)

private abbrev generatorEvaluationAux :
    (horizontalRepresentation B).GeneratorBicategory ⥤ᵖ B :=
  ((horizontalRepresentation B).singletonPseudofunctor.comp
    (pathEvaluation B).toPseudofunctor).comp (evaluation B)

private theorem generatorEvaluationAux_mapId
    (a : (horizontalRepresentation B).GeneratorBicategory) :
    (generatorEvaluationAux B).mapId a = Iso.refl (𝟙 a.obj) := by
  apply Iso.ext
  -- Both intervening constraints are identities; the remaining map evaluates the comparison.
  change ((horizontalEvaluation B a.obj a.obj).map
    ((horizontalRepresentation B).unitIso a.obj).inv ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  rw [horizontalRepresentation_unitIso_inv]
  dsimp only [horizontalEvaluation]
  -- Reduce the chosen unit and evaluated empty path to the same original identity arrow.
  change (𝟙 (𝟙 a.obj) ≫ 𝟙 (𝟙 a.obj)) ≫ 𝟙 (𝟙 a.obj) = 𝟙 (𝟙 a.obj)
  simp only [Category.id_comp]

private theorem generatorEvaluationAux_mapComp
    {a b c : (horizontalRepresentation B).GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    (generatorEvaluationAux B).mapComp f g = Iso.refl (f ≫ g : a.obj ⟶ c.obj) := by
  apply Iso.ext
  -- The double-to-path constraint is an identity; the last constraint splits two singletons.
  change ((horizontalEvaluation B a.obj c.obj).map
    ((horizontalRepresentation B).mulIso f g).inv ≫ 𝟙 _) ≫
      (@Quiver.Path.evalComp B bicB a.obj b.obj
        (@Quiver.Hom.toPath B bicB.toCategoryStruct.toQuiver a.obj b.obj f) c.obj
        (@Quiver.Hom.toPath B bicB.toCategoryStruct.toQuiver b.obj c.obj g)).hom = 𝟙 _
  rw [horizontalRepresentation_mulIso_inv]
  dsimp only [horizontalEvaluation]
  erw [Quiver.Path.evalComp_toPath]
  dsimp only [edgeComp, pathCategory, Quiver.Hom.toPath]
  erw [Quiver.Path.evalCons_cons]
  -- Both singleton evaluations and the binary evaluation comparison now compute.
  change (𝟙 (f ≫ g : a.obj ⟶ c.obj) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  simp only [Category.id_comp]

/-- Evaluate the bicategory recovered from the canonical horizontal representation in `B`.
This strictly preserves identities and composition, including their comparison 2-cells.
Its body is exposed because the object and arrow maps occur in mapped-cell types. -/
@[expose]
def generatorEvaluation : StrictPseudofunctor
    (horizontalRepresentation B).GeneratorBicategory B where
  __ := ((horizontalRepresentation B).singletonPseudofunctor.comp
    (pathEvaluation B).toPseudofunctor).comp (evaluation B)
  map_id _ := rfl
  map_comp _ _ := rfl
  mapId_eq_eqToIso a := by exact generatorEvaluationAux_mapId B a
  mapComp_eq_eqToIso f g := by exact generatorEvaluationAux_mapComp B f g

variable {B} {x y z : (horizontalRepresentation B).GeneratorBicategory}

@[simp]
theorem generatorEvaluation_obj (x : (horizontalRepresentation B).GeneratorBicategory) :
    (generatorEvaluation B).obj x = x.obj := (rfl)

/-- Evaluation recovers each original generating arrow. -/
@[simp]
theorem generatorEvaluation_map (f : x ⟶ y) :
    (generatorEvaluation B).map f = (f : x.obj ⟶ y.obj) := (rfl)

/-- Evaluation retains the original 2-cell between singleton boundaries. -/
@[simp]
theorem generatorEvaluation_map₂ {f g : x ⟶ y} (α : f ⟶ g) :
    (generatorEvaluation B).map₂ α =
      pathCellEquiv (B := B)
        (@Quiver.Hom.toPath B bicB.toCategoryStruct.toQuiver x.obj y.obj f)
        (@Quiver.Hom.toPath B bicB.toCategoryStruct.toQuiver x.obj y.obj g) α.hom.cell := (rfl)

@[simp]
theorem generatorEvaluation_mapId (x : (horizontalRepresentation B).GeneratorBicategory) :
    (generatorEvaluation B).mapId x = Iso.refl (𝟙 x.obj) :=
  generatorEvaluationAux_mapId B x

@[simp]
theorem generatorEvaluation_mapComp (f : x ⟶ y) (g : y ⟶ z) :
    (generatorEvaluation B).mapComp f g = Iso.refl (f ≫ g : x.obj ⟶ z.obj) :=
  generatorEvaluationAux_mapComp B f g

variable (B) in
/-- Evaluation on represented generators gives a bijection on all 2-cells. -/
def fullyFaithfulGeneratorEvaluation (x y : (horizontalRepresentation B).GeneratorBicategory) :
    ((generatorEvaluation B).mapFunctor x y).FullyFaithful where
  preimage α := InducedCategory.homMk ⟨(pathCellEquiv _ _).symm α⟩
  map_preimage α := (pathCellEquiv _ _).apply_symm_apply α
  preimage_map α := by
    apply InducedCategory.hom_ext
    exact HorizontalGlobular.hom_ext ((pathCellEquiv _ _).symm_apply_apply α.hom.cell)

instance : ((generatorEvaluation B).mapFunctor x y).Full :=
  (fullyFaithfulGeneratorEvaluation B x y).full

instance : ((generatorEvaluation B).mapFunctor x y).Faithful :=
  (fullyFaithfulGeneratorEvaluation B x y).faithful

/-- Horizontal singleton evaluation sends the generator left unitor to the ambient left
unitor. -/
theorem horizontalEvaluation_map_leftUnitor_hom {a b : B} (f : a ⟶ b) :
    (horizontalEvaluation B a b).map
        (@CategoryTheory.Bicategory.leftUnitor (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ f).hom.hom = (λ_ f).hom :=
  eq_of_heq ((generatorEvaluation B).map₂_leftUnitor_hom_heq f)

/-- Horizontal singleton evaluation sends the generator right unitor to the ambient right
unitor. -/
theorem horizontalEvaluation_map_rightUnitor_hom {a b : B} (f : a ⟶ b) :
    (horizontalEvaluation B a b).map
        (@CategoryTheory.Bicategory.rightUnitor (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ f).hom.hom = (ρ_ f).hom :=
  eq_of_heq ((generatorEvaluation B).map₂_rightUnitor_hom_heq f)

/-- Horizontal singleton evaluation sends the generator associator to the ambient
associator. -/
theorem horizontalEvaluation_map_associator_hom {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).map
        (@CategoryTheory.Bicategory.associator (horizontalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom.hom = (α_ f g h).hom :=
  eq_of_heq ((generatorEvaluation B).map₂_associator_hom_heq f g h)

/-- Evaluating the comparison between the two binary reductions of `[f, g, h]` in the path
presentation of an arbitrary bicategory `B` recovers the ambient associator `α_ f g h`. -/
theorem horizontalEvaluation_repIso_triple_symm_trans_rightReductionIso {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).mapIso
        (((horizontalRepresentation B).repIso (((f.toPath).cons g).cons h)).symm ≪≫
          (horizontalRepresentation B).rightReductionIso f g h) =
      α_ f g h := by
  rw [HorizontalRepresentation.repIso_triple_symm_trans_rightReductionIso]
  apply Iso.ext
  exact horizontalEvaluation_map_associator_hom f g h

/-- Evaluating the inverse left-unit reduction of `[f]` recovers the ambient left unitor
`λ_ f`. -/
theorem horizontalEvaluation_hWhiskerRight_unitIso_trans_mulIso_symm {a b : B} (f : a ⟶ b) :
    (horizontalEvaluation B a b).mapIso
        ((((implicitDoubleCategory B).hWhiskerRight f.toPath).mapIso
            ((horizontalRepresentation B).unitIso a) ≪≫
          (horizontalRepresentation B).mulIso ((horizontalRepresentation B).unit a) f).symm) =
      λ_ f := by
  rw [HorizontalRepresentation.hWhiskerRight_unitIso_trans_mulIso_symm]
  apply Iso.ext
  exact horizontalEvaluation_map_leftUnitor_hom f

/-- Evaluating the inverse right-unit reduction of `[f]` recovers the ambient right unitor
`ρ_ f`. -/
theorem horizontalEvaluation_hWhiskerLeft_unitIso_trans_mulIso_symm {a b : B} (f : a ⟶ b) :
    (horizontalEvaluation B a b).mapIso
        ((((implicitDoubleCategory B).hWhiskerLeft f.toPath).mapIso
            ((horizontalRepresentation B).unitIso b) ≪≫
          (horizontalRepresentation B).mulIso f ((horizontalRepresentation B).unit b)).symm) =
      ρ_ f := by
  rw [HorizontalRepresentation.hWhiskerLeft_unitIso_trans_mulIso_symm]
  apply Iso.ext
  exact horizontalEvaluation_map_rightUnitor_hom f

variable (B) in
/-- The recovered generator hom-category is equivalent to the original one, with an explicit
inverse on arrows and cells. The equivalence uses the strict evaluation pseudofunctor. -/
def generatorHomEquivalence (x y : (horizontalRepresentation B).GeneratorBicategory) :
    (x ⟶ y) ≌ (x.obj ⟶ y.obj) where
  functor := (generatorEvaluation B).mapFunctor x y
  inverse := {
    obj f := f
    map {f g} α := (fullyFaithfulGeneratorEvaluation B x y).preimage (X := f) (Y := g) α
    map_id f := (fullyFaithfulGeneratorEvaluation B x y).preimage_id (X := f)
    map_comp {f g h} α β :=
      (fullyFaithfulGeneratorEvaluation B x y).preimage_comp (X := f) (Y := g) (Z := h) α β }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro f g α
    -- Compute the identity comparison and the inverse functor's cell map.
    change α ≫ 𝟙 _ = 𝟙 _ ≫ (fullyFaithfulGeneratorEvaluation B x y).preimage
      (((generatorEvaluation B).mapFunctor x y).map α)
    rw [Functor.FullyFaithful.preimage_map]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro f g α
    -- Compute the identity comparison and the inverse functor's cell map.
    change ((generatorEvaluation B).mapFunctor x y).map
      ((fullyFaithfulGeneratorEvaluation B x y).preimage (X := f) (Y := g) α) ≫ 𝟙 _ = 𝟙 _ ≫ α
    erw [Functor.FullyFaithful.map_preimage]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp f := by
    -- The two comparison components are identity morphisms.
    change ((generatorEvaluation B).mapFunctor x y).map (𝟙 f) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _

@[simp]
theorem generatorHomEquivalence_functor :
    (generatorHomEquivalence B x y).functor = (generatorEvaluation B).mapFunctor x y := (rfl)

@[simp]
theorem generatorHomEquivalence_inverse_obj (f : x.obj ⟶ y.obj) :
    (generatorHomEquivalence B x y).inverse.obj f = (f : x ⟶ y) := (rfl)

/-- The recovered bicategory is locally equivalent to `B` through strict evaluation. -/
instance : ((generatorEvaluation B).mapFunctor x y).IsEquivalence := by
  rw [← generatorHomEquivalence_functor]
  exact (generatorHomEquivalence B x y).isEquivalence_functor

end TauCeti.Bicategory.Paths
