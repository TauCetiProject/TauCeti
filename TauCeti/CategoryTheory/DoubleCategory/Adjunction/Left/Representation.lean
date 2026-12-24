/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Basic
public import TauCeti.CategoryTheory.Bicategory.Path.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Evaluation

/-!
# Horizontal representations of left-adjoint squares

Horizontal globular left-adjoint squares have empty vertical paths. Removing their identity
boundaries and evaluating paths identifies them with the genuine 2-cells of the original
bicategory. This evaluation is fully faithful, so identities and binary composites in the
original bicategory supply the chosen horizontal representation comparisons.

The empty path and the singleton identity remain different paths. Their comparison, and
the comparison of a binary path with its composite singleton, evaluate to identity 2-cells,
and their underlying globular cells are given explicitly by unitors.
No strictness of the original bicategory is required.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
-/

public section

universe w v u

namespace TauCeti.Bicategory.leftAdjointDoubleCategory

open CategoryTheory StrictDoubleCategory
open scoped Bicategory

variable (B : Type u) [Bicategory.{w, v} B]

private def fullyFaithfulProjection (a b : B) :
    ((leftAdjointDoubleProjection B).horizontalGlobularFunctor a b).FullyFaithful where
  preimage α := ⟨α.cell⟩
  map_preimage _ := HorizontalGlobular.hom_ext rfl
  preimage_map _ := HorizontalGlobular.hom_ext rfl

/-- Evaluate a horizontal globular left-adjoint square as a 2-cell between evaluated paths.
The object map is exposed because it indexes the mapped 2-cells. -/
@[expose]
def horizontalEvaluation (a b : B) :
    (leftAdjointDoubleCategory B).HorizontalGlobular a b ⥤ (a ⟶ b) :=
  (leftAdjointDoubleProjection B).horizontalGlobularFunctor a b ⋙
    quintet.horizontalEvaluation (B := Paths B) ⟨a⟩ ⟨b⟩ ⋙
      (Paths.evaluation B).mapFunctor ⟨a⟩ ⟨b⟩

variable {B} {a b c : B}

@[simp]
theorem horizontalEvaluation_obj (p : (leftAdjointDoubleCategory B).HorizontalGlobular a b) :
    (horizontalEvaluation B a b).obj p = p.edge.eval := (rfl)

/-- Evaluate the projected globular square after removing its identity boundaries in the
strict path bicategory. -/
theorem horizontalEvaluation_map
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b} (α : p ⟶ q) :
    (horizontalEvaluation B a b).map α =
      (Paths.evaluation B).map₂
        (quintet.horizontalCellEquiv
          (((leftAdjointDoubleProjection B).horizontalGlobularFunctor a b).obj p)
          (((leftAdjointDoubleProjection B).horizontalGlobularFunctor a b).obj q)
          (((leftAdjointDoubleProjection B).horizontalGlobularFunctor a b).map α)) := (rfl)

variable (B) in
/-- Horizontal globular evaluation retains all original 2-cells, with an explicit inverse. -/
def fullyFaithfulHorizontalEvaluation (a b : B) :
    (horizontalEvaluation B a b).FullyFaithful :=
  (fullyFaithfulProjection B a b).comp
    ((quintet.fullyFaithfulHorizontalEvaluation (B := Paths B) ⟨a⟩ ⟨b⟩).comp
      (Paths.homEquivalence (B := B) ⟨a⟩ ⟨b⟩).fullyFaithfulFunctor)

instance : (horizontalEvaluation B a b).Full :=
  (fullyFaithfulHorizontalEvaluation B a b).full

instance : (horizontalEvaluation B a b).Faithful :=
  (fullyFaithfulHorizontalEvaluation B a b).faithful

variable (B) in
/-- Choose horizontal identities and composites from the original bicategory. Their
globular comparison isomorphisms evaluate to identity 2-cells, despite distinct paths.
The chosen generators are exposed because they occur in comparison boundary types. -/
@[expose]
def horizontalRepresentation : (leftAdjointDoubleCategory B).HorizontalRepresentation where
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

/-- The chosen nullary comparison evaluates to the identity of the original unit arrow. -/
@[simp]
theorem horizontalRepresentation_unitIso_hom (a : B) :
    (horizontalEvaluation B a a).map ((horizontalRepresentation B).unitIso a).hom =
      𝟙 (𝟙 a) :=
  (fullyFaithfulHorizontalEvaluation B a a).map_preimage _

@[simp]
theorem horizontalRepresentation_unitIso_inv (a : B) :
    (horizontalEvaluation B a a).map ((horizontalRepresentation B).unitIso a).inv =
      𝟙 (𝟙 a) :=
  (fullyFaithfulHorizontalEvaluation B a a).map_preimage _

/-- The chosen binary comparison evaluates to the identity of the original composite. -/
@[simp]
theorem horizontalRepresentation_mulIso_hom (f : a ⟶ b) (g : b ⟶ c) :
    (horizontalEvaluation B a c).map ((horizontalRepresentation B).mulIso f g).hom =
      𝟙 (f ≫ g) :=
  (fullyFaithfulHorizontalEvaluation B a c).map_preimage _

@[simp]
theorem horizontalRepresentation_mulIso_inv (f : a ⟶ b) (g : b ⟶ c) :
    (horizontalEvaluation B a c).map ((horizontalRepresentation B).mulIso f g).inv =
      𝟙 (f ≫ g) :=
  (fullyFaithfulHorizontalEvaluation B a c).map_preimage _

/-- The recursive representative is the left-associated evaluation of the horizontal path. -/
@[simp]
theorem horizontalRepresentation_rep (p : Quiver.Path a b) :
    (horizontalRepresentation B).rep p = p.eval :=
  (horizontalRepresentation B).rep_eq_eval (fun _ ↦ rfl) (fun _ _ ↦ rfl) p

/-- Strip the empty vertical boundaries from a horizontal globular left-adjoint square.
Its inverse inserts the right and inverse left unitors around an ambient 2-cell. -/
def horizontalCellEquiv (p q : Quiver.Path a b) :
    (leftAdjointDoubleCategory B).Cell p q
        (@Quiver.Path.nil B (adjunctionQuiver B) a)
        (@Quiver.Path.nil B (adjunctionQuiver B) b) ≃
      (p.eval ⟶ q.eval) :=
  (cellEquiv p q (@Quiver.Path.nil B (adjunctionQuiver B) a)
    (@Quiver.Path.nil B (adjunctionQuiver B) b)).trans
    (Iso.homCongr (ρ_ p.eval) (λ_ q.eval))

/-- Removing the vertical unitors gives the underlying 2-cell in the original bicategory. -/
theorem horizontalCellEquiv_apply (p q : Quiver.Path a b)
    (α : (leftAdjointDoubleCategory B).Cell p q
      (@Quiver.Path.nil B (adjunctionQuiver B) a)
      (@Quiver.Path.nil B (adjunctionQuiver B) b)) :
    horizontalCellEquiv p q α =
      (ρ_ p.eval).inv ≫ cellEquiv p q (@Quiver.Path.nil B (adjunctionQuiver B) a)
        (@Quiver.Path.nil B (adjunctionQuiver B) b) α ≫ (λ_ q.eval).hom :=
  (rfl)

/-- Constructing a horizontal globular left-adjoint cell inserts the right and inverse left
unitors around the ambient 2-cell. -/
theorem cellEquiv_horizontalCellEquiv_symm (p q : Quiver.Path a b) (σ : p.eval ⟶ q.eval) :
    cellEquiv p q (@Quiver.Path.nil B (adjunctionQuiver B) a)
        (@Quiver.Path.nil B (adjunctionQuiver B) b)
        ((horizontalCellEquiv p q).symm σ) =
      (ρ_ p.eval).hom ≫ σ ≫ (λ_ q.eval).inv := by
  simp only [horizontalCellEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  exact congrFun (congrArg DFunLike.coe
    (Iso.homCongr_symm (ρ_ p.eval) (λ_ q.eval))) σ |>.trans (Iso.homCongr_apply _ _ σ)

/-- Horizontal globular evaluation computes by stripping the vertical unitors via
`horizontalCellEquiv`. -/
theorem horizontalEvaluation_map_eq_horizontalCellEquiv
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b} (α : p ⟶ q) :
    (horizontalEvaluation B a b).map α = horizontalCellEquiv p.edge q.edge α.cell := by
  rw [horizontalCellEquiv_apply, cellEquiv_apply, horizontalEvaluation_map]
  have hq := quintet.horizontalCellEquiv_apply
    (((leftAdjointDoubleProjection B).horizontalGlobularFunctor a b).map α)
  rw [hq]
  -- Reduce `nil.leftAdjoints` to `nil` inside the dependent `evalComp` boundaries.
  dsimp only [Quiver.Path.leftAdjoints, Prefunctor.mapPath]
  simp only [CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso,
    CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Paths.evaluation_map₂,
    Paths.comp₂_def, Paths.eqToHom_def,
    Quiver.Path.evalComp_nil, Quiver.Path.nil_evalComp_hom, Iso.symm_inv]
  -- Normalize the remaining trivial boundary transports (including `nil_comp` on `q.edge`).
  have hcore :
      quintet.cellEquiv (B := Paths B)
        (((leftAdjointDoubleProjection B).horizontalGlobularFunctor a b).obj p).edge
        (((leftAdjointDoubleProjection B).horizontalGlobularFunctor a b).obj q).edge
        (𝟙 ((leftAdjointDoubleProjection B).obj a))
        (𝟙 ((leftAdjointDoubleProjection B).obj b))
        (((leftAdjointDoubleProjection B).horizontalGlobularFunctor a b).map α).cell ≍
      pathCellEquiv p.edge q.edge
        (@Quiver.Path.nil B (adjunctionQuiver B) a)
        (@Quiver.Path.nil B (adjunctionQuiver B) b) α.cell := by
    rw [pathCellEquiv_apply, projection_map]
    -- `leftAdjointDoubleProjection` and `horizontalGlobularFunctor` are exposed with identity
    -- object, horizontal-path, and cell maps; `Cell.cast_rfl` drops the trivial cast.
    refine heq_of_eq ?_
    exact congrArg
      (quintet.cellEquiv (B := Paths B)
        (p := p.edge) (q := q.edge) (𝟙 (⟨a⟩ : Paths B)) (𝟙 (⟨b⟩ : Paths B)))
      (DoubleCategoryStruct.Cell.cast_rfl
        (D := (quintet (Paths B)).toDoubleCategoryStruct) α.cell)
  have hRHS (y : a ⟶ b) (hy : y = q.edge.eval) (σ : p.edge.eval ⟶ y)
      (h₁ : p.edge.eval ≫ 𝟙 b = p.edge.eval ≫ 𝟙 b)
      (h₂ : 𝟙 a ≫ q.edge.eval = 𝟙 a ≫ q.edge.eval) :
      (ρ_ p.edge.eval).inv ≫
        (eqToHom h₁ ≫ (ρ_ p.edge.eval).hom ≫ σ ≫
          (eqToHom hy ≫ (λ_ q.edge.eval).inv) ≫ eqToHom h₂) ≫
        (λ_ q.edge.eval).hom ≍ σ := by
    subst hy
    simp
  apply eq_of_heq
  exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    (hcore.trans (hRHS _ (congrArg Quiver.Path.eval (Quiver.Path.nil_comp q.edge)) _ _ _).symm)

/-- Under `cellEquiv`, the cell of any horizontal globular morphism in `leftAdjointDoubleCategory`
is its horizontal evaluation flanked by the right and inverse left unitors. -/
theorem cellEquiv_horizontalGlobular
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b} (α : p ⟶ q) :
    cellEquiv p.edge q.edge (@Quiver.Path.nil B (adjunctionQuiver B) a)
        (@Quiver.Path.nil B (adjunctionQuiver B) b) α.cell =
      (ρ_ p.edge.eval).hom ≫ (horizontalEvaluation B a b).map α ≫ (λ_ q.edge.eval).inv := by
  rw [← (horizontalCellEquiv p.edge q.edge).symm_apply_apply α.cell,
    cellEquiv_horizontalCellEquiv_symm]
  exact congrArg (fun σ ↦ (ρ_ p.edge.eval).hom ≫ σ ≫ (λ_ q.edge.eval).inv)
    (horizontalEvaluation_map_eq_horizontalCellEquiv α).symm

/-- Taking the preimage of a 2-cell under `fullyFaithfulHorizontalEvaluation` inserts the
vertical unitors via `(horizontalCellEquiv _ _).symm`. -/
@[simp]
theorem fullyFaithfulHorizontalEvaluation_preimage_cell
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b}
    (σ : (horizontalEvaluation B a b).obj p ⟶ (horizontalEvaluation B a b).obj q) :
    ((fullyFaithfulHorizontalEvaluation B a b).preimage σ).cell =
      (horizontalCellEquiv p.edge q.edge).symm σ := by
  apply (horizontalCellEquiv p.edge q.edge).injective
  rw [← horizontalEvaluation_map_eq_horizontalCellEquiv,
    (fullyFaithfulHorizontalEvaluation B a b).map_preimage]
  exact (Equiv.apply_symm_apply (horizontalCellEquiv p.edge q.edge) σ).symm

instance (a b : B) : (horizontalEvaluation B a b).EssSurj where
  mem_essImage f := ⟨⟨f.toPath⟩, ⟨Iso.refl f⟩⟩

/-- Horizontal globular left-adjoint squares are equivalent to the original hom-category. -/
instance (a b : B) : (horizontalEvaluation B a b).IsEquivalence where

/-- The vertical identity square strips to the identity 2-cell. -/
@[simp]
theorem horizontalCellEquiv_vId (p : Quiver.Path a b) :
    horizontalCellEquiv p p ((leftAdjointDoubleCategory B).vId p) = 𝟙 p.eval := by
  rw [← (horizontalCellEquiv p p).eq_symm_apply]
  apply (cellEquiv p p
    (@Quiver.Path.nil B (adjunctionQuiver B) a)
    (@Quiver.Path.nil B (adjunctionQuiver B) b)).injective
  rw [cellEquiv_vId, cellEquiv_horizontalCellEquiv_symm, Category.id_comp]

/-- Horizontal pasting of horizontal globular left-adjoint cells evaluates to horizontal
composition of the stripped 2-cells, conjugated by `Quiver.Path.evalComp`. -/
theorem horizontalCellEquiv_hComp {a b c : B}
    {p q : Quiver.Path a b} {p' q' : Quiver.Path b c}
    (α : (leftAdjointDoubleCategory B).Cell p q
      (@Quiver.Path.nil B (adjunctionQuiver B) a)
      (@Quiver.Path.nil B (adjunctionQuiver B) b))
    (β : (leftAdjointDoubleCategory B).Cell p' q'
      (@Quiver.Path.nil B (adjunctionQuiver B) b)
      (@Quiver.Path.nil B (adjunctionQuiver B) c)) :
    horizontalCellEquiv (p.comp p') (q.comp q')
        ((leftAdjointDoubleCategory B).hComp α β) =
      (Quiver.Path.evalComp p p').hom ≫
        horizontalCellEquiv p q α ▷ p'.eval ≫
          q.eval ◁ horizontalCellEquiv p' q' β ≫
            (Quiver.Path.evalComp q q').inv := by
  obtain ⟨σ, rfl⟩ := (horizontalCellEquiv p q).symm.surjective α
  obtain ⟨τ, rfl⟩ := (horizontalCellEquiv p' q').symm.surjective β
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, horizontalCellEquiv_apply, cellEquiv_hComp,
    cellEquiv_horizontalCellEquiv_symm, cellEquiv_horizontalCellEquiv_symm]
  simp only [CategoryTheory.Bicategory.leftAdjointSquare.vcomp]
  calc
    _ = (p.evalComp p').hom ≫ (p.eval ◁ τ ≫ σ ▷ q'.eval) ≫ (q.evalComp q').inv := by
      bicategory
    _ = (p.evalComp p').hom ≫ (σ ▷ p'.eval ≫ q.eval ◁ τ) ≫ (q.evalComp q').inv := by
      rw [CategoryTheory.Bicategory.whisker_exchange]
    _ = _ := by
      bicategory

/-- Left-adjoint horizontal globular evaluation preserves pasting along `hCompFunctor`,
conjugated by `Quiver.Path.evalComp`. -/
theorem horizontalEvaluation_hComp {a b c : B}
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b}
    {p' q' : (leftAdjointDoubleCategory B).HorizontalGlobular b c}
    (α : p ⟶ q) (β : p' ⟶ q') :
    (horizontalEvaluation B a c).map
        ((leftAdjointDoubleCategory B).hCompFunctor.map (Prod.mkHom α β)) =
      (Quiver.Path.evalComp p.edge p'.edge).hom ≫
        (horizontalEvaluation B a b).map α ▷ p'.edge.eval ≫
          q.edge.eval ◁ (horizontalEvaluation B b c).map β ≫
            (Quiver.Path.evalComp q.edge q'.edge).inv := by
  rw [horizontalEvaluation_map_eq_horizontalCellEquiv,
    horizontalEvaluation_map_eq_horizontalCellEquiv,
    horizontalEvaluation_map_eq_horizontalCellEquiv, hCompFunctor_map_cell]
  exact horizontalCellEquiv_hComp α.cell β.cell

/-- Under `cellEquiv`, the chosen nullary horizontal comparison cell is
`(ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv`. -/
theorem cellEquiv_horizontalRepresentation_unitIso_hom (a : B) :
    cellEquiv Quiver.Path.nil (𝟙 a).toPath
        (@Quiver.Path.nil B (adjunctionQuiver B) a)
        (@Quiver.Path.nil B (adjunctionQuiver B) a)
        ((horizontalRepresentation B).unitIso a).hom.cell =
      (ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv :=
  (cellEquiv_horizontalGlobular ((horizontalRepresentation B).unitIso a).hom).trans
    ((congrArg (fun σ ↦ (ρ_ (𝟙 a)).hom ≫ σ ≫ (λ_ (𝟙 a)).inv)
      (horizontalRepresentation_unitIso_hom a)).trans
      (congrArg ((ρ_ (𝟙 a)).hom ≫ ·) (Category.id_comp _)))

/-- Under `cellEquiv`, the inverse nullary horizontal comparison cell is
`(ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv`. -/
theorem cellEquiv_horizontalRepresentation_unitIso_inv (a : B) :
    cellEquiv (𝟙 a).toPath Quiver.Path.nil
        (@Quiver.Path.nil B (adjunctionQuiver B) a)
        (@Quiver.Path.nil B (adjunctionQuiver B) a)
        ((horizontalRepresentation B).unitIso a).inv.cell =
      (ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv :=
  (cellEquiv_horizontalGlobular ((horizontalRepresentation B).unitIso a).inv).trans
    ((congrArg (fun σ ↦ (ρ_ (𝟙 a)).hom ≫ σ ≫ (λ_ (𝟙 a)).inv)
      (horizontalRepresentation_unitIso_inv a)).trans
      (congrArg ((ρ_ (𝟙 a)).hom ≫ ·) (Category.id_comp _)))

/-- Under `cellEquiv`, the chosen binary horizontal comparison cell is
`(ρ_ (f ≫ g)).hom ≫ (λ_ (f ≫ g)).inv`. -/
theorem cellEquiv_horizontalRepresentation_mulIso_hom (f : a ⟶ b) (g : b ⟶ c) :
    cellEquiv (f.toPath.comp g.toPath) (f ≫ g).toPath
        (@Quiver.Path.nil B (adjunctionQuiver B) a)
        (@Quiver.Path.nil B (adjunctionQuiver B) c)
        ((horizontalRepresentation B).mulIso f g).hom.cell =
      (ρ_ (f ≫ g)).hom ≫ (λ_ (f ≫ g)).inv :=
  (cellEquiv_horizontalGlobular ((horizontalRepresentation B).mulIso f g).hom).trans
    ((congrArg (fun σ ↦ (ρ_ (f ≫ g)).hom ≫ σ ≫ (λ_ (f ≫ g)).inv)
      (horizontalRepresentation_mulIso_hom f g)).trans
      (congrArg ((ρ_ (f ≫ g)).hom ≫ ·) (Category.id_comp _)))

/-- Under `cellEquiv`, the inverse binary horizontal comparison cell is
`(ρ_ (f ≫ g)).hom ≫ (λ_ (f ≫ g)).inv`. -/
theorem cellEquiv_horizontalRepresentation_mulIso_inv (f : a ⟶ b) (g : b ⟶ c) :
    cellEquiv (f ≫ g).toPath (f.toPath.comp g.toPath)
        (@Quiver.Path.nil B (adjunctionQuiver B) a)
        (@Quiver.Path.nil B (adjunctionQuiver B) c)
        ((horizontalRepresentation B).mulIso f g).inv.cell =
      (ρ_ (f ≫ g)).hom ≫ (λ_ (f ≫ g)).inv :=
  (cellEquiv_horizontalGlobular ((horizontalRepresentation B).mulIso f g).inv).trans
    ((congrArg (fun σ ↦ (ρ_ (f ≫ g)).hom ≫ σ ≫ (λ_ (f ≫ g)).inv)
      (horizontalRepresentation_mulIso_inv f g)).trans
      (congrArg ((ρ_ (f ≫ g)).hom ≫ ·) (Category.id_comp _)))

end TauCeti.Bicategory.leftAdjointDoubleCategory
