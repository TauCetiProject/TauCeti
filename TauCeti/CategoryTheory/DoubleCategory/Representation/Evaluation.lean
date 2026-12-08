/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Path.Eval
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Basic

/-!
# Path evaluation for represented horizontal globular cells

When a horizontal representation `R` of a path double category over a bicategory `B`
evaluates horizontal globular cells to `2`-cells between left-associated path evaluations,
preserving whiskering and sending `unitIso` and `mulIso` to equality morphisms, the
recursive path comparisons `R.repIso` and length-three reductions `R.rightReductionIso`
evaluate uniformly to the corresponding equality and associator isomorphisms in `B`.

Both the left-adjoint path double category and the globular path double presentation
instantiate `PathEvaluation` and share these derived evaluation lemmas.
-/

public section

universe s w v v' u

namespace TauCeti.StrictDoubleCategory.HorizontalRepresentation

open CategoryTheory DoubleCategoryStruct
open scoped Bicategory

/-- Evaluation data on horizontal globular cells for a horizontal representation over a
bicategory `B`, sending chosen identities and binary composites to `𝟙` and `≫` in `B`. -/
structure PathEvaluation {B : Type u} [Bicategory.{w, v} B] {V : Category.{v'} B}
    {D : StrictDoubleCategory.{s} B (pathCategory B inferInstance) V}
    (R : D.HorizontalRepresentation) where
  /-- Evaluate a horizontal globular cell as a `2`-cell between evaluated paths. -/
  map {a b : B} {p q : D.HorizontalGlobular a b} : (p ⟶ q) → (p.edge.eval ⟶ q.edge.eval)
  /-- Evaluation preserves identity globular cells. -/
  map_id {a b : B} (p : D.HorizontalGlobular a b) : map (𝟙 p) = 𝟙 p.edge.eval
  /-- Evaluation preserves vertical composition of horizontal globular cells. -/
  map_comp {a b : B} {p q r : D.HorizontalGlobular a b} (α : p ⟶ q) (β : q ⟶ r) :
    map (α ≫ β) = map α ≫ map β
  /-- Evaluation preserves left horizontal whiskering by a path. -/
  map_hWhiskerLeft {a b c : B} (p : Quiver.Path a b)
    {q r : D.HorizontalGlobular b c} (α : q ⟶ r) :
    map ((D.hWhiskerLeft p).map α) = Quiver.Path.whiskerLeftEval p (map α)
  /-- Evaluation preserves right horizontal whiskering by a path. -/
  map_hWhiskerRight {a b c : B} {p q : D.HorizontalGlobular a b}
    (α : p ⟶ q) (r : Quiver.Path b c) :
    map ((D.hWhiskerRight r).map α) = Quiver.Path.whiskerRightEval (map α) r
  /-- The chosen identity generator is the identity `1`-morphism in `B`. -/
  unit_eq (a : B) : R.unit a = 𝟙 a
  /-- The chosen binary composite is composition in `B`. -/
  mul_eq {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : R.mul f g = f ≫ g
  /-- The nullary comparison cell evaluates to the equality morphism from `unit_eq`. -/
  map_unitIso_hom (a : B) :
    map (R.unitIso a).hom = eqToHom (unit_eq a).symm
  /-- The binary comparison cell evaluates to the equality morphism from `mul_eq`. -/
  map_mulIso_hom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    map (R.mulIso f g).hom = eqToHom (mul_eq f g).symm

namespace PathEvaluation

variable {B : Type u} [Bicategory.{w, v} B] {V : Category.{v'} B}
  {D : StrictDoubleCategory.{s} B (pathCategory B inferInstance) V}
  {R : D.HorizontalRepresentation}

@[ext]
theorem ext {E₁ E₂ : PathEvaluation R}
    (h : ∀ {a b : B} {p q : D.HorizontalGlobular a b} (α : p ⟶ q), E₁.map α = E₂.map α) :
    E₁ = E₂ := by
  rcases E₁ with ⟨m₁, _, _, _, _, _, _, _, _⟩
  rcases E₂ with ⟨m₂, _, _, _, _, _, _, _, _⟩
  have hm : @m₁ = @m₂ := by
    funext a b p q α
    exact h α
  cases hm
  rfl

variable (E : PathEvaluation R)

/-- The evaluation functor on each horizontal globular hom-category. -/
@[expose]
def functor (a b : B) : D.HorizontalGlobular a b ⥤ (a ⟶ b) where
  obj p := p.edge.eval
  map := E.map
  map_id := E.map_id
  map_comp := E.map_comp

@[simp]
theorem functor_obj {a b : B} (p : D.HorizontalGlobular a b) :
    (E.functor a b).obj p = p.edge.eval := (rfl)

@[simp]
theorem functor_map {a b : B} {p q : D.HorizontalGlobular a b} (α : p ⟶ q) :
    (E.functor a b).map α = E.map α := (rfl)

include E in
/-- Recursive representation of a path agrees with left-associated evaluation in `B`. -/
theorem rep_eq_eval {a b : B} (p : Quiver.Path a b) :
    R.rep p = p.eval := by
  induction p with
  | nil => exact E.unit_eq a
  | cons p f ih =>
    cases p with
    | nil => rfl
    | cons p g =>
      rw [rep_cons_cons, E.mul_eq, ih, Quiver.Path.eval_cons_cons]

/-- Right whiskering a horizontal globular cell between nonempty paths by a singleton path
evaluates to right whiskering by that `1`-morphism in `B`. -/
theorem map_hWhiskerRight_toPath {a b c b' d : B} {p : Quiver.Path a b} {g : b ⟶ c}
    {q : Quiver.Path a b'} {h : b' ⟶ c}
    (α : (⟨p.cons g⟩ : D.HorizontalGlobular a c) ⟶ ⟨q.cons h⟩) (f : c ⟶ d) :
    E.map ((D.hWhiskerRight f.toPath).map α) = E.map α ▷ f := by
  rw [E.map_hWhiskerRight, Quiver.Path.whiskerRightEval_def]
  simp only [Quiver.Path.evalComp_toPath, Quiver.Path.evalCons_cons, Quiver.Path.eval_toPath,
    Iso.refl_hom, Iso.refl_inv]
  -- Evaluate the outer path endpoints to the ambient hom-category so `simp` matches `𝟙`.
  change 𝟙 _ ≫ E.map α ▷ f ≫ 𝟙 _ = E.map α ▷ f
  simp

/-- Evaluating the recursive comparison `R.repIso p` yields the equality morphism from
`E.rep_eq_eval p`. -/
theorem map_repIso_hom {a b : B} (p : Quiver.Path a b) :
    E.map (R.repIso p).hom = eqToHom (E.rep_eq_eval p).symm := by
  induction p with
  | nil =>
    rw [repIso_nil]
    exact E.map_unitIso_hom a
  | cons p f ih =>
    cases p with
    | nil =>
      rw [repIso_cons_nil]
      exact E.map_id _
    | cons p g =>
      -- Unfold `hWhiskerRight.obj` and `Hom.toPath` on singleton paths so the types match.
      erw [repIso_cons_cons, Iso.trans_hom, E.map_comp, E.map_mulIso_hom, Functor.mapIso_hom,
        E.map_hWhiskerRight_toPath (q := .nil) (R.repIso (p.cons g)).hom f,
        ih, CategoryTheory.Bicategory.eqToHom_whiskerRight, eqToHom_trans]
      rfl

/-- Evaluating the inverse recursive comparison `(R.repIso p).inv` yields the opposite
equality morphism from `E.rep_eq_eval p`. -/
theorem map_repIso_inv {a b : B} (p : Quiver.Path a b) :
    E.map (R.repIso p).inv = eqToHom (E.rep_eq_eval p) := by
  have h : (E.functor a b).mapIso (R.repIso p) = eqToIso (E.rep_eq_eval p).symm :=
    Iso.ext (E.map_repIso_hom p)
  exact congrArg Iso.inv h

/-- Evaluating the recursive left reduction of a length-three path yields the equality
isomorphism identifying `(f ≫ g) ≫ h` with its represented composite. -/
theorem mapIso_repIso_triple {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (E.functor a d).mapIso (R.repIso ((f.toPath.cons g).cons h)) =
      eqToIso (E.rep_eq_eval ((f.toPath.cons g).cons h)).symm :=
  Iso.ext (E.map_repIso_hom _)

/-- Evaluating the right-associated reduction of a length-three path yields the ambient
associator composed with the equality isomorphism from `mul_eq`. -/
theorem mapIso_rightReductionIso {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (E.functor a d).mapIso (R.rightReductionIso f g h) =
      α_ f g h ≪≫ eqToIso (by
        rw [E.mul_eq, E.mul_eq]
        rfl) := by
  apply Iso.ext
  have he : Quiver.Path.evalComp f.toPath (g.toPath.cons h) = α_ f g h :=
    Quiver.Path.evalComp_cons_toPath_cons Quiver.Path.nil f g h
  have he' : Quiver.Path.evalComp f.toPath (R.mul g h).toPath = Iso.refl (f ≫ R.mul g h) :=
    (Quiver.Path.evalComp_toPath f.toPath (R.mul g h)).trans
      (Quiver.Path.evalCons_cons Quiver.Path.nil f (R.mul g h))
  rw [Functor.mapIso_hom, functor_map, rightReductionIso_hom]
  -- Unfold `hWhiskerLeft.obj`, `eval_toPath`, and singleton path concatenation to match `B`.
  erw [E.map_comp, E.map_hWhiskerLeft, E.map_mulIso_hom, E.map_mulIso_hom,
    Quiver.Path.whiskerLeftEval_def, he, he', CategoryTheory.Bicategory.whiskerLeft_eqToHom]
  simp only [Iso.trans_hom, eqToIso.hom, Iso.refl_inv]
  -- Normalize `f.toPath.eval` to `f` in the `eqToHom` target so `Category.comp_id` matches.
  erw [Category.comp_id]
  apply eq_of_heq
  exact ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    (comp_eqToHom_heq _ _).symm

end PathEvaluation

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
