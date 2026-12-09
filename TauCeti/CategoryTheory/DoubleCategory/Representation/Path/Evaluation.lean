/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Concatenation
public import TauCeti.CategoryTheory.Bicategory.Path.Strict

/-!
# Evaluation of represented horizontal paths

A horizontal representation evaluated in a bicategory has identity nullary and binary
comparisons when its chosen generators are the ambient identities and composites.
Such a representation already has the left-associated evaluation as its recursive
representative (`HorizontalRepresentation.rep_eq_eval`).
The recursive comparison then evaluates to an equality map, the concatenation
comparison `repCompIso` evaluates to `Quiver.Path.evalComp`, and the right-associated
length-three reduction evaluates to the ambient associator. These calculations apply
both to globular path presentations and to horizontal paths of adjunction squares.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; comparisons 2.9–2.10 and Example 3.10.
-/

public section

universe s w v u v'

namespace TauCeti.StrictDoubleCategory.HorizontalRepresentation

open CategoryTheory CategoryTheory.Bicategory Quiver

variable {B : Type u} [Bicategory.{w, v} B] {V : Category.{v'} B}
  {D : StrictDoubleCategory.{s} B (pathCategory B inferInstance) V}
  (R : D.HorizontalRepresentation)

/-- If a horizontal representation chooses the ambient identities and composites, its recursive
representative is the left-associated evaluation of the path. -/
theorem rep_eq_eval (hunit : ∀ a : B, R.unit a = 𝟙 a)
    (hmul : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), R.mul f g = f ≫ g)
    {a b : B} (p : Path a b) : R.rep p = p.eval := by
  induction p with
  | nil => exact hunit a
  | cons p f ih =>
    cases p with
    | nil => rfl
    | cons p g => exact (hmul _ f).trans (congrArg (· ≫ f) ih)

/-- Evaluation of horizontal globular cells in the ambient bicategory, preserving pasting,
whiskering, and the chosen nullary and binary comparisons. -/
@[ext]
structure PathEvaluation where
  /-- Chosen identity generators are ambient identities. -/
  unit_eq (a : B) : R.unit a = 𝟙 a
  /-- Chosen composites are ambient composites. -/
  mul_eq {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : R.mul f g = f ≫ g
  /-- Evaluate a globular cell between horizontal paths. -/
  map {a b : B} {p q : D.HorizontalGlobular a b} (α : p ⟶ q) : p.edge.eval ⟶ q.edge.eval
  /-- Evaluation preserves identity cells. -/
  map_id {a b : B} (p : D.HorizontalGlobular a b) : map (𝟙 p) = 𝟙 p.edge.eval
  /-- Evaluation preserves vertical composition. -/
  map_comp {a b : B} {p q r : D.HorizontalGlobular a b} (α : p ⟶ q) (β : q ⟶ r) :
    map (α ≫ β) = map α ≫ map β
  /-- Left whiskering evaluates using the path composition comparisons. -/
  map_whiskerLeft {a b c : B} (p : Path a b) {q r : D.HorizontalGlobular b c} (α : q ⟶ r) :
    map ((D.hWhiskerLeft p).map α) = Path.whiskerLeftEval p (map α)
  /-- Right whiskering evaluates using the path composition comparisons. -/
  map_whiskerRight {a b c : B} {p q : D.HorizontalGlobular a b} (α : p ⟶ q) (r : Path b c) :
    map ((D.hWhiskerRight r).map α) = Path.whiskerRightEval (map α) r
  /-- The nullary comparison evaluates to the equality of chosen identities. -/
  map_unitIso_hom (a : B) : map (R.unitIso a).hom = eqToHom (unit_eq a).symm
  /-- The binary comparison evaluates to the equality of chosen composites. -/
  map_mulIso_hom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    map (R.mulIso f g).hom = eqToHom (mul_eq f g).symm

namespace PathEvaluation

variable {R} (E : R.PathEvaluation)

include E

/-- Evaluation as a functor on each horizontal globular hom-category. -/
@[expose, simps]
def toFunctor (a b : B) : D.HorizontalGlobular a b ⥤ (a ⟶ b) where
  obj p := p.edge.eval
  map α := E.map α
  map_id p := E.map_id p
  map_comp α β := E.map_comp α β

/-- The chosen representative is the ambient left-associated evaluation. -/
theorem rep_eq_eval {a b : B} (p : Path a b) : R.rep p = p.eval :=
  R.rep_eq_eval E.unit_eq E.mul_eq p

/-- Whiskering a cell between nonempty paths by a singleton evaluates to ambient whiskering. -/
theorem map_whiskerRight_toPath {a b c b' d : B} {p : Path a b} {g : b ⟶ c}
    {q : Path a b'} {h : b' ⟶ c}
    (α : (⟨p.cons g⟩ : D.HorizontalGlobular a c) ⟶ ⟨q.cons h⟩) (f : c ⟶ d) :
    E.map ((D.hWhiskerRight f.toPath).map α) = E.map α ▷ f := by
  rw [E.map_whiskerRight]
  exact TauCeti.Bicategory.Paths.whiskerRight_toPath (E.map α) f

/-- Recursive path reduction evaluates to its equality transport. -/
theorem map_repIso_hom {a b : B} (p : Path a b) :
    E.map (R.repIso p).hom = eqToHom (E.rep_eq_eval p).symm := by
  induction p with
  | nil =>
    erw [repIso_nil, E.map_unitIso_hom]
    -- The empty path evaluates to the ambient identity; equality proofs are irrelevant.
    rfl
  | cons p f ih =>
    cases p with
    | nil =>
      erw [repIso_cons_nil, Iso.refl_hom, E.map_id]
      -- A singleton represents itself, so its equality transport is the identity.
      rfl
    | cons p g =>
      erw [repIso_cons_cons, Iso.trans_hom, E.map_comp, E.map_mulIso_hom,
        E.map_whiskerRight_toPath, ih, Bicategory.eqToHom_whiskerRight, eqToHom_trans]
      -- Both sides transport to the same recursively chosen representative.
      rfl

/-- The inverse recursive path reduction evaluates to the reverse equality transport. -/
theorem map_repIso_inv {a b : B} (p : Path a b) :
    E.map (R.repIso p).inv = eqToHom (E.rep_eq_eval p) := by
  apply (cancel_epi (eqToHom (E.rep_eq_eval p).symm)).1
  erw [← E.map_repIso_hom, ← E.map_comp, Iso.hom_inv_id, E.map_id,
    E.map_repIso_hom, eqToHom_trans, eqToHom_refl]

/-- Right-associated reduction of three generators evaluates to the ambient associator. -/
theorem map_rightReductionIso_hom {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    E.map (R.rightReductionIso f g h).hom =
      (α_ f g h).hom ≫ eqToHom (by rw [Path.eval_toPath, E.mul_eq, E.mul_eq]) := by
  erw [rightReductionIso_hom, E.map_comp, E.map_whiskerLeft, E.map_mulIso_hom,
    E.map_mulIso_hom, Path.whiskerLeftEval_def]
  have he : Path.evalComp f.toPath (g.toPath.cons h) = α_ f g h :=
    Path.evalComp_cons_toPath_cons Path.nil f g h
  have he' : Path.evalComp f.toPath (R.mul g h).toPath = Iso.refl (f ≫ R.mul g h) :=
    (Path.evalComp_toPath f.toPath (R.mul g h)).trans
      (Path.evalCons_cons Path.nil f (R.mul g h))
  erw [he, he', Iso.refl_inv, Bicategory.whiskerLeft_eqToHom]
  erw [Category.comp_id, Category.assoc, eqToHom_trans]
  -- The remaining transports have the same endpoints; their equality proofs are irrelevant.
  rfl

/-- Right-associated reduction evaluates to the associator followed by the equality
transport identifying the chosen composite with ambient composition. -/
theorem map_rightReductionIso {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (E.toFunctor a d).mapIso (R.rightReductionIso f g h) =
      (α_ f g h) ≪≫ eqToIso (by rw [toFunctor_obj, Path.eval_toPath, E.mul_eq, E.mul_eq]) := by
  apply Iso.ext
  exact E.map_rightReductionIso_hom f g h

/-- Pasting two horizontal globular cells evaluates to horizontal composition of the
evaluated 2-cells conjugated by `Quiver.Path.evalComp`. -/
theorem map_hCompHom {a b c : B} {p p' : Path a b} {q q' : Path b c}
    (σp : (⟨p⟩ : D.HorizontalGlobular a b) ⟶ ⟨p'⟩)
    (σq : (⟨q⟩ : D.HorizontalGlobular b c) ⟶ ⟨q'⟩) :
    E.map (D.hCompHom σp σq) =
      (Path.evalComp p q).hom ≫
        E.map σp ▷ q.eval ≫ p'.eval ◁ E.map σq ≫ (Path.evalComp p' q').inv := by
  have h1 : E.map (D.hCompHom σp (𝟙 (⟨q⟩ : D.HorizontalGlobular b c))) =
      Path.whiskerRightEval (E.map σp) q := by
    -- `hWhiskerRight.obj` uses `edgeComp` rather than explicit path composition.
    erw [D.hCompHom_id]
    exact E.map_whiskerRight σp q
  have h2 : E.map (D.hCompHom (𝟙 (⟨p'⟩ : D.HorizontalGlobular a b)) σq) =
      Path.whiskerLeftEval p' (E.map σq) := by
    -- `hWhiskerLeft.obj` uses `edgeComp` rather than explicit path composition.
    erw [D.id_hCompHom]
    exact E.map_whiskerLeft p' σq
  have h : D.hCompHom σp σq =
      D.hCompHom σp (𝟙 (⟨q⟩ : D.HorizontalGlobular b c)) ≫
        D.hCompHom (𝟙 (⟨p'⟩ : D.HorizontalGlobular a b)) σq := by
    simpa only [Category.comp_id, Category.id_comp] using
      D.hCompHom_comp σp (𝟙 (⟨p'⟩ : D.HorizontalGlobular a b))
        (𝟙 (⟨q⟩ : D.HorizontalGlobular b c)) σq
  rw [h, E.map_comp, h1, h2, Path.whiskerRightEval_def, Path.whiskerLeftEval_def]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Evaluating the forward concatenation comparison `repCompIso` yields `Path.evalComp`,
flanked by the equality transports identifying path evaluation with chosen representatives. -/
theorem map_repCompIso_hom {a b c : B} (p : Path a b) (q : Path b c) :
    E.map (R.repCompIso ⟨p⟩ ⟨q⟩).hom.hom =
      eqToHom (E.rep_eq_eval (p.comp q)) ≫
        (Path.evalComp p q).hom ≫
        eqToHom ((E.mul_eq (R.rep p) (R.rep q)).trans
          (congrArg₂ (· ≫ ·) (E.rep_eq_eval p) (E.rep_eq_eval q))).symm := by
  have hfg : Path.evalComp (R.rep p).toPath (R.rep q).toPath = Iso.refl (R.rep p ≫ R.rep q) :=
    (Path.evalComp_toPath _ _).trans (Path.evalCons_cons Path.nil _ _)
  rw [HorizontalRepresentation.repCompIso_hom_hom]
  dsimp only [StrictDoubleCategory.HorizontalGlobular.edge]
  rw [E.map_comp, E.map_comp, StrictDoubleCategory.hCompIso_hom, E.map_hCompHom,
    E.map_repIso_inv, E.map_repIso_hom, E.map_repIso_hom, E.map_mulIso_hom, hfg]
  simp only [Path.eval_toPath, Iso.refl_inv,
    Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom]
  -- `Path.eval_toPath` and `eval_cons_cons` align `((R.rep p).toPath.comp (R.rep q).toPath).eval`
  -- with `R.rep p ≫ R.rep q`, cancelling the middle identity and composing the transports.
  change eqToHom (E.rep_eq_eval (p.comp q)) ≫
      ((Path.evalComp p q).hom ≫ eqToHom _ ≫ eqToHom _ ≫ 𝟙 (R.rep p ≫ R.rep q)) ≫
      eqToHom _ = _
  simp only [Category.comp_id, Category.assoc, eqToHom_trans]

/-- Isomorphism form of `PathEvaluation.map_repCompIso_hom`. -/
theorem map_repCompIso {a b c : B} (p : Path a b) (q : Path b c) :
    (E.toFunctor a c).mapIso ((D.singletonFunctor a c).mapIso (R.repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (E.rep_eq_eval (p.comp q)) ≪≫ Path.evalComp p q ≪≫
        eqToIso ((E.mul_eq (R.rep p) (R.rep q)).trans
          (congrArg₂ (· ≫ ·) (E.rep_eq_eval p) (E.rep_eq_eval q))).symm :=
  Iso.ext (E.map_repCompIso_hom p q)

/-- Evaluating the inverse concatenation comparison `repCompIso` yields the inverse of
`Path.evalComp`. -/
theorem map_repCompIso_inv {a b c : B} (p : Path a b) (q : Path b c) :
    E.map (R.repCompIso ⟨p⟩ ⟨q⟩).inv.hom =
      eqToHom ((E.mul_eq (R.rep p) (R.rep q)).trans
          (congrArg₂ (· ≫ ·) (E.rep_eq_eval p) (E.rep_eq_eval q))) ≫
        (Path.evalComp p q).inv ≫
        eqToHom (E.rep_eq_eval (p.comp q)).symm := by
  have h := congrArg Iso.inv (E.map_repCompIso p q)
  dsimp only [toFunctor, StrictDoubleCategory.singletonFunctor, inducedFunctor_obj] at h
  simpa only [Functor.mapIso_inv, CategoryTheory.inducedFunctor_map,
    Iso.trans_inv, eqToIso.inv, Category.assoc] using h

end PathEvaluation

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
