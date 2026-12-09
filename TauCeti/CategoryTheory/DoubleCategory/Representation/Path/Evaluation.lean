/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Representation.Bicategory
public import TauCeti.CategoryTheory.Bicategory.Path.Strict

/-!
# Evaluation of horizontal path representations in a bicategory

When the horizontal generators of a path double category `D` are the `1`-morphisms of a
bicategory `B`, and a horizontal representation `R` chooses the ambient identities
(`R.unit a = 𝟙 a`) and compositions (`R.mul f g = f ≫ g`), its recursive representative
`R.rep p` equals `p.eval` (`HorizontalRepresentation.rep_eq_eval`). When in addition a family
of local functors `eval a b : D.HorizontalGlobular a b ⥤ (a ⟶ b)` evaluates horizontal paths
via `Quiver.Path.eval` (`obj_eq`), sends the chosen nullary and binary comparison cells to
identities up to the endpoint equalities (`map_unitIso_hom`, `map_mulIso_hom`), and respects
horizontal path whiskering up to those endpoint transports (`map_hWhiskerRight`,
`map_hWhiskerLeft`), the recursive representation comparisons evaluate to the equality
transports induced by `obj_eq` and `rep_eq_eval` (`map_repIso_hom`, `map_repIso_inv`), and
length-three right reductions evaluate to the ambient associators up to the endpoint and
representation equalities (`map_rightReductionIso_hom_heq`, `map_rightReductionIso`).

This shared interface avoids duplicating evaluation proofs across the globular path double
presentation (`TauCeti.Bicategory.Paths.implicitDoubleCategory`) and the left-adjoint square
double category (`TauCeti.Bicategory.leftAdjointDoubleCategory`).

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.5 and Example 3.10.
-/

public section

universe s u w v v'

namespace TauCeti.StrictDoubleCategory.HorizontalRepresentation

open CategoryTheory DoubleCategoryStruct Quiver
open scoped Bicategory

section

variable {B : Type u} [Bicategory.{w, v} B] {V : Category.{v'} B}
  {D : StrictDoubleCategory.{s} B (pathCategory B inferInstance) V}

/-- If a horizontal representation chooses bicategorical identities and composition,
its recursive representative of any path is `Quiver.Path.eval`. -/
theorem rep_eq_eval (R : D.HorizontalRepresentation)
    (hunit : ∀ a : B, R.unit a = 𝟙 a)
    (hmul : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), R.mul f g = f ≫ g)
    {a b : B} (p : Path a b) : R.rep p = p.eval := by
  induction p with
  | nil => exact hunit a
  | cons p f ih =>
    cases p with
    | nil => rfl
    | cons p g => exact (hmul _ f).trans (congrArg (· ≫ f) ih)

end

section IsPathEvaluation

variable {B : Type u} [Bicategory.{w, v} B] {V : Category.{v'} B}
  {D : StrictDoubleCategory.{s} B (pathCategory B inferInstance) V}

/-- Compatibility of a horizontal representation `R` on `D` with bicategorical path evaluation
along local functors `eval a b : D.HorizontalGlobular a b ⥤ (a ⟶ b)`. -/
structure IsPathEvaluation (R : D.HorizontalRepresentation)
    (eval : ∀ a b : B, D.HorizontalGlobular a b ⥤ (a ⟶ b)) : Prop where
  /-- Each local evaluation functor acts on objects by `Quiver.Path.eval`. -/
  obj_eq : ∀ {a b : B} (p : D.HorizontalGlobular a b), (eval a b).obj p = p.edge.eval
  /-- The chosen nullary generator at `a` is `𝟙 a`. -/
  unit_eq : ∀ a : B, R.unit a = 𝟙 a
  /-- The chosen binary generator is composition in `B`. -/
  mul_eq : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), R.mul f g = f ≫ g
  /-- Evaluating the chosen nullary comparison cell gives `𝟙 (𝟙 a)` up to endpoint equalities. -/
  map_unitIso_hom : ∀ a : B, HEq ((eval a a).map (R.unitIso a).hom) (𝟙 (𝟙 a))
  /-- Evaluating the chosen binary comparison cell gives `𝟙 (f ≫ g)` up to endpoint equalities. -/
  map_mulIso_hom : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
    HEq ((eval a c).map (R.mulIso f g).hom) (𝟙 (f ≫ g))
  /-- Evaluation intertwines horizontal right whiskering with `Quiver.Path.whiskerRightEval`. -/
  map_hWhiskerRight : ∀ {a b c : B} {p q : D.HorizontalGlobular a b} (α : p ⟶ q)
      (r : Path b c),
    HEq ((eval a c).map ((D.hWhiskerRight r).map α))
      (Path.whiskerRightEval
        (eqToHom (obj_eq p).symm ≫ (eval a b).map α ≫ eqToHom (obj_eq q)) r)
  /-- Evaluation intertwines horizontal left whiskering with `Quiver.Path.whiskerLeftEval`. -/
  map_hWhiskerLeft : ∀ {a b c : B} (p : Path a b) {q r : D.HorizontalGlobular b c}
      (α : q ⟶ r),
    HEq ((eval a c).map ((D.hWhiskerLeft p).map α))
      (Path.whiskerLeftEval p
        (eqToHom (obj_eq q).symm ≫ (eval b c).map α ≫ eqToHom (obj_eq r)))

namespace IsPathEvaluation

variable {R : D.HorizontalRepresentation}
  {eval : ∀ a b : B, D.HorizontalGlobular a b ⥤ (a ⟶ b)}
  (hE : R.IsPathEvaluation eval)

include hE

/-- The recursively chosen representative of a path is its left-associated evaluation. -/
theorem rep_eq_eval {a b : B} (p : Path a b) : R.rep p = p.eval :=
  R.rep_eq_eval hE.unit_eq hE.mul_eq p

private theorem map_repIso_hom_heq {a b : B} (p : Path a b) :
    HEq ((eval a b).map (R.repIso p).hom) (eqToHom (hE.rep_eq_eval p).symm) := by
  induction p with
  | nil =>
    rw [HorizontalRepresentation.repIso_nil]
    exact (hE.map_unitIso_hom a).trans
      (eqToHom_heq_id_dom _ _ (hE.rep_eq_eval (Path.nil : Path a a)).symm).symm
  | @cons b c p f ih =>
    cases p with
    | nil =>
      rw [HorizontalRepresentation.repIso_cons_nil, Iso.refl_hom]
      -- `R.rep (nil.cons f)` reduces definitionally to `f`.
      erw [(eval a c).map_id]
      exact congr_arg_heq (fun x ↦ 𝟙 x) (hE.obj_eq ⟨Path.nil.cons f⟩)
    | @cons b' _ p g =>
      rw [HorizontalRepresentation.repIso_cons_cons]
      -- `edgeComp` on `pathCategory` reduces definitionally to `(D.hWhiskerRight _).obj`.
      erw [Iso.trans_hom, (eval a c).map_comp]
      have hw : HEq ((eval a c).map ((D.hWhiskerRight f.toPath).map (R.repIso (p.cons g)).hom))
          (eqToHom (congrArg (· ≫ f) (hE.rep_eq_eval (p.cons g)).symm) :
            ((p.cons g).cons f).eval ⟶ ((R.rep (p.cons g)).toPath.cons f).eval) := by
        refine (hE.map_hWhiskerRight (R.repIso (p.cons g)).hom f.toPath).trans ?_
        have h1 : eqToHom (hE.obj_eq ⟨p.cons g⟩).symm ≫ (eval a b).map (R.repIso (p.cons g)).hom ≫
            eqToHom (hE.obj_eq ⟨@Quiver.Hom.toPath B inferInstance a b (R.rep (p.cons g))⟩) =
            eqToHom (hE.rep_eq_eval (p.cons g)).symm :=
          eq_of_heq ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ih))
        rw [h1]
        have hwr : Path.whiskerRightEval
              (p := p.cons g) (p' := Path.nil.cons (R.rep (p.cons g)))
              (eqToHom (C := a ⟶ b) (hE.rep_eq_eval (p.cons g)).symm) f.toPath =
            (eqToHom (C := a ⟶ b) (hE.rep_eq_eval (p.cons g)).symm) ▷ f :=
          TauCeti.Bicategory.Paths.whiskerRight_toPath
            (p := p) (g := g) (q := Path.nil) (h := R.rep (p.cons g))
            (eqToHom (C := a ⟶ b) (hE.rep_eq_eval (p.cons g)).symm) f
        exact (heq_of_eq hwr).trans (heq_of_eq (Bicategory.eqToHom_whiskerRight _ _))
      have hm : HEq ((eval a c).map (R.mulIso (R.rep (p.cons g)) f).hom)
          (𝟙 (R.rep (p.cons g) ≫ f)) := hE.map_mulIso_hom _ f
      refine (heq_comp (hE.obj_eq _) (by rw [hE.obj_eq]; rfl)
        ((hE.obj_eq ⟨@Quiver.Hom.toPath B inferInstance a c (R.rep ((p.cons g).cons f))⟩).trans
          (hE.mul_eq (R.rep (p.cons g)) f)) hw hm).trans ?_
      exact (eqToHom_comp_heq _ _).trans
        ((congr_arg_heq (fun x ↦ 𝟙 x)
          ((hE.mul_eq (R.rep (p.cons g)) f).symm.trans (hE.rep_eq_eval ((p.cons g).cons f)))).trans
          (eqToHom_heq_id_dom _ _ (hE.rep_eq_eval ((p.cons g).cons f)).symm).symm)

/-- Evaluating the recursive horizontal comparison isomorphism gives the equality transport
identifying the evaluated path with its representative. -/
theorem map_repIso_hom {a b : B} (p : Path a b) :
    (eval a b).map (R.repIso p).hom =
      eqToHom ((hE.obj_eq ⟨p⟩).trans ((hE.rep_eq_eval p).symm.trans
        (hE.obj_eq ⟨@Quiver.Hom.toPath B inferInstance a b (R.rep p)⟩).symm)) := by
  have h := (conj_eqToHom_iff_heq' ((eval a b).map (R.repIso p).hom)
    (eqToHom (hE.rep_eq_eval p).symm) (hE.obj_eq ⟨p⟩)
    ((hE.obj_eq ⟨@Quiver.Hom.toPath B inferInstance a b (R.rep p)⟩).symm :
      R.rep p = (eval a b).obj ⟨@Quiver.Hom.toPath B inferInstance a b (R.rep p)⟩)).mpr
    (hE.map_repIso_hom_heq p)
  exact h.trans ((eqToHom_trans_assoc _ _ _).trans (eqToHom_trans _ _))

/-- Evaluating the inverse recursive horizontal comparison isomorphism gives the reversed
equality transport. -/
theorem map_repIso_inv {a b : B} (p : Path a b) :
    (eval a b).map (R.repIso p).inv =
      eqToHom ((hE.obj_eq ⟨@Quiver.Hom.toPath B inferInstance a b (R.rep p)⟩).trans
        ((hE.rep_eq_eval p).trans (hE.obj_eq ⟨p⟩).symm)) := by
  have h : (eval a b).mapIso (R.repIso p) =
      eqToIso ((hE.obj_eq ⟨p⟩).trans ((hE.rep_eq_eval p).symm.trans
        (hE.obj_eq ⟨@Quiver.Hom.toPath B inferInstance a b (R.rep p)⟩).symm)) :=
    Iso.ext (hE.map_repIso_hom p)
  exact congrArg Iso.inv h

/-- Evaluating the right-associated reduction of a length-three horizontal path is
heterogeneously equal to the forward ambient associator. -/
theorem map_rightReductionIso_hom_heq {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq ((eval a d).map (R.rightReductionIso f g h).hom) (α_ f g h).hom := by
  rw [HorizontalRepresentation.rightReductionIso_hom]
  -- `edgeComp` on `pathCategory` reduces definitionally to `(D.hWhiskerLeft _).obj`.
  erw [(eval a d).map_comp]
  have hw : HEq ((eval a d).map ((D.hWhiskerLeft f.toPath).map (R.mulIso g h).hom))
      (α_ f g h).hom := by
    refine (hE.map_hWhiskerLeft f.toPath (R.mulIso g h).hom).trans ?_
    have h1 : eqToHom (hE.obj_eq ⟨g.toPath.cons h⟩).symm ≫ (eval b d).map (R.mulIso g h).hom ≫
        eqToHom (hE.obj_eq ⟨@Quiver.Hom.toPath B inferInstance b d (R.mul g h)⟩) =
        eqToHom (hE.mul_eq g h).symm :=
      eq_of_heq ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
        ((hE.map_mulIso_hom g h).trans (eqToHom_heq_id_dom _ _ (hE.mul_eq g h).symm).symm)))
    -- `edgeComp` on `pathCategory` reduces `g.toPath.comp h.toPath` to `g.toPath.cons h`.
    erw [h1, Path.whiskerLeftEval_def, Path.evalComp_cons_toPath_cons, Path.evalComp_toPath,
      Path.evalCons_cons]
    have h2 : f ◁ eqToHom (hE.mul_eq g h).symm =
        eqToHom (congrArg (f ≫ ·) (hE.mul_eq g h).symm) := by
      rw [Bicategory.whiskerLeft_eqToHom]
    -- Unfold `Quiver.Hom.toPath` in `f.toPath.eval` so `h2` and `Category.comp_id` match.
    erw [Iso.refl_inv, h2, Category.comp_id]
    exact comp_eqToHom_heq (α_ f g h).hom _
  have hm : HEq ((eval a d).map (R.mulIso f (R.mul g h)).hom)
      (𝟙 (f ≫ g ≫ h)) :=
    (hE.map_mulIso_hom f (R.mul g h)).trans (congr_arg_heq (fun x ↦ 𝟙 (f ≫ x)) (hE.mul_eq g h))
  exact (heq_comp (hE.obj_eq _) (by rw [hE.obj_eq]; exact congrArg (f ≫ ·) (hE.mul_eq g h))
    ((hE.obj_eq ⟨@Quiver.Hom.toPath B inferInstance a d (R.mul f (R.mul g h))⟩).trans
      ((hE.mul_eq f (R.mul g h)).trans (congrArg (f ≫ ·) (hE.mul_eq g h)))) hw hm).trans
    (heq_of_eq (Category.comp_id _))

/-- Evaluating the right-associated reduction of a length-three horizontal path gives the
ambient associator up to the evaluation and representation equalities. -/
theorem map_rightReductionIso {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (eval a d).mapIso (R.rightReductionIso f g h) =
      eqToIso (hE.obj_eq ⟨(f.toPath.cons g).cons h⟩) ≪≫
        α_ f g h ≪≫
        eqToIso ((congrArg (f ≫ ·) (hE.mul_eq g h).symm).trans
          ((hE.mul_eq f (R.mul g h)).symm.trans
            (hE.obj_eq ⟨@Quiver.Hom.toPath B inferInstance a d
              (R.mul f (R.mul g h))⟩).symm)) := by
  apply Iso.ext
  rw [Functor.mapIso_hom]
  simp only [Iso.trans_hom, eqToIso.hom]
  exact (conj_eqToHom_iff_heq' _ (α_ f g h).hom (hE.obj_eq ⟨(f.toPath.cons g).cons h⟩)
    ((congrArg (f ≫ ·) (hE.mul_eq g h).symm).trans
      ((hE.mul_eq f (R.mul g h)).symm.trans
        (hE.obj_eq ⟨@Quiver.Hom.toPath B inferInstance a d
          (R.mul f (R.mul g h))⟩).symm))).mpr (hE.map_rightReductionIso_hom_heq f g h)

end IsPathEvaluation

end IsPathEvaluation

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
