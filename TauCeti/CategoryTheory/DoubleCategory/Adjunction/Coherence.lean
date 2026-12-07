/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Boundary
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Right.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Right
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Pasting
public import TauCeti.CategoryTheory.Bicategory.Path.Bracketing

/-!
# Bracketing, triple pasting, and associator coherence for mates

In an arbitrary bicategory without strictness, the represented mates double isomorphism
commutes with length-three path reductions, arbitrary rebracketings in `FreeBicategory`,
triple horizontal and vertical pasting, middle-four grid interchange, and singleton
vertical globular conjugation.

For three consecutive horizontal generators, comparing the recursive left-associated
reduction with the right-associated reduction evaluates to the ambient associator;
applying `Prefunctor.rebracketIso` gives the corresponding boundary-change compatibility
for any formal bracketing. For three consecutive specified adjunctions, the same comparison
evaluates to the adjunction associator, whose right-adjoint component reverses the order
of factors. Taking mates also identifies both parenthesizations of triple pasting through
the double-category associativity axioms and preserves two-by-two grids via interchange.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3, Remark 3.5, and Example 3.10.
* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2.

Reuse Mathlib's `CategoryTheory.Bicategory.mateEquiv`, `conjugateEquiv`, and `Adj` (by
Yuma Mizuno and Joël Riou) and `Bicategory/Coherence` (by Yuma Mizuno and Junyan Xu).
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

/-! ### Length-three horizontal reductions, associator, and mates -/

namespace leftAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

private theorem horizontalEvaluation_hWhiskerRight {a b c : B}
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b} (α : p ⟶ q) (r : Path b c) :
    (horizontalEvaluation B a c).map (((leftAdjointDoubleCategory B).hWhiskerRight r).map α) =
      Path.whiskerRightEval ((horizontalEvaluation B a b).map α) r := by
  let hr : ((⟨b⟩ : (leftAdjointDoubleCategory B).HorizontalBicategory) ⟶ ⟨c⟩) := ⟨r⟩
  have hm := (pathEvaluation B).toPseudofunctor.map₂_whisker_right
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (f := p) (g := q) α hr
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at hm
  erw [Paths.whiskerRight_def, Paths.comp₂_def, Paths.comp₂_def, Paths.eqToHom_def rfl,
    Paths.eqToHom_def rfl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hm
  exact hm.trans rfl

private theorem horizontalEvaluation_hWhiskerLeft {a b c : B} (p : Path a b)
    {q r : (leftAdjointDoubleCategory B).HorizontalGlobular b c} (α : q ⟶ r) :
    (horizontalEvaluation B a c).map (((leftAdjointDoubleCategory B).hWhiskerLeft p).map α) =
      Path.whiskerLeftEval p ((horizontalEvaluation B b c).map α) := by
  let hp : ((⟨a⟩ : (leftAdjointDoubleCategory B).HorizontalBicategory) ⟶ ⟨b⟩) := ⟨p⟩
  have hm := (pathEvaluation B).toPseudofunctor.map₂_whisker_left
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) hp (g := q) (h := r) α
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at hm
  erw [Paths.whiskerLeft_def, Paths.comp₂_def, Paths.comp₂_def, Paths.eqToHom_def rfl,
    Paths.eqToHom_def rfl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hm
  exact hm.trans rfl

/-- Evaluating the recursive left reduction of a length-three horizontal path gives
the identity 2-cell on its left-associated composite. -/
theorem horizontalEvaluation_repIso_triple {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).mapIso
        ((horizontalRepresentation B).repIso ((f.toPath.cons g).cons h)) =
      Iso.refl ((f ≫ g) ≫ h) := by
  apply Iso.ext
  erw [Functor.mapIso_hom, HorizontalRepresentation.repIso_triple, Iso.trans_hom,
    Functor.map_comp, Functor.mapIso_hom, horizontalRepresentation_mulIso_hom,
    Category.comp_id, horizontalEvaluation_hWhiskerRight, horizontalRepresentation_mulIso_hom,
    Path.whiskerRightEval_def]
  have he : Path.evalComp (f.toPath.cons g) h.toPath = Iso.refl ((f ≫ g) ≫ h) :=
    (Path.evalComp_toPath (f.toPath.cons g) h).trans (Path.evalCons_cons f.toPath g h)
  have he' : Path.evalComp (f ≫ g).toPath h.toPath = Iso.refl ((f ≫ g) ≫ h) :=
    (Path.evalComp_toPath (f ≫ g).toPath h).trans (Path.evalCons_cons Path.nil (f ≫ g) h)
  erw [he, he', Iso.refl_hom, Iso.refl_inv, id_whiskerRight, Category.id_comp,
    Category.comp_id]
  rfl

/-- Evaluating the right-associated reduction of a length-three horizontal path gives
the ambient associator. -/
@[simp]
theorem horizontalEvaluation_rightReductionIso {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).mapIso
        ((horizontalRepresentation B).rightReductionIso f g h) =
      α_ f g h := by
  apply Iso.ext
  rw [Functor.mapIso_hom, HorizontalRepresentation.rightReductionIso_hom]
  erw [Functor.map_comp, horizontalRepresentation_mulIso_hom, Category.comp_id,
    horizontalEvaluation_hWhiskerLeft, horizontalRepresentation_mulIso_hom,
    Path.whiskerLeftEval_def]
  have he : Path.evalComp f.toPath (g.toPath.cons h) = α_ f g h := by
    apply Iso.ext
    simp [Path.evalComp_cons, Path.evalCons_nil, Quiver.Hom.toPath]
  have he' : Path.evalComp f.toPath (g ≫ h).toPath = Iso.refl (f ≫ g ≫ h) :=
    (Path.evalComp_toPath f.toPath (g ≫ h)).trans (Path.evalCons_cons Path.nil f (g ≫ h))
  erw [he, he', Iso.refl_inv, whiskerLeft_id, Category.comp_id, Category.comp_id]

private theorem cellEquiv_horizontalIso_hom {a b : B} {p q : Path a b}
    (e : (leftAdjointDoubleCategory B).HorizontalIso p q) :
    cellEquiv p q (@Path.nil B (adjunctionQuiver B) a)
        (@Path.nil B (adjunctionQuiver B) b) e.hom.cell =
      (ρ_ p.eval).hom ≫ (horizontalEvaluation B a b).map e.hom ≫ (λ_ q.eval).inv := by
  have hcb : (leftAdjointDoubleCategory B).changeBottom e
      ((leftAdjointDoubleCategory B).vId p) = e.hom.cell := by
    rw [StrictDoubleCategory.changeBottom_def]
    simp
  rw [← hcb, cellEquiv_changeBottom, cellEquiv_vId]
  erw [Category.assoc, ← Bicategory.leftUnitor_inv_naturality]
  rfl

/-- The horizontal associator square of `leftAdjointDoubleCategory B` evaluates to the
ambient associator flanked by the horizontal globular unitors. -/
theorem cellEquiv_horizontalAssociator_hom {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cellEquiv ((f ≫ g) ≫ h).toPath (f ≫ g ≫ h).toPath
        (@Path.nil B (adjunctionQuiver B) a) (@Path.nil B (adjunctionQuiver B) d)
        (((leftAdjointDoubleCategory B).singletonFunctor a d).map
          (@CategoryTheory.Bicategory.associator
            (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom).cell =
      (ρ_ ((f ≫ g) ≫ h)).hom ≫ (α_ f g h).hom ≫ (λ_ (f ≫ g ≫ h)).inv := by
  have hs := congrArg (fun e ↦ e.hom)
    ((horizontalRepresentation B).singletonFunctor_mapIso_associator f g h)
  have hev := congrArg (fun α ↦ (horizontalEvaluation B a d).map α) hs
  conv at hev =>
    rhs
    rw [Iso.trans_hom, Iso.symm_hom]
    erw [Functor.map_comp, ← Functor.mapIso_inv, ← Functor.mapIso_hom,
      horizontalEvaluation_repIso_triple, horizontalEvaluation_rightReductionIso]
  erw [Functor.mapIso_hom] at hev
  erw [Iso.refl_inv, Category.id_comp] at hev
  have hc := cellEquiv_horizontalIso_hom
    (((leftAdjointDoubleCategory B).singletonFunctor a d).mapIso
      (@CategoryTheory.Bicategory.associator
        (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h))
  erw [Functor.mapIso_hom, hev] at hc
  exact hc

/-- Changing the top length-three path along `rightReductionIso` acts by the inverse
ambient associator whiskered by the evaluated right adjoint. -/
theorem cellEquiv_changeTop_rightReductionIso {a b c d e g : B}
    {f : a ⟶ b} {k : b ⟶ c} {h : c ⟶ d} {q : Path e g}
    {l : @Path B (adjunctionQuiver B) a e} {r : @Path B (adjunctionQuiver B) d g}
    (α : (leftAdjointDoubleCategory B).Cell ((f.toPath.cons k).cons h) q l r) :
    cellEquiv (f ≫ k ≫ h).toPath q l r
        ((leftAdjointDoubleCategory B).changeTop
          ((horizontalRepresentation B).rightReductionIso f k h) α) =
      (α_ f k h).inv ▷ r.evalAdjunction.l ≫
        cellEquiv ((f.toPath.cons k).cons h) q l r α := by
  erw [cellEquiv_changeTop, ← Functor.mapIso_inv, horizontalEvaluation_rightReductionIso]
  rfl

/-- Changing the bottom length-three path along `rightReductionIso` acts by the forward
ambient associator whiskered on the left by the evaluated left adjoint. -/
theorem cellEquiv_changeBottom_rightReductionIso {a b c d e g : B}
    {p : Path a b} {f : e ⟶ c} {k : c ⟶ d} {h : d ⟶ g}
    {l : @Path B (adjunctionQuiver B) a e} {r : @Path B (adjunctionQuiver B) b g}
    (α : (leftAdjointDoubleCategory B).Cell p ((f.toPath.cons k).cons h) l r) :
    cellEquiv p (f ≫ k ≫ h).toPath l r
        ((leftAdjointDoubleCategory B).changeBottom
          ((horizontalRepresentation B).rightReductionIso f k h) α) =
      cellEquiv p ((f.toPath.cons k).cons h) l r α ≫
        l.evalAdjunction.l ◁ (α_ f k h).hom := by
  erw [cellEquiv_changeBottom, ← Functor.mapIso_hom, horizontalEvaluation_rightReductionIso]
  rfl

/-! ### General change of bracketing (`Prefunctor.rebracketIso`) -/

/-- Lift a canonical rebracketing isomorphism between formal composites in `FreeBicategory B`
to a horizontal globular isomorphism between their evaluated singleton paths. -/
def rebracketHorizontalIso {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    (leftAdjointDoubleCategory B).HorizontalIso
      (FreeBicategory.liftHom (Prefunctor.id B) f).toPath
      (FreeBicategory.liftHom (Prefunctor.id B) f').toPath :=
  (fullyFaithfulHorizontalEvaluation B ((Prefunctor.id B).obj a)
      ((Prefunctor.id B).obj b)).preimageIso
    (Prefunctor.rebracketIso (Prefunctor.id B) hf)

/-- Evaluating a lifted rebracketing isomorphism recovers `Prefunctor.rebracketIso`. -/
@[simp]
theorem horizontalEvaluation_rebracketHorizontalIso {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    (horizontalEvaluation B ((Prefunctor.id B).obj a)
        ((Prefunctor.id B).obj b)).mapIso (rebracketHorizontalIso hf) =
      Prefunctor.rebracketIso (Prefunctor.id B) hf :=
  Iso.ext ((fullyFaithfulHorizontalEvaluation B ((Prefunctor.id B).obj a)
    ((Prefunctor.id B).obj b)).map_preimage _)

/-- On a length-three formal composite, the lifted rebracketing isomorphism is the singleton
image of the horizontal generator associator. -/
theorem rebracketHorizontalIso_assoc {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    rebracketHorizontalIso (B := B) (a := FreeBicategory.of.obj a)
        (b := FreeBicategory.of.obj d)
        (f := (FreeBicategory.Hom.of f ≫ FreeBicategory.Hom.of g) ≫ FreeBicategory.Hom.of h)
        (f' := FreeBicategory.Hom.of f ≫ (FreeBicategory.Hom.of g ≫ FreeBicategory.Hom.of h))
        rfl =
      ((leftAdjointDoubleCategory B).singletonFunctor a d).mapIso
        (@CategoryTheory.Bicategory.associator
          (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h) := by
  apply Iso.ext
  apply (fullyFaithfulHorizontalEvaluation B a d).map_injective
  erw [← Functor.mapIso_hom, ← Functor.mapIso_hom,
    horizontalEvaluation_rebracketHorizontalIso, Prefunctor.rebracketIso_assoc]
  erw [HorizontalRepresentation.singletonFunctor_mapIso_associator, Functor.mapIso_trans,
    Functor.mapIso_symm, horizontalEvaluation_repIso_triple,
    horizontalEvaluation_rightReductionIso, Iso.refl_symm, Iso.refl_trans]
  rfl

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Taking mates carries the left-adjoint horizontal right reduction of a length-three path
to the right-adjoint horizontal right reduction. -/
theorem mates_map_horizontalRightReductionIso {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor a d).mapIso
        ((leftAdjointDoubleCategory.horizontalRepresentation B).rightReductionIso f g h) =
      (rightAdjointDoubleCategory.horizontalRepresentation B).rightReductionIso f g h := by
  apply Iso.ext
  erw [Functor.mapIso_hom, HorizontalRepresentation.rightReductionIso_hom, Functor.map_comp,
    HorizontalRepresentation.rightReductionIso_hom]
  apply HorizontalGlobular.hom_ext
  erw [HorizontalGlobular.comp_cell, HorizontalGlobular.comp_cell,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    hWhiskerLeft_map_cell, hWhiskerLeft_map_cell,
    (matesDoubleIso B).hom.map_hComp, (matesDoubleIso B).hom.map_vId]
  rfl

/-- Taking mates sends the length-three horizontal associator cell of `L(B)` to that
of `R(B)`. -/
theorem mates_map_horizontalAssociator_hom {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory B).singletonFunctor a d).map
          (@CategoryTheory.Bicategory.associator
            (leftAdjointDoubleCategory.horizontalRepresentation B).GeneratorBicategory _
            ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom).cell =
      (((rightAdjointDoubleCategory B).singletonFunctor a d).map
        (@CategoryTheory.Bicategory.associator
          (rightAdjointDoubleCategory.horizontalRepresentation B).GeneratorBicategory _
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom).cell := by
  have h1 := congrArg (fun e ↦ ((matesDoubleIso B).hom.horizontalGlobularFunctor a d).map e.hom)
    ((leftAdjointDoubleCategory.horizontalRepresentation B).singletonFunctor_mapIso_associator
      f g h)
  have h2 := congrArg (fun e ↦ e.hom)
    ((rightAdjointDoubleCategory.horizontalRepresentation B).singletonFunctor_mapIso_associator
      f g h)
  have hrep := (representedMatesDoubleIso B).hom.horizontal.map_repIso ((f.toPath.cons g).cons h)
  have he : ((matesDoubleIso B).hom.horizontalGlobularFunctor a d).map
      ((leftAdjointDoubleCategory.horizontalRepresentation B).repIso
        ((f.toPath.cons g).cons h)).inv =
      ((rightAdjointDoubleCategory.horizontalRepresentation B).repIso
        ((f.toPath.cons g).cons h)).inv := by
    have hi := congrArg Iso.inv hrep
    erw [Functor.mapIso_inv, Iso.trans_inv, eqToIso.inv, eqToHom_refl,
      Category.id_comp] at hi
    exact hi
  have hrm := congrArg (fun e ↦ e.hom) (mates_map_horizontalRightReductionIso f g h)
  erw [Functor.mapIso_hom] at h1 h2 hrm
  have h1' : ((matesDoubleIso B).hom.horizontalGlobularFunctor a d).map
      (((leftAdjointDoubleCategory B).singletonFunctor a d).map
        (@CategoryTheory.Bicategory.associator
          (leftAdjointDoubleCategory.horizontalRepresentation B).GeneratorBicategory _
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom) =
      ((rightAdjointDoubleCategory.horizontalRepresentation B).repIso
        ((f.toPath.cons g).cons h)).inv ≫
        ((rightAdjointDoubleCategory.horizontalRepresentation B).rightReductionIso f g h).hom := by
    refine h1.trans ?_
    rw [Iso.trans_hom, Iso.symm_hom]
    erw [Functor.map_comp, he, hrm]
    rfl
  rw [Iso.trans_hom, Iso.symm_hom] at h2
  exact congrArg HorizontalGlobular.Hom.cell (h1'.trans h2.symm)

/-- The length-three horizontal associator cell in `R(B)` is the ambient associator
flanked by the horizontal globular unitors. -/
theorem horizontalAssociator_hom_eq {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (((rightAdjointDoubleCategory B).singletonFunctor a d).map
        (@CategoryTheory.Bicategory.associator
          (rightAdjointDoubleCategory.horizontalRepresentation B).GeneratorBicategory _
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom).cell =
      (λ_ ((f ≫ g) ≫ h)).hom ≫ (α_ f g h).hom ≫ (ρ_ (f ≫ g ≫ h)).inv := by
  erw [← mates_map_horizontalAssociator_hom, mates_map,
    leftAdjointDoubleCategory.cellEquiv_horizontalAssociator_hom]
  exact (mateEquiv_adjunction_id (α_ f g h).hom).trans rfl

/-- Changing a length-three top path via `rightReductionIso` commutes with taking mates. -/
theorem mates_map_changeTop_rightReductionIso {a b c d e g : B}
    {f : a ⟶ b} {k : b ⟶ c} {h : c ⟶ d} {q : Path e g}
    {l : @Path B (adjunctionQuiver B) a e} {r : @Path B (adjunctionQuiver B) d g}
    (α : (leftAdjointDoubleCategory B).Cell ((f.toPath.cons k).cons h) q l r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeTop
          ((leftAdjointDoubleCategory.horizontalRepresentation B).rightReductionIso f k h) α) =
      l.evalAdjunction.r ◁ (α_ f k h).inv ≫ (matesDoubleIso B).hom.map α := by
  erw [mates_map_changeTop, ← Functor.mapIso_inv,
    leftAdjointDoubleCategory.horizontalEvaluation_rightReductionIso]
  rfl

/-- Changing a length-three bottom path via `rightReductionIso` commutes with taking mates. -/
theorem mates_map_changeBottom_rightReductionIso {a b c d e g : B}
    {p : Path a b} {f : e ⟶ c} {k : c ⟶ d} {h : d ⟶ g}
    {l : @Path B (adjunctionQuiver B) a e} {r : @Path B (adjunctionQuiver B) b g}
    (α : (leftAdjointDoubleCategory B).Cell p ((f.toPath.cons k).cons h) l r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeBottom
          ((leftAdjointDoubleCategory.horizontalRepresentation B).rightReductionIso f k h) α) =
      (matesDoubleIso B).hom.map α ≫ (α_ f k h).hom ▷ r.evalAdjunction.r := by
  erw [mates_map_changeBottom, ← Functor.mapIso_hom,
    leftAdjointDoubleCategory.horizontalEvaluation_rightReductionIso]
  rfl

/-- Changing a top path along an arbitrary `Prefunctor.rebracketIso` commutes with taking
mates. -/
theorem mates_map_changeTop_rebracketHorizontalIso {a b : FreeBicategory B} {c d : B}
    {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    {q : Path c d}
    {l : @Path B (adjunctionQuiver B) ((Prefunctor.id B).obj a) c}
    {r : @Path B (adjunctionQuiver B) ((Prefunctor.id B).obj b) d}
    (α : (leftAdjointDoubleCategory B).Cell
      (FreeBicategory.liftHom (Prefunctor.id B) f).toPath q l r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeTop
          (leftAdjointDoubleCategory.rebracketHorizontalIso hf) α) =
      l.evalAdjunction.r ◁ (Prefunctor.rebracketIso (Prefunctor.id B) hf).inv ≫
        (matesDoubleIso B).hom.map α := by
  erw [mates_map_changeTop, ← Functor.mapIso_inv,
    leftAdjointDoubleCategory.horizontalEvaluation_rebracketHorizontalIso]
  rfl

/-- Changing a bottom path along an arbitrary `Prefunctor.rebracketIso` commutes with
taking mates. -/
theorem mates_map_changeBottom_rebracketHorizontalIso {a b : B} {c d : FreeBicategory B}
    {p : Path a b} {g g' : c ⟶ d}
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g')
    {l : @Path B (adjunctionQuiver B) a ((Prefunctor.id B).obj c)}
    {r : @Path B (adjunctionQuiver B) b ((Prefunctor.id B).obj d)}
    (α : (leftAdjointDoubleCategory B).Cell p
      (FreeBicategory.liftHom (Prefunctor.id B) g).toPath l r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeBottom
          (leftAdjointDoubleCategory.rebracketHorizontalIso hg) α) =
      (matesDoubleIso B).hom.map α ≫
        (Prefunctor.rebracketIso (Prefunctor.id B) hg).hom ▷ r.evalAdjunction.r := by
  erw [mates_map_changeBottom, ← Functor.mapIso_hom,
    leftAdjointDoubleCategory.horizontalEvaluation_rebracketHorizontalIso]
  rfl

/-- Simultaneously rebracketing both horizontal boundaries of a left-adjoint square
commutes with taking mates, in an arbitrary bicategory without strictness. -/
theorem mates_map_changeBottom_changeTop_rebracketHorizontalIso
    {a b c d : FreeBicategory B}
    {f f' : a ⟶ b} {g g' : c ⟶ d}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g')
    {l : @Path B (adjunctionQuiver B) ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj c)}
    {r : @Path B (adjunctionQuiver B) ((Prefunctor.id B).obj b) ((Prefunctor.id B).obj d)}
    (α : (leftAdjointDoubleCategory B).Cell
      (FreeBicategory.liftHom (Prefunctor.id B) f).toPath
      (FreeBicategory.liftHom (Prefunctor.id B) g).toPath l r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeBottom
          (leftAdjointDoubleCategory.rebracketHorizontalIso hg)
          ((leftAdjointDoubleCategory B).changeTop
            (leftAdjointDoubleCategory.rebracketHorizontalIso hf) α)) =
      l.evalAdjunction.r ◁ (Prefunctor.rebracketIso (Prefunctor.id B) hf).inv ≫
        (matesDoubleIso B).hom.map α ≫
          (Prefunctor.rebracketIso (Prefunctor.id B) hg).hom ▷ r.evalAdjunction.r := by
  erw [mates_map_changeBottom_rebracketHorizontalIso,
    mates_map_changeTop_rebracketHorizontalIso, Category.assoc]
  rfl

end rightAdjointDoubleCategory

/-! ### Length-three vertical reductions, adjunction associator, and mates -/

namespace leftAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Evaluating the recursive left reduction of a length-three vertical path of specified
adjunctions gives the identity conjugate pair in the 2-cell dual. -/
theorem verticalEvaluation_repIso_triple {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    (verticalEvaluation B a d).mapIso
        ((verticalRepresentation B).repIso
          (@Path.cons B (adjunctionQuiver B) _ _ _
            (@Path.cons B (adjunctionQuiver B) _ _ _
              (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁) F₂) F₃)) =
      Iso.refl (Opposite.op ((F₁ ≫ F₂) ≫ F₃ : (⟨a⟩ : Adj B) ⟶ ⟨d⟩)) := by
  apply Iso.ext
  apply Quiver.Hom.unop_inj
  have hwh : ((leftAdjointDoubleCategory B).transpose.hWhiskerRight
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₃)).map
        ((verticalRepresentation B).mulIso F₁ F₂).hom =
      (leftAdjointDoubleCategory B).transpose.hCompFunctor.map
        (Prod.mkHom ((verticalRepresentation B).mulIso F₁ F₂).hom
          (𝟙 ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₃⟩)) := rfl
  have hv := verticalEvaluation_vComp (B := B)
    (l := ⟨@Path.cons B (adjunctionQuiver B) _ _ _
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁) F₂⟩)
    (r := ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ (F₁ ≫ F₂ : (⟨a⟩ : Adj B) ⟶ ⟨c⟩)⟩)
    (l' := ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₃⟩)
    (r' := ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₃⟩)
    ((verticalRepresentation B).mulIso F₁ F₂).hom
    (𝟙 _)
  erw [verticalRepresentation_mulIso_hom, (verticalEvaluation B c d).map_id, unop_id,
    id_whiskerRight, whiskerLeft_id, Category.id_comp] at hv
  have he : Path.evalAdjunctionComp
      (@Path.cons B (adjunctionQuiver B) _ _ _
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁) F₂)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₃) =
      Iso.refl ((F₁ ≫ F₂) ≫ F₃ : (⟨a⟩ : Adj B) ⟶ ⟨d⟩) :=
    Path.evalAdjunctionComp_cons_toPath _ F₂ F₃
  have he' : Path.evalAdjunctionComp
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ (F₁ ≫ F₂ : (⟨a⟩ : Adj B) ⟶ ⟨c⟩))
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₃) =
      Iso.refl ((F₁ ≫ F₂) ≫ F₃ : (⟨a⟩ : Adj B) ⟶ ⟨d⟩) :=
    (Path.evalAdjunctionComp_cons_toPath (@Path.nil B (adjunctionQuiver B) a)
      ((F₁ ≫ F₂ : (⟨a⟩ : Adj B) ⟶ ⟨c⟩) : Adj.Hom a c) F₃).trans rfl
  erw [he, he', Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.id_comp] at hv
  erw [Functor.mapIso_hom, HorizontalRepresentation.repIso_triple, Iso.trans_hom,
    Functor.map_comp, unop_comp, Functor.mapIso_hom, verticalRepresentation_mulIso_hom,
    unop_id, Category.id_comp, hwh]
  exact hv

private theorem evalAdjunctionComp_singleton_pair {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    Path.evalAdjunctionComp
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁)
      (@Path.cons B (adjunctionQuiver B) _ _ _
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₂) F₃) =
      @CategoryTheory.Bicategory.associator (Adj B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃ := by
  apply Iso.ext
  have ha := Path.evalAdjunctionComp_assoc_hom
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁)
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₂)
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₃)
  erw [Path.evalAdjunctionComp_cons_toPath, Path.evalAdjunctionComp_cons_toPath,
    Path.evalAdjunctionComp_cons_toPath, Iso.refl_hom, eqToHom_refl, id_whiskerRight,
    whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id] at ha
  exact ha.trans rfl

/-- Evaluating the right-associated reduction of a length-three vertical path of specified
adjunctions gives the reversed adjunction associator in the 2-cell dual. -/
@[simp]
theorem verticalEvaluation_rightReductionIso {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    (verticalEvaluation B a d).mapIso
        ((verticalRepresentation B).rightReductionIso F₁ F₂ F₃) =
      (@CategoryTheory.Bicategory.associator (Adj B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).symm.op := by
  apply Iso.ext
  apply Quiver.Hom.unop_inj
  have hwh : ((leftAdjointDoubleCategory B).transpose.hWhiskerLeft
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁)).map
        ((verticalRepresentation B).mulIso F₂ F₃).hom =
      (leftAdjointDoubleCategory B).transpose.hCompFunctor.map
        (Prod.mkHom (𝟙 ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁⟩)
          ((verticalRepresentation B).mulIso F₂ F₃).hom) := rfl
  have hv := verticalEvaluation_vComp (B := B)
    (l := ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁⟩)
    (r := ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁⟩)
    (l' := ⟨@Path.cons B (adjunctionQuiver B) _ _ _
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₂) F₃⟩)
    (r' := ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ (F₂ ≫ F₃ : (⟨b⟩ : Adj B) ⟶ ⟨d⟩)⟩)
    (𝟙 _)
    ((verticalRepresentation B).mulIso F₂ F₃).hom
  erw [verticalRepresentation_mulIso_hom, (verticalEvaluation B a b).map_id, unop_id,
    id_whiskerRight, whiskerLeft_id, Category.id_comp] at hv
  have he : Path.evalAdjunctionComp
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ (F₂ ≫ F₃ : (⟨b⟩ : Adj B) ⟶ ⟨d⟩)) =
      Iso.refl (F₁ ≫ (F₂ ≫ F₃) : (⟨a⟩ : Adj B) ⟶ ⟨d⟩) :=
    (Path.evalAdjunctionComp_cons_toPath (@Path.nil B (adjunctionQuiver B) a) F₁
      ((F₂ ≫ F₃ : (⟨b⟩ : Adj B) ⟶ ⟨d⟩) : Adj.Hom b d)).trans rfl
  erw [he, evalAdjunctionComp_singleton_pair, Iso.refl_hom, Category.id_comp,
    Category.id_comp] at hv
  erw [Functor.mapIso_hom, HorizontalRepresentation.rightReductionIso_hom,
    Functor.map_comp, unop_comp, verticalRepresentation_mulIso_hom, unop_id, Category.id_comp,
    hwh]
  exact hv.trans rfl

/-- The reversed left component of the vertical associator cell of `L(B)` on three
specified adjunctions is the inverse ambient associator on their left adjoints. -/
theorem verticalCellEquiv_verticalAssociator_hom {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    verticalCellEquiv
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((F₁ ≫ F₂) ≫ F₃ : (⟨a⟩ : Adj B) ⟶ ⟨d⟩))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ (F₁ ≫ (F₂ ≫ F₃) : (⟨a⟩ : Adj B) ⟶ ⟨d⟩))
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a d).map
          (@CategoryTheory.Bicategory.associator
            (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom).cell =
      (α_ F₁.l F₂.l F₃.l).inv := by
  have hs := congrArg (fun e ↦ e.hom)
    ((verticalRepresentation B).singletonFunctor_mapIso_associator F₁ F₂ F₃)
  have hev := congrArg (fun α ↦ ((verticalEvaluation B a d).map α).unop.τl) hs
  conv at hev =>
    rhs
    rw [Iso.trans_hom, Iso.symm_hom]
    erw [Functor.map_comp, unop_comp, Adj.comp_τl,
      ← Functor.mapIso_inv, ← Functor.mapIso_hom,
      verticalEvaluation_repIso_triple, verticalEvaluation_rightReductionIso]
  erw [Functor.mapIso_hom] at hev
  erw [Iso.refl_inv, Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op,
    Adj.associator_inv_τl] at hev
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply] at *
  erw [hev, unop_id, Adj.id_τl, Category.comp_id]

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Taking mates carries the left-adjoint vertical right reduction of three specified
adjunctions to the right-adjoint vertical right reduction. -/
theorem mates_map_verticalRightReductionIso {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    ((matesDoubleIso B).hom.verticalGlobularFunctor a d).mapIso
        ((leftAdjointDoubleCategory.verticalRepresentation B).rightReductionIso F₁ F₂ F₃) =
      (rightAdjointDoubleCategory.verticalRepresentation B).rightReductionIso F₁ F₂ F₃ := by
  apply Iso.ext
  erw [Functor.mapIso_hom, HorizontalRepresentation.rightReductionIso_hom, Functor.map_comp,
    HorizontalRepresentation.rightReductionIso_hom]
  apply HorizontalGlobular.hom_ext
  erw [HorizontalGlobular.comp_cell, HorizontalGlobular.comp_cell,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    hWhiskerLeft_map_cell, hWhiskerLeft_map_cell,
    (matesDoubleIso B).hom.transpose.map_hComp, (matesDoubleIso B).hom.transpose.map_vId]
  rfl

/-- Taking mates sends the length-three vertical associator cell of `L(B)` to that
of `R(B)`. -/
theorem mates_map_verticalAssociator_hom {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a d).map
          (@CategoryTheory.Bicategory.associator
            (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
            ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom).cell =
      (((rightAdjointDoubleCategory B).transpose.singletonFunctor a d).map
        (@CategoryTheory.Bicategory.associator
          (rightAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom).cell := by
  let p₃ := @Path.cons B (adjunctionQuiver B) _ _ _
    (@Path.cons B (adjunctionQuiver B) _ _ _
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁) F₂) F₃
  have h1 := congrArg (fun e ↦ ((matesDoubleIso B).hom.verticalGlobularFunctor a d).map e.hom)
    ((leftAdjointDoubleCategory.verticalRepresentation B).singletonFunctor_mapIso_associator
      F₁ F₂ F₃)
  have h2 := congrArg (fun e ↦ e.hom)
    ((rightAdjointDoubleCategory.verticalRepresentation B).singletonFunctor_mapIso_associator
      F₁ F₂ F₃)
  have hrep := (representedMatesDoubleIso B).hom.vertical.map_repIso p₃
  have he : ((matesDoubleIso B).hom.verticalGlobularFunctor a d).map
      ((leftAdjointDoubleCategory.verticalRepresentation B).repIso p₃).inv =
      ((rightAdjointDoubleCategory.verticalRepresentation B).repIso p₃).inv := by
    have hi := congrArg Iso.inv hrep
    erw [Functor.mapIso_inv, Iso.trans_inv, eqToIso.inv, eqToHom_refl,
      Category.id_comp] at hi
    exact hi
  have hrm := congrArg (fun e ↦ e.hom) (mates_map_verticalRightReductionIso F₁ F₂ F₃)
  erw [Functor.mapIso_hom] at h1 h2 hrm
  have h1' : ((matesDoubleIso B).hom.verticalGlobularFunctor a d).map
      (((leftAdjointDoubleCategory B).transpose.singletonFunctor a d).map
        (@CategoryTheory.Bicategory.associator
          (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom) =
      ((rightAdjointDoubleCategory.verticalRepresentation B).repIso p₃).inv ≫
        ((rightAdjointDoubleCategory.verticalRepresentation B).rightReductionIso
          F₁ F₂ F₃).hom := by
    refine h1.trans ?_
    rw [Iso.trans_hom, Iso.symm_hom]
    erw [Functor.map_comp, he, hrm]
    rfl
  rw [Iso.trans_hom, Iso.symm_hom] at h2
  exact congrArg HorizontalGlobular.Hom.cell (h1'.trans h2.symm)

/-- The length-three vertical associator cell in `R(B)` evaluates to the inverse ambient
associator of the reversed right adjoints, flanked by the vertical globular unitors. -/
theorem verticalAssociator_hom_eq {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    (((rightAdjointDoubleCategory B).transpose.singletonFunctor a d).map
        (@CategoryTheory.Bicategory.associator
          (rightAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom).cell =
      (ρ_ ((F₁ ≫ F₂) ≫ F₃ : (⟨a⟩ : Adj B) ⟶ ⟨d⟩).r).hom ≫
        (α_ F₃.r F₂.r F₁.r).inv ≫
        (λ_ (F₁ ≫ (F₂ ≫ F₃) : (⟨a⟩ : Adj B) ⟶ ⟨d⟩).r).inv := by
  erw [← mates_map_verticalAssociator_hom]
  apply (verticalCellEquiv
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
      ((F₁ ≫ F₂) ≫ F₃ : (⟨a⟩ : Adj B) ⟶ ⟨d⟩))
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
      (F₁ ≫ (F₂ ≫ F₃) : (⟨a⟩ : Adj B) ⟶ ⟨d⟩))).injective
  erw [verticalCellEquiv_mates_map,
    leftAdjointDoubleCategory.verticalCellEquiv_verticalAssociator_hom,
    (Adj.Hom₂.conjugateEquiv_τl
      (@CategoryTheory.Bicategory.associator (Adj B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).inv).trans
      (Adj.associator_inv_τr F₁ F₂ F₃),
    verticalCellEquiv_apply]
  dsimp only [Quiver.Hom.toPath, Path.evalAdjunction]
  simp

/-- Changing a length-three left adjunction path via `verticalRepresentation.rightReductionIso`
commutes with taking mates, acting by the right-adjoint associator. -/
theorem mates_map_changeLeft_verticalRightReductionIso {a b c k e g : B}
    {p : Path a b} {q : Path e g}
    (F₁ : Adj.Hom a c) (F₂ : Adj.Hom c k) (F₃ : Adj.Hom k e)
    {r : @Path B (adjunctionQuiver B) b g}
    (α : (leftAdjointDoubleCategory B).Cell p q
      (@Path.cons B (adjunctionQuiver B) _ _ _
        (@Path.cons B (adjunctionQuiver B) _ _ _
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁) F₂) F₃) r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeLeft
          ((leftAdjointDoubleCategory.verticalRepresentation B).rightReductionIso F₁ F₂ F₃) α) =
      (α_ F₃.r F₂.r F₁.r).hom ▷ p.eval ≫ (matesDoubleIso B).hom.map α := by
  have hinv : ((leftAdjointDoubleCategory.verticalEvaluation B a e).mapIso
      ((leftAdjointDoubleCategory.verticalRepresentation B).rightReductionIso
        F₁ F₂ F₃)).inv.unop.τr =
      (α_ F₃.r F₂.r F₁.r).hom := by
    have h := congrArg (fun iso ↦ iso.inv.unop.τr)
      (leftAdjointDoubleCategory.verticalEvaluation_rightReductionIso F₁ F₂ F₃)
    erw [Iso.op_inv, Quiver.Hom.unop_op, Iso.symm_inv, Adj.associator_hom_τr] at h
    exact h
  erw [mates_map_changeLeft, ← Functor.mapIso_inv, hinv]
  rfl

/-- Changing a length-three right adjunction path via `verticalRepresentation.rightReductionIso`
commutes with taking mates, acting by the inverse right-adjoint associator. -/
theorem mates_map_changeRight_verticalRightReductionIso {a b c k e g : B}
    {p : Path a b} {q : Path e g}
    {l : @Path B (adjunctionQuiver B) a e}
    (F₁ : Adj.Hom b c) (F₂ : Adj.Hom c k) (F₃ : Adj.Hom k g)
    (α : (leftAdjointDoubleCategory B).Cell p q l
      (@Path.cons B (adjunctionQuiver B) _ _ _
        (@Path.cons B (adjunctionQuiver B) _ _ _
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁) F₂) F₃)) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeRight
          ((leftAdjointDoubleCategory.verticalRepresentation B).rightReductionIso F₁ F₂ F₃) α) =
      (matesDoubleIso B).hom.map α ≫ q.eval ◁ (α_ F₃.r F₂.r F₁.r).inv := by
  have hhom : ((leftAdjointDoubleCategory.verticalEvaluation B b g).mapIso
      ((leftAdjointDoubleCategory.verticalRepresentation B).rightReductionIso
        F₁ F₂ F₃)).hom.unop.τr =
      (α_ F₃.r F₂.r F₁.r).inv := by
    have h := congrArg (fun iso ↦ iso.hom.unop.τr)
      (leftAdjointDoubleCategory.verticalEvaluation_rightReductionIso F₁ F₂ F₃)
    erw [Iso.op_hom, Quiver.Hom.unop_op, Iso.symm_hom, Adj.associator_inv_τr] at h
    exact h
  erw [mates_map_changeRight, ← Functor.mapIso_hom, hhom]
  rfl

/-! ### Triple pasting and middle-four grid interchange -/

/-- Triple horizontal pasting respects path associativity under taking mates. -/
theorem mates_map_hComp_hComp_cast {a b c d e f g h : B}
    {p : Path a b} {q : Path b c} {r : Path c d}
    {p' : Path e f} {q' : Path f g} {r' : Path g h}
    {l : @Path B (adjunctionQuiver B) a e} {m : @Path B (adjunctionQuiver B) b f}
    {n : @Path B (adjunctionQuiver B) c g} {t : @Path B (adjunctionQuiver B) d h}
    (α : (leftAdjointDoubleCategory B).Cell p p' l m)
    (β : (leftAdjointDoubleCategory B).Cell q q' m n)
    (γ : (leftAdjointDoubleCategory B).Cell r r' n t) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory B).hComp
          ((leftAdjointDoubleCategory B).hComp α β) γ).cast
          (Path.comp_assoc p q r) (Path.comp_assoc p' q' r') rfl rfl) =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).hComp α ((leftAdjointDoubleCategory B).hComp β γ)) := by
  congr 1
  exact eq_of_heq ((DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((heq_of_eq ((leftAdjointDoubleCategory B).hComp_assoc α β γ)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..)))

/-- In `R(B)`, triple horizontal pasting is invariant under reassociating the three path
boundaries and expands through `Quiver.Path.evalComp_assoc_hom`. -/
theorem hComp_hComp_eq_evalComp {a b c d e f g h : B}
    {p : Path a b} {q : Path b c} {r : Path c d}
    {p' : Path e f} {q' : Path f g} {r' : Path g h}
    {l : @Path B (adjunctionQuiver B) a e} {m : @Path B (adjunctionQuiver B) b f}
    {n : @Path B (adjunctionQuiver B) c g} {t : @Path B (adjunctionQuiver B) d h}
    (α : (rightAdjointDoubleCategory B).Cell p p' l m)
    (β : (rightAdjointDoubleCategory B).Cell q q' m n)
    (γ : (rightAdjointDoubleCategory B).Cell r r' n t) :
    ((rightAdjointDoubleCategory B).hComp
        ((rightAdjointDoubleCategory B).hComp α β) γ).cast
        (Path.comp_assoc p q r) (Path.comp_assoc p' q' r') rfl rfl =
      (rightAdjointDoubleCategory B).hComp α
        ((rightAdjointDoubleCategory B).hComp β γ) :=
  eq_of_heq ((DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((heq_of_eq ((rightAdjointDoubleCategory B).hComp_assoc α β γ)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..)))

/-- Triple vertical pasting respects path associativity under taking mates. -/
theorem mates_map_vComp_vComp_cast {a b c d e f g h : B}
    {p : Path a b} {q : Path c d} {r : Path e f} {s : Path g h}
    {l₁ : @Path B (adjunctionQuiver B) a c} {l₂ : @Path B (adjunctionQuiver B) c e}
    {l₃ : @Path B (adjunctionQuiver B) e g}
    {r₁ : @Path B (adjunctionQuiver B) b d} {r₂ : @Path B (adjunctionQuiver B) d f}
    {r₃ : @Path B (adjunctionQuiver B) f h}
    (α : (leftAdjointDoubleCategory B).Cell p q l₁ r₁)
    (β : (leftAdjointDoubleCategory B).Cell q r l₂ r₂)
    (γ : (leftAdjointDoubleCategory B).Cell r s l₃ r₃) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory B).vComp
          ((leftAdjointDoubleCategory B).vComp α β) γ).cast
          rfl rfl
          (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ l₁ l₂ l₃)
          (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ r₁ r₂ r₃)) =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).vComp α ((leftAdjointDoubleCategory B).vComp β γ)) := by
  congr 1
  exact eq_of_heq ((DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((heq_of_eq ((leftAdjointDoubleCategory B).vComp_assoc α β γ)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..)))

/-- In `R(B)`, triple vertical pasting is invariant under reassociating the vertical
adjunction paths. -/
theorem vComp_vComp_eq_evalAdjunctionComp {a b c d e f g h : B}
    {p : Path a b} {q : Path c d} {r : Path e f} {s : Path g h}
    {l₁ : @Path B (adjunctionQuiver B) a c} {l₂ : @Path B (adjunctionQuiver B) c e}
    {l₃ : @Path B (adjunctionQuiver B) e g}
    {r₁ : @Path B (adjunctionQuiver B) b d} {r₂ : @Path B (adjunctionQuiver B) d f}
    {r₃ : @Path B (adjunctionQuiver B) f h}
    (α : (rightAdjointDoubleCategory B).Cell p q l₁ r₁)
    (β : (rightAdjointDoubleCategory B).Cell q r l₂ r₂)
    (γ : (rightAdjointDoubleCategory B).Cell r s l₃ r₃) :
    ((rightAdjointDoubleCategory B).vComp
        ((rightAdjointDoubleCategory B).vComp α β) γ).cast
        rfl rfl
        (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ l₁ l₂ l₃)
        (@Path.comp_assoc B (adjunctionQuiver B) _ _ _ _ r₁ r₂ r₃) =
      (rightAdjointDoubleCategory B).vComp α
        ((rightAdjointDoubleCategory B).vComp β γ) :=
  eq_of_heq ((DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((heq_of_eq ((rightAdjointDoubleCategory B).vComp_assoc α β γ)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..)))

/-- On a two-by-two grid of left-adjoint squares, both orders of pasting give the same
mate in `R(B)`, without strictness. -/
theorem mates_map_interchange {a b c d e f g k i : B}
    {p : Path a b} {q : Path b c} {r : Path d e} {t : Path e f}
    {x : Path g k} {y : Path k i}
    {l : @Path B (adjunctionQuiver B) a d} {m : @Path B (adjunctionQuiver B) b e}
    {n : @Path B (adjunctionQuiver B) c f}
    {l' : @Path B (adjunctionQuiver B) d g} {m' : @Path B (adjunctionQuiver B) e k}
    {n' : @Path B (adjunctionQuiver B) f i}
    (α : (leftAdjointDoubleCategory B).Cell p r l m)
    (β : (leftAdjointDoubleCategory B).Cell q t m n)
    (γ : (leftAdjointDoubleCategory B).Cell r x l' m')
    (δ : (leftAdjointDoubleCategory B).Cell t y m' n') :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).vComp
          ((leftAdjointDoubleCategory B).hComp α β)
          ((leftAdjointDoubleCategory B).hComp γ δ)) =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).hComp
          ((leftAdjointDoubleCategory B).vComp α γ)
          ((leftAdjointDoubleCategory B).vComp β δ)) := by
  rw [(leftAdjointDoubleCategory B).interchange]

/-- The common mate of a two-by-two grid equals both pasting orders in `R(B)`. -/
theorem mates_map_interchange_right {a b c d e f g k i : B}
    {p : Path a b} {q : Path b c} {r : Path d e} {t : Path e f}
    {x : Path g k} {y : Path k i}
    {l : @Path B (adjunctionQuiver B) a d} {m : @Path B (adjunctionQuiver B) b e}
    {n : @Path B (adjunctionQuiver B) c f}
    {l' : @Path B (adjunctionQuiver B) d g} {m' : @Path B (adjunctionQuiver B) e k}
    {n' : @Path B (adjunctionQuiver B) f i}
    (α : (leftAdjointDoubleCategory B).Cell p r l m)
    (β : (leftAdjointDoubleCategory B).Cell q t m n)
    (γ : (leftAdjointDoubleCategory B).Cell r x l' m')
    (δ : (leftAdjointDoubleCategory B).Cell t y m' n') :
    (rightAdjointDoubleCategory B).vComp
        ((rightAdjointDoubleCategory B).hComp
          ((matesDoubleIso B).hom.map α) ((matesDoubleIso B).hom.map β))
        ((rightAdjointDoubleCategory B).hComp
          ((matesDoubleIso B).hom.map γ) ((matesDoubleIso B).hom.map δ)) =
      (rightAdjointDoubleCategory B).hComp
        ((rightAdjointDoubleCategory B).vComp
          ((matesDoubleIso B).hom.map α) ((matesDoubleIso B).hom.map γ))
        ((rightAdjointDoubleCategory B).vComp
          ((matesDoubleIso B).hom.map β) ((matesDoubleIso B).hom.map δ)) :=
  (rightAdjointDoubleCategory B).interchange _ _ _ _

/-! ### Singleton vertical globular mates -/

/-- On singleton adjunctions with empty horizontal boundaries, taking mates recovers the
conjugate of the reversed left component flanked by the right-adjoint unitors. -/
theorem mates_map_verticalCellEquiv_symm_singletons {a b : B}
    (F F' : Adj.Hom a b) (τ : F'.l ⟶ F.l) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalCellEquiv
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F)
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F')).symm τ) =
      (ρ_ F.r).hom ≫ conjugateEquiv F.adj F'.adj τ ≫ (λ_ F'.r).inv := by
  apply (verticalCellEquiv
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F)
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F')).injective
  erw [verticalCellEquiv_mates_map, Equiv.apply_symm_apply, verticalCellEquiv_apply]
  dsimp only [Quiver.Hom.toPath, Path.evalAdjunction]
  simp
  rfl

/-- On an identical singleton adjunction and empty horizontal boundaries, taking mates
sends the identity left component to the right-adjoint unitors by `conjugateEquiv_id`. -/
theorem mates_map_verticalCellEquiv_symm_singletons_id {a b : B} (F : Adj.Hom a b) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalCellEquiv
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F)
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F)).symm (𝟙 F.l)) =
      (ρ_ F.r).hom ≫ (λ_ F.r).inv := by
  rw [mates_map_verticalCellEquiv_symm_singletons]
  simp
  rfl

end rightAdjointDoubleCategory

end TauCeti.Bicategory
