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
# Bracketing and associator coherence for mates

In an arbitrary bicategory without strictness, the represented mates double isomorphism
commutes with length-three path reductions and arbitrary rebracketings in `FreeBicategory`.
The horizontal and vertical generator associators evaluate to the ambient associator
and the associator of specified adjunctions, respectively.

For three consecutive horizontal generators, comparing the recursive left-associated
reduction with the right-associated reduction evaluates to the ambient associator;
applying `Prefunctor.rebracketIso` gives the horizontal rebracketing comparisons
`rebracketHorizontalIso` on both `leftAdjointDoubleCategory` and `rightAdjointDoubleCategory`
with their functoriality, coherence, and forward and inverse mates boundary-change laws.
For three consecutive specified adjunctions, the same comparison evaluates to the adjunction
associator, whose right-adjoint component reverses the order of factors. These formulas
identify the coherence squares on both sides of the mates double isomorphism.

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

/-- Evaluating the recursive left reduction of a length-three horizontal path gives
the identity 2-cell on its left-associated composite. -/
-- Use explicitly: repIso_cons_cons already expands the left-hand side during simp.
theorem horizontalEvaluation_repIso_triple {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).mapIso
        ((horizontalRepresentation B).repIso ((f.toPath.cons g).cons h)) =
      Iso.refl ((f ≫ g) ≫ h) := by
  apply Iso.ext
  have he : Path.evalComp (f.toPath.cons g) h.toPath = Iso.refl ((f ≫ g) ≫ h) :=
    (Path.evalComp_toPath (f.toPath.cons g) h).trans (Path.evalCons_cons f.toPath g h)
  have he' : Path.evalComp (f ≫ g).toPath h.toPath = Iso.refl ((f ≫ g) ≫ h) :=
    (Path.evalComp_toPath (f ≫ g).toPath h).trans (Path.evalCons_cons Path.nil (f ≫ g) h)
  rw [Functor.mapIso_hom, HorizontalRepresentation.repIso_triple]
  erw [Iso.trans_hom, Functor.map_comp, Functor.mapIso_hom, horizontalEvaluation_hWhiskerRight,
    horizontalRepresentation_mulIso_hom, horizontalRepresentation_mulIso_hom,
    Path.whiskerRightEval_def, he, he']
  simp only [Iso.refl_hom, Iso.refl_inv]
  -- Rewriting eval_toPath separately gives an ill-typed motive: the comparison cells
  -- still depend on the evaluated endpoints. Normalize those endpoints together; simp
  -- cannot see through the non-exposed projection functors at its transparency level.
  change (𝟙 ((f ≫ g) ≫ h) ≫ 𝟙 (f ≫ g) ▷ h ≫ 𝟙 ((f ≫ g) ≫ h)) ≫ 𝟙 ((f ≫ g) ≫ h) =
    𝟙 ((f ≫ g) ≫ h)
  simp only [id_whiskerRight, Category.id_comp]

/-- Evaluating the right-associated reduction of a length-three horizontal path gives
the ambient associator. -/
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
  have ha := horizontalEvaluation_map_associator_hom f g h
  have hc := cellEquiv_horizontalGlobular
    (((leftAdjointDoubleCategory B).singletonFunctor a d).map
      (@CategoryTheory.Bicategory.associator
        (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom)
  -- The singleton path evaluates to its generating 1-cell on both endpoints.
  erw [ha] at hc
  exact hc

/-- Changing the top length-three path along `rightReductionIso` acts by the inverse
ambient associator whiskered on the right by the evaluated left adjoint of the right
boundary `r`. -/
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
  -- The chosen horizontal composite is ambient composition, so its singleton boundary computes.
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
  -- The chosen horizontal composite is ambient composition, so its singleton boundary computes.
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

/-- Evaluating the forward morphism of a lifted horizontal rebracketing recovers
`Prefunctor.rebracketIso.hom`. -/
@[simp]
theorem horizontalEvaluation_map_rebracketHorizontalIso_hom
    {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    (horizontalEvaluation B ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).map
        (rebracketHorizontalIso hf).hom =
      (Prefunctor.rebracketIso (Prefunctor.id B) hf).hom :=
  congrArg Iso.hom (horizontalEvaluation_rebracketHorizontalIso hf)

/-- Evaluating the inverse morphism of a lifted horizontal rebracketing recovers
`Prefunctor.rebracketIso.inv`. -/
@[simp]
theorem horizontalEvaluation_map_rebracketHorizontalIso_inv
    {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    (horizontalEvaluation B ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).map
        (rebracketHorizontalIso hf).inv =
      (Prefunctor.rebracketIso (Prefunctor.id B) hf).inv :=
  congrArg Iso.inv (horizontalEvaluation_rebracketHorizontalIso hf)

/-- Rebracketing a formal composite to itself is the identity horizontal globular isomorphism. -/
@[simp]
theorem rebracketHorizontalIso_refl {a b : FreeBicategory B} (f : a ⟶ b) :
    rebracketHorizontalIso (B := B) (f := f) rfl = Iso.refl _ := by
  apply (horizontalEvaluation B ((Prefunctor.id B).obj a)
    ((Prefunctor.id B).obj b)).mapIso_injective
  exact (horizontalEvaluation_rebracketHorizontalIso (B := B) (f := f) rfl).trans
    ((Prefunctor.rebracketIso_refl (Prefunctor.id B) f).trans
      (Functor.mapIso_refl
        (horizontalEvaluation B ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b))
        ⟨(FreeBicategory.liftHom (Prefunctor.id B) f).toPath⟩).symm)

/-- Reversing a formal path equality reverses the lifted horizontal rebracketing isomorphism. -/
theorem rebracketHorizontalIso_symm {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    rebracketHorizontalIso hf.symm = (rebracketHorizontalIso hf).symm := by
  apply (horizontalEvaluation B ((Prefunctor.id B).obj a)
    ((Prefunctor.id B).obj b)).mapIso_injective
  exact (horizontalEvaluation_rebracketHorizontalIso hf.symm).trans
    ((Prefunctor.rebracketIso_symm (Prefunctor.id B) hf).trans
      ((congrArg Iso.symm (horizontalEvaluation_rebracketHorizontalIso hf).symm).trans
        (Functor.mapIso_symm _ _).symm))

/-- Consecutive horizontal rebracketings compose to the comparison of the composite equality. -/
@[simp]
theorem rebracketHorizontalIso_trans {a b : FreeBicategory B} {f f' f'' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    (hf' : FreeBicategory.normalizeAux Path.nil f' = FreeBicategory.normalizeAux Path.nil f'') :
    rebracketHorizontalIso hf ≪≫ rebracketHorizontalIso hf' =
      rebracketHorizontalIso (hf.trans hf') := by
  apply (horizontalEvaluation B ((Prefunctor.id B).obj a)
    ((Prefunctor.id B).obj b)).mapIso_injective
  exact (Functor.mapIso_trans _ _ _).trans
    ((congrArg₂ (· ≪≫ ·) (horizontalEvaluation_rebracketHorizontalIso hf)
        (horizontalEvaluation_rebracketHorizontalIso hf')).trans
      ((Prefunctor.rebracketIso_trans (Prefunctor.id B) hf hf').trans
        (horizontalEvaluation_rebracketHorizontalIso (hf.trans hf')).symm))

/-- Horizontal rebracketing of adjacent formal composites is the horizontal paste of their
comparisons, conjugated by the binary horizontal representation isomorphisms. -/
theorem rebracketHorizontalIso_comp {a b c : FreeBicategory B}
    {f f' : a ⟶ b} {g g' : b ⟶ c}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g') :
    rebracketHorizontalIso (B := B) ((FreeBicategory.normalizeAux_nil_comp f g).trans
      ((congrArg₂ Path.comp hf hg).trans (FreeBicategory.normalizeAux_nil_comp f' g').symm)) =
      ((horizontalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id B) f)
        (FreeBicategory.liftHom (Prefunctor.id B) g)).symm ≪≫
      (leftAdjointDoubleCategory B).hCompIso
        (rebracketHorizontalIso hf) (rebracketHorizontalIso hg) ≪≫
      (horizontalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id B) f')
        (FreeBicategory.liftHom (Prefunctor.id B) g') := by
  apply Iso.ext
  apply (horizontalEvaluation B ((Prefunctor.id B).obj a)
    ((Prefunctor.id B).obj c)).map_injective
  have hm : (horizontalEvaluation B ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj c)).map
      ((leftAdjointDoubleCategory B).hCompIso
        (rebracketHorizontalIso hf) (rebracketHorizontalIso hg)).hom =
      (Prefunctor.rebracketIso (Prefunctor.id B) hf).hom ▷
          FreeBicategory.liftHom (Prefunctor.id B) g ≫
        FreeBicategory.liftHom (Prefunctor.id B) f' ◁
          (Prefunctor.rebracketIso (Prefunctor.id B) hg).hom :=
    (congrArg (horizontalEvaluation B _ _).map
        ((leftAdjointDoubleCategory B).hCompIso_hom _ _)).trans
      ((horizontalEvaluation_hCompHom_toPath _ _).trans
        (congrArg₂ (· ≫ ·)
          (congrArg (· ▷ _) (horizontalEvaluation_map_rebracketHorizontalIso_hom hf))
          (congrArg (_ ◁ ·) (horizontalEvaluation_map_rebracketHorizontalIso_hom hg))))
  have hR : (horizontalEvaluation B ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj c)).map
      (((horizontalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id B) f)
        (FreeBicategory.liftHom (Prefunctor.id B) g)).symm ≪≫
      (leftAdjointDoubleCategory B).hCompIso
        (rebracketHorizontalIso hf) (rebracketHorizontalIso hg) ≪≫
      (horizontalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id B) f')
        (FreeBicategory.liftHom (Prefunctor.id B) g')).hom =
      (Prefunctor.rebracketIso (Prefunctor.id B) hf).hom ▷
          FreeBicategory.liftHom (Prefunctor.id B) g ≫
        FreeBicategory.liftHom (Prefunctor.id B) f' ◁
          (Prefunctor.rebracketIso (Prefunctor.id B) hg).hom := by
    calc
      _ = 𝟙 _ ≫ ((Prefunctor.rebracketIso (Prefunctor.id B) hf).hom ▷
            FreeBicategory.liftHom (Prefunctor.id B) g ≫
          FreeBicategory.liftHom (Prefunctor.id B) f' ◁
            (Prefunctor.rebracketIso (Prefunctor.id B) hg).hom) ≫ 𝟙 _ :=
        (Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (horizontalRepresentation_mulIso_inv _ _)
          ((Functor.map_comp _ _ _).trans
            (congrArg₂ (· ≫ ·) hm (horizontalRepresentation_mulIso_hom _ _))))
      _ = _ := by rw [Category.comp_id, Category.id_comp]
  exact (horizontalEvaluation_map_rebracketHorizontalIso_hom _).trans
    ((congrArg Iso.hom (Prefunctor.rebracketIso_comp (Prefunctor.id B) hf hg)).trans hR.symm)

/-- Every formal coherence isomorphism lifts to the singleton image of its evaluated
`2`-isomorphism. -/
theorem rebracketHorizontalIso_eq_map₂Iso {a b : FreeBicategory B} {f f' : a ⟶ b} (e : f ≅ f') :
    rebracketHorizontalIso (FreeBicategory.normalizeAux_congr Path.nil e.hom) =
      ((leftAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
        ((generatorInclusion B).map₂Iso
          ((FreeBicategory.lift (Prefunctor.id B)).map₂Iso e)) := by
  apply Iso.ext
  apply (horizontalEvaluation B ((Prefunctor.id B).obj a)
    ((Prefunctor.id B).obj b)).map_injective
  have he := congrArg Iso.hom (Prefunctor.rebracketIso_eq_map₂Iso (Prefunctor.id B) e)
  exact (horizontalEvaluation_map_rebracketHorizontalIso_hom _).trans
    (he.trans ((generatorEvaluation_generatorInclusion_map₂ B
      ((FreeBicategory.lift (Prefunctor.id B)).map₂Iso e).hom).symm.trans
      (generatorEvaluation_map₂
        ((generatorInclusion B).map₂ ((FreeBicategory.lift (Prefunctor.id B)).map₂Iso e).hom))))

/-- Reassociating three formal composites lifts to the singleton image of the horizontal
generator associator. -/
@[simp]
theorem rebracketHorizontalIso_assoc {a b c d : FreeBicategory B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    rebracketHorizontalIso (B := B) (f := (f ≫ g) ≫ h) (f' := f ≫ g ≫ h) rfl =
      ((leftAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj d)).mapIso
        (@CategoryTheory.Bicategory.associator (horizontalRepresentation B).GeneratorBicategory
          _ ⟨(Prefunctor.id B).obj a⟩ ⟨(Prefunctor.id B).obj b⟩
          ⟨(Prefunctor.id B).obj c⟩ ⟨(Prefunctor.id B).obj d⟩
          (FreeBicategory.liftHom (Prefunctor.id B) f)
          (FreeBicategory.liftHom (Prefunctor.id B) g)
          (FreeBicategory.liftHom (Prefunctor.id B) h)) := by
  rw [rebracketHorizontalIso_eq_map₂Iso (α_ f g h)]
  congr 1
  apply Iso.ext
  exact eq_of_heq ((generatorInclusion B).map₂_associator_hom_heq
    (FreeBicategory.liftHom (Prefunctor.id B) f)
    (FreeBicategory.liftHom (Prefunctor.id B) g)
    (FreeBicategory.liftHom (Prefunctor.id B) h))

/-- Deleting a formal left identity lifts to the singleton image of the horizontal generator left
unitor. -/
@[simp]
theorem rebracketHorizontalIso_id_comp {a b : FreeBicategory B} (f : a ⟶ b) :
    rebracketHorizontalIso (B := B) (f := 𝟙 a ≫ f) (f' := f) rfl =
      ((leftAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
        (@CategoryTheory.Bicategory.leftUnitor (horizontalRepresentation B).GeneratorBicategory
          _ ⟨(Prefunctor.id B).obj a⟩ ⟨(Prefunctor.id B).obj b⟩
          (FreeBicategory.liftHom (Prefunctor.id B) f)) := by
  rw [rebracketHorizontalIso_eq_map₂Iso (λ_ f)]
  congr 1
  apply Iso.ext
  exact eq_of_heq ((generatorInclusion B).map₂_leftUnitor_hom_heq
    (FreeBicategory.liftHom (Prefunctor.id B) f))

/-- Deleting a formal right identity lifts to the singleton image of the horizontal generator
right unitor. -/
@[simp]
theorem rebracketHorizontalIso_comp_id {a b : FreeBicategory B} (f : a ⟶ b) :
    rebracketHorizontalIso (B := B) (f := f ≫ 𝟙 b) (f' := f) rfl =
      ((leftAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
        (@CategoryTheory.Bicategory.rightUnitor (horizontalRepresentation B).GeneratorBicategory
          _ ⟨(Prefunctor.id B).obj a⟩ ⟨(Prefunctor.id B).obj b⟩
          (FreeBicategory.liftHom (Prefunctor.id B) f)) := by
  rw [rebracketHorizontalIso_eq_map₂Iso (ρ_ f)]
  congr 1
  apply Iso.ext
  exact eq_of_heq ((generatorInclusion B).map₂_rightUnitor_hom_heq
    (FreeBicategory.liftHom (Prefunctor.id B) f))

/-- Evaluating a change of top boundary along `rebracketHorizontalIso` precomposes by the
inverse `Prefunctor.rebracketIso` whiskered by the evaluated left adjoint. -/
theorem cellEquiv_changeTop_rebracketHorizontalIso {a b : FreeBicategory B} {c d : B}
    {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    {q : Path c d}
    {l : @Path B (adjunctionQuiver B) ((Prefunctor.id B).obj a) c}
    {r : @Path B (adjunctionQuiver B) ((Prefunctor.id B).obj b) d}
    (α : (leftAdjointDoubleCategory B).Cell
      (FreeBicategory.liftHom (Prefunctor.id B) f).toPath q l r) :
    cellEquiv (FreeBicategory.liftHom (Prefunctor.id B) f').toPath q l r
        ((leftAdjointDoubleCategory B).changeTop (rebracketHorizontalIso hf) α) =
      (Prefunctor.rebracketIso (Prefunctor.id B) hf).inv ▷ r.evalAdjunction.l ≫
        cellEquiv (FreeBicategory.liftHom (Prefunctor.id B) f).toPath q l r α :=
  (cellEquiv_changeTop (rebracketHorizontalIso hf) α).trans
    (congrArg (fun σ ↦ σ ▷ r.evalAdjunction.l ≫
        cellEquiv (FreeBicategory.liftHom (Prefunctor.id B) f).toPath q l r α)
      (horizontalEvaluation_map_rebracketHorizontalIso_inv hf))

/-- Evaluating a change of bottom boundary along `rebracketHorizontalIso` postcomposes by the
forward `Prefunctor.rebracketIso` whiskered by the evaluated left adjoint. -/
theorem cellEquiv_changeBottom_rebracketHorizontalIso {a b : B} {c d : FreeBicategory B}
    {p : Path a b} {g g' : c ⟶ d}
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g')
    {l : @Path B (adjunctionQuiver B) a ((Prefunctor.id B).obj c)}
    {r : @Path B (adjunctionQuiver B) b ((Prefunctor.id B).obj d)}
    (α : (leftAdjointDoubleCategory B).Cell p
      (FreeBicategory.liftHom (Prefunctor.id B) g).toPath l r) :
    cellEquiv p (FreeBicategory.liftHom (Prefunctor.id B) g').toPath l r
        ((leftAdjointDoubleCategory B).changeBottom (rebracketHorizontalIso hg) α) =
      cellEquiv p (FreeBicategory.liftHom (Prefunctor.id B) g).toPath l r α ≫
        l.evalAdjunction.l ◁ (Prefunctor.rebracketIso (Prefunctor.id B) hg).hom :=
  (cellEquiv_changeBottom (rebracketHorizontalIso hg) α).trans
    (congrArg (fun σ ↦ cellEquiv p (FreeBicategory.liftHom (Prefunctor.id B) g).toPath l r α ≫
        l.evalAdjunction.l ◁ σ)
      (horizontalEvaluation_map_rebracketHorizontalIso_hom hg))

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
  apply HorizontalGlobular.hom_ext
  erw [Functor.mapIso_hom, HorizontalRepresentation.rightReductionIso_hom,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    HorizontalRepresentation.rightReductionIso_hom]
  exact eq_of_heq ((representedMatesDoubleIso B).hom.horizontal.map_rightReduction_heq f g h)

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
  exact eq_of_heq ((representedMatesDoubleIso B).hom.horizontal.map_generator_associator_heq f g h)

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
  -- The singleton square carrier is the ambient 2-cell type on both sides of the mate formula.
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
  -- The chosen horizontal composite is ambient composition, so its singleton boundary computes.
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
  -- The chosen horizontal composite is ambient composition, so its singleton boundary computes.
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
  -- Evaluation of the singleton path is its liftHom generator.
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
  -- Evaluation of the singleton path is its liftHom generator.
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
  -- Evaluation of each singleton boundary is its liftHom generator.
  rfl

/-- Lift a canonical rebracketing isomorphism between formal composites in `FreeBicategory B`
to a horizontal globular isomorphism in `rightAdjointDoubleCategory B`. -/
def rebracketHorizontalIso {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    (rightAdjointDoubleCategory B).HorizontalIso
      (FreeBicategory.liftHom (Prefunctor.id B) f).toPath
      (FreeBicategory.liftHom (Prefunctor.id B) f').toPath :=
  ((matesDoubleIso B).hom.horizontalGlobularFunctor
      ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
    (leftAdjointDoubleCategory.rebracketHorizontalIso hf)

/-- Taking mates sends `leftAdjointDoubleCategory.rebracketHorizontalIso` to
`rightAdjointDoubleCategory.rebracketHorizontalIso`. -/
@[simp]
theorem mates_horizontalGlobularFunctor_mapIso_rebracketHorizontalIso
    {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
      (leftAdjointDoubleCategory.rebracketHorizontalIso hf) =
      rebracketHorizontalIso hf :=
  (rfl)

/-- Taking the inverse mate sends `rightAdjointDoubleCategory.rebracketHorizontalIso` back to
`leftAdjointDoubleCategory.rebracketHorizontalIso`. -/
@[simp]
theorem mates_inv_horizontalGlobularFunctor_mapIso_rebracketHorizontalIso
    {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    ((matesDoubleIso B).inv.horizontalGlobularFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
      (rebracketHorizontalIso hf) =
      leftAdjointDoubleCategory.rebracketHorizontalIso hf := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  exact (DoubleCategoryStruct.Cell.cast_rfl _).trans
    ((congrArg (matesDoubleIso B).inv.map (DoubleCategoryStruct.Cell.cast_rfl _)).trans
      (mates_inv_map_map (leftAdjointDoubleCategory.rebracketHorizontalIso hf).hom.cell))

/-- Evaluating a right-adjoint horizontal rebracketing isomorphism recovers
`Prefunctor.rebracketIso`. -/
@[simp]
theorem horizontalEvaluation_rebracketHorizontalIso {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    (horizontalEvaluation B ((Prefunctor.id B).obj a)
        ((Prefunctor.id B).obj b)).mapIso (rebracketHorizontalIso hf) =
      Prefunctor.rebracketIso (Prefunctor.id B) hf :=
  Iso.ext ((horizontalEvaluation_mates_map _).trans
    (leftAdjointDoubleCategory.horizontalEvaluation_map_rebracketHorizontalIso_hom hf))

/-- Evaluating the forward morphism of a right-adjoint horizontal rebracketing recovers
`Prefunctor.rebracketIso.hom`. -/
@[simp]
theorem horizontalEvaluation_map_rebracketHorizontalIso_hom
    {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    (horizontalEvaluation B ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).map
        (rebracketHorizontalIso hf).hom =
      (Prefunctor.rebracketIso (Prefunctor.id B) hf).hom :=
  congrArg Iso.hom (horizontalEvaluation_rebracketHorizontalIso hf)

/-- Evaluating the inverse morphism of a right-adjoint horizontal rebracketing recovers
`Prefunctor.rebracketIso.inv`. -/
@[simp]
theorem horizontalEvaluation_map_rebracketHorizontalIso_inv
    {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    (horizontalEvaluation B ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).map
        (rebracketHorizontalIso hf).inv =
      (Prefunctor.rebracketIso (Prefunctor.id B) hf).inv :=
  congrArg Iso.inv (horizontalEvaluation_rebracketHorizontalIso hf)

/-- Rebracketing a formal composite to itself is the identity right-adjoint horizontal
globular isomorphism. -/
@[simp]
theorem rebracketHorizontalIso_refl {a b : FreeBicategory B} (f : a ⟶ b) :
    rebracketHorizontalIso (B := B) (f := f) rfl = Iso.refl _ :=
  (congrArg _ (leftAdjointDoubleCategory.rebracketHorizontalIso_refl f)).trans
    (Functor.mapIso_refl _ _)

/-- Reversing a formal path equality reverses the right-adjoint horizontal rebracketing. -/
theorem rebracketHorizontalIso_symm {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    rebracketHorizontalIso hf.symm = (rebracketHorizontalIso hf).symm :=
  (congrArg _ (leftAdjointDoubleCategory.rebracketHorizontalIso_symm hf)).trans
    (Functor.mapIso_symm _ _)

/-- Consecutive right-adjoint horizontal rebracketings compose to the comparison of the
composite equality. -/
@[simp]
theorem rebracketHorizontalIso_trans {a b : FreeBicategory B} {f f' f'' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    (hf' : FreeBicategory.normalizeAux Path.nil f' = FreeBicategory.normalizeAux Path.nil f'') :
    rebracketHorizontalIso hf ≪≫ rebracketHorizontalIso hf' =
      rebracketHorizontalIso (hf.trans hf') :=
  (Functor.mapIso_trans _ _ _).symm.trans
    (congrArg _ (leftAdjointDoubleCategory.rebracketHorizontalIso_trans hf hf'))

/-- Right-adjoint horizontal rebracketing of adjacent formal composites is the horizontal paste
of their comparisons, conjugated by the binary horizontal representation isomorphisms. -/
theorem rebracketHorizontalIso_comp {a b c : FreeBicategory B}
    {f f' : a ⟶ b} {g g' : b ⟶ c}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g') :
    rebracketHorizontalIso (B := B) ((FreeBicategory.normalizeAux_nil_comp f g).trans
      ((congrArg₂ Path.comp hf hg).trans (FreeBicategory.normalizeAux_nil_comp f' g').symm)) =
      ((horizontalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id B) f)
        (FreeBicategory.liftHom (Prefunctor.id B) g)).symm ≪≫
      (rightAdjointDoubleCategory B).hCompIso
        (rebracketHorizontalIso hf) (rebracketHorizontalIso hg) ≪≫
      (horizontalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id B) f')
        (FreeBicategory.liftHom (Prefunctor.id B) g') := by
  have hm₁ :
      ((matesDoubleIso B).hom.horizontalGlobularFunctor
          ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj c)).mapIso
        ((leftAdjointDoubleCategory.horizontalRepresentation B).mulIso
          (FreeBicategory.liftHom (Prefunctor.id B) f)
          (FreeBicategory.liftHom (Prefunctor.id B) g)) =
      (horizontalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id B) f)
        (FreeBicategory.liftHom (Prefunctor.id B) g) :=
    Iso.ext (HorizontalGlobular.hom_ext (horizontalRepresentation_mulIso_hom B _ _).symm)
  have hm₂ :
      ((matesDoubleIso B).hom.horizontalGlobularFunctor
          ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj c)).mapIso
        ((leftAdjointDoubleCategory.horizontalRepresentation B).mulIso
          (FreeBicategory.liftHom (Prefunctor.id B) f')
          (FreeBicategory.liftHom (Prefunctor.id B) g')) =
      (horizontalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id B) f')
        (FreeBicategory.liftHom (Prefunctor.id B) g') :=
    Iso.ext (HorizontalGlobular.hom_ext (horizontalRepresentation_mulIso_hom B _ _).symm)
  exact (congrArg _ (leftAdjointDoubleCategory.rebracketHorizontalIso_comp hf hg)).trans
    ((Functor.mapIso_trans _ _ _).trans
      (congrArg₂ (· ≪≫ ·) (congrArg Iso.symm hm₁)
        ((Functor.mapIso_trans _ _ _).trans
          (congrArg₂ (· ≪≫ ·) (mates_horizontalGlobularFunctor_mapIso_hCompIso _ _) hm₂))))

/-- Every formal coherence isomorphism lifts in `rightAdjointDoubleCategory B` to the singleton
image of its evaluated `2`-isomorphism. -/
theorem rebracketHorizontalIso_eq_map₂Iso {a b : FreeBicategory B} {f f' : a ⟶ b} (e : f ≅ f') :
    rebracketHorizontalIso (FreeBicategory.normalizeAux_congr Path.nil e.hom) =
      ((rightAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
        ((generatorInclusion B).map₂Iso
          ((FreeBicategory.lift (Prefunctor.id B)).map₂Iso e)) := by
  apply Iso.ext
  apply (horizontalEvaluation B ((Prefunctor.id B).obj a)
    ((Prefunctor.id B).obj b)).map_injective
  have he := congrArg Iso.hom (Prefunctor.rebracketIso_eq_map₂Iso (Prefunctor.id B) e)
  exact (horizontalEvaluation_map_rebracketHorizontalIso_hom _).trans
    (he.trans ((generatorEvaluation_generatorInclusion_map₂ B
      ((FreeBicategory.lift (Prefunctor.id B)).map₂Iso e).hom).symm.trans
      (generatorEvaluation_map₂_eq_horizontalEvaluation B
        ((generatorInclusion B).map₂ ((FreeBicategory.lift (Prefunctor.id B)).map₂Iso e).hom))))

/-- Reassociating three formal composites lifts in `rightAdjointDoubleCategory B` to the
singleton image of the horizontal generator associator. -/
@[simp]
theorem rebracketHorizontalIso_assoc {a b c d : FreeBicategory B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    rebracketHorizontalIso (B := B) (f := (f ≫ g) ≫ h) (f' := f ≫ g ≫ h) rfl =
      ((rightAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj d)).mapIso
        (@CategoryTheory.Bicategory.associator (horizontalRepresentation B).GeneratorBicategory
          _ ⟨(Prefunctor.id B).obj a⟩ ⟨(Prefunctor.id B).obj b⟩
          ⟨(Prefunctor.id B).obj c⟩ ⟨(Prefunctor.id B).obj d⟩
          (FreeBicategory.liftHom (Prefunctor.id B) f)
          (FreeBicategory.liftHom (Prefunctor.id B) g)
          (FreeBicategory.liftHom (Prefunctor.id B) h)) := by
  rw [rebracketHorizontalIso_eq_map₂Iso (α_ f g h)]
  congr 1
  apply Iso.ext
  exact eq_of_heq ((generatorInclusion B).map₂_associator_hom_heq
    (FreeBicategory.liftHom (Prefunctor.id B) f)
    (FreeBicategory.liftHom (Prefunctor.id B) g)
    (FreeBicategory.liftHom (Prefunctor.id B) h))

/-- Deleting a formal left identity lifts in `rightAdjointDoubleCategory B` to the singleton
image of the horizontal generator left unitor. -/
@[simp]
theorem rebracketHorizontalIso_id_comp {a b : FreeBicategory B} (f : a ⟶ b) :
    rebracketHorizontalIso (B := B) (f := 𝟙 a ≫ f) (f' := f) rfl =
      ((rightAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
        (@CategoryTheory.Bicategory.leftUnitor (horizontalRepresentation B).GeneratorBicategory
          _ ⟨(Prefunctor.id B).obj a⟩ ⟨(Prefunctor.id B).obj b⟩
          (FreeBicategory.liftHom (Prefunctor.id B) f)) := by
  rw [rebracketHorizontalIso_eq_map₂Iso (λ_ f)]
  congr 1
  apply Iso.ext
  exact eq_of_heq ((generatorInclusion B).map₂_leftUnitor_hom_heq
    (FreeBicategory.liftHom (Prefunctor.id B) f))

/-- Deleting a formal right identity lifts in `rightAdjointDoubleCategory B` to the singleton
image of the horizontal generator right unitor. -/
@[simp]
theorem rebracketHorizontalIso_comp_id {a b : FreeBicategory B} (f : a ⟶ b) :
    rebracketHorizontalIso (B := B) (f := f ≫ 𝟙 b) (f' := f) rfl =
      ((rightAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
        (@CategoryTheory.Bicategory.rightUnitor (horizontalRepresentation B).GeneratorBicategory
          _ ⟨(Prefunctor.id B).obj a⟩ ⟨(Prefunctor.id B).obj b⟩
          (FreeBicategory.liftHom (Prefunctor.id B) f)) := by
  rw [rebracketHorizontalIso_eq_map₂Iso (ρ_ f)]
  congr 1
  apply Iso.ext
  exact eq_of_heq ((generatorInclusion B).map₂_rightUnitor_hom_heq
    (FreeBicategory.liftHom (Prefunctor.id B) f))

/-- Changing the top boundary of a right-adjoint square along `rebracketHorizontalIso`
precomposes by the inverse `Prefunctor.rebracketIso` whiskered by the evaluated right
adjoint. -/
theorem changeTop_rebracketHorizontalIso {a b : FreeBicategory B} {c d : B}
    {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    {q : Path c d}
    {l : @Path B (adjunctionQuiver B) ((Prefunctor.id B).obj a) c}
    {r : @Path B (adjunctionQuiver B) ((Prefunctor.id B).obj b) d}
    (β : (rightAdjointDoubleCategory B).Cell
      (FreeBicategory.liftHom (Prefunctor.id B) f).toPath q l r) :
    (rightAdjointDoubleCategory B).changeTop (rebracketHorizontalIso hf) β =
      l.evalAdjunction.r ◁ (Prefunctor.rebracketIso (Prefunctor.id B) hf).inv ≫ β :=
  (changeTop_eq (rebracketHorizontalIso hf) β).trans
    (congrArg (fun σ ↦ l.evalAdjunction.r ◁ σ ≫ β)
      (horizontalEvaluation_map_rebracketHorizontalIso_inv hf))

/-- Changing the bottom boundary of a right-adjoint square along `rebracketHorizontalIso`
postcomposes by the forward `Prefunctor.rebracketIso` whiskered by the evaluated right
adjoint. -/
theorem changeBottom_rebracketHorizontalIso {a b : B} {c d : FreeBicategory B}
    {p : Path a b} {g g' : c ⟶ d}
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g')
    {l : @Path B (adjunctionQuiver B) a ((Prefunctor.id B).obj c)}
    {r : @Path B (adjunctionQuiver B) b ((Prefunctor.id B).obj d)}
    (β : (rightAdjointDoubleCategory B).Cell p
      (FreeBicategory.liftHom (Prefunctor.id B) g).toPath l r) :
    (rightAdjointDoubleCategory B).changeBottom (rebracketHorizontalIso hg) β =
      β ≫ (Prefunctor.rebracketIso (Prefunctor.id B) hg).hom ▷ r.evalAdjunction.r :=
  (changeBottom_eq (rebracketHorizontalIso hg) β).trans
    (congrArg (fun σ ↦ β ≫ σ ▷ r.evalAdjunction.r)
      (horizontalEvaluation_map_rebracketHorizontalIso_hom hg))

/-- Taking the inverse mate commutes with rebracketing the top boundary. -/
theorem cellEquiv_mates_inv_map_changeTop_rebracketHorizontalIso
    {a b : FreeBicategory B} {c d : B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    {q : Path c d}
    {l : @Path B (adjunctionQuiver B) ((Prefunctor.id B).obj a) c}
    {r : @Path B (adjunctionQuiver B) ((Prefunctor.id B).obj b) d}
    (β : (rightAdjointDoubleCategory B).Cell
      (FreeBicategory.liftHom (Prefunctor.id B) f).toPath q l r) :
    leftAdjointDoubleCategory.cellEquiv
        (FreeBicategory.liftHom (Prefunctor.id B) f').toPath q l r
        ((matesDoubleIso B).inv.map
          ((rightAdjointDoubleCategory B).changeTop (rebracketHorizontalIso hf) β)) =
      (Prefunctor.rebracketIso (Prefunctor.id B) hf).inv ▷ r.evalAdjunction.l ≫
        leftAdjointDoubleCategory.cellEquiv
          (FreeBicategory.liftHom (Prefunctor.id B) f).toPath q l r
          ((matesDoubleIso B).inv.map β) :=
  (cellEquiv_mates_inv_map_changeTop (rebracketHorizontalIso hf) β).trans
    (congrArg (fun σ ↦ σ ▷ r.evalAdjunction.l ≫
        leftAdjointDoubleCategory.cellEquiv
          (FreeBicategory.liftHom (Prefunctor.id B) f).toPath q l r
          ((matesDoubleIso B).inv.map β))
      (horizontalEvaluation_map_rebracketHorizontalIso_inv hf))

/-- Taking the inverse mate commutes with rebracketing the bottom boundary. -/
theorem cellEquiv_mates_inv_map_changeBottom_rebracketHorizontalIso
    {a b : B} {c d : FreeBicategory B} {p : Path a b} {g g' : c ⟶ d}
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g')
    {l : @Path B (adjunctionQuiver B) a ((Prefunctor.id B).obj c)}
    {r : @Path B (adjunctionQuiver B) b ((Prefunctor.id B).obj d)}
    (β : (rightAdjointDoubleCategory B).Cell p
      (FreeBicategory.liftHom (Prefunctor.id B) g).toPath l r) :
    leftAdjointDoubleCategory.cellEquiv p
        (FreeBicategory.liftHom (Prefunctor.id B) g').toPath l r
        ((matesDoubleIso B).inv.map
          ((rightAdjointDoubleCategory B).changeBottom (rebracketHorizontalIso hg) β)) =
      leftAdjointDoubleCategory.cellEquiv p
          (FreeBicategory.liftHom (Prefunctor.id B) g).toPath l r
          ((matesDoubleIso B).inv.map β) ≫
        l.evalAdjunction.l ◁ (Prefunctor.rebracketIso (Prefunctor.id B) hg).hom :=
  (cellEquiv_mates_inv_map_changeBottom (rebracketHorizontalIso hg) β).trans
    (congrArg (fun σ ↦ leftAdjointDoubleCategory.cellEquiv p
          (FreeBicategory.liftHom (Prefunctor.id B) g).toPath l r
          ((matesDoubleIso B).inv.map β) ≫ l.evalAdjunction.l ◁ σ)
      (horizontalEvaluation_map_rebracketHorizontalIso_hom hg))

/-- Simultaneously rebracketing both horizontal boundaries of a right-adjoint square commutes
with taking the inverse mate, in an arbitrary bicategory without strictness. -/
theorem cellEquiv_mates_inv_map_changeBottom_changeTop_rebracketHorizontalIso
    {a b c d : FreeBicategory B}
    {f f' : a ⟶ b} {g g' : c ⟶ d}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g')
    {l : @Path B (adjunctionQuiver B) ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj c)}
    {r : @Path B (adjunctionQuiver B) ((Prefunctor.id B).obj b) ((Prefunctor.id B).obj d)}
    (β : (rightAdjointDoubleCategory B).Cell
      (FreeBicategory.liftHom (Prefunctor.id B) f).toPath
      (FreeBicategory.liftHom (Prefunctor.id B) g).toPath l r) :
    leftAdjointDoubleCategory.cellEquiv
        (FreeBicategory.liftHom (Prefunctor.id B) f').toPath
        (FreeBicategory.liftHom (Prefunctor.id B) g').toPath l r
        ((matesDoubleIso B).inv.map
          ((rightAdjointDoubleCategory B).changeBottom (rebracketHorizontalIso hg)
            ((rightAdjointDoubleCategory B).changeTop (rebracketHorizontalIso hf) β))) =
      (Prefunctor.rebracketIso (Prefunctor.id B) hf).inv ▷ r.evalAdjunction.l ≫
        leftAdjointDoubleCategory.cellEquiv
          (FreeBicategory.liftHom (Prefunctor.id B) f).toPath
          (FreeBicategory.liftHom (Prefunctor.id B) g).toPath l r
          ((matesDoubleIso B).inv.map β) ≫
          l.evalAdjunction.l ◁ (Prefunctor.rebracketIso (Prefunctor.id B) hg).hom :=
  (cellEquiv_mates_inv_map_changeBottom_rebracketHorizontalIso hg _).trans
    ((congrArg (· ≫ _) (cellEquiv_mates_inv_map_changeTop_rebracketHorizontalIso hf β)).trans
      (Category.assoc _ _ _))

end rightAdjointDoubleCategory

/-! ### Length-three vertical reductions, adjunction associator, and mates -/

namespace leftAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Evaluating the recursive left reduction of a length-three vertical path of specified
adjunctions gives the identity conjugate pair in the 2-cell dual. -/
-- Use explicitly: repIso_cons_cons already expands the left-hand side during simp.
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
  rw [Functor.mapIso_hom, HorizontalRepresentation.repIso_triple]
  erw [Iso.trans_hom, Functor.map_comp, unop_comp, Functor.mapIso_hom,
    verticalEvaluation_hWhiskerRight, verticalRepresentation_mulIso_hom,
    verticalRepresentation_mulIso_hom, he, he']
  simp only [Iso.refl_hom, Iso.refl_inv]
  -- Singleton evaluation occurs in both the opposite hom and its dependent endpoints.
  -- Rewriting evalAdjunction_toPath separately cannot transport the intervening cells;
  -- compute all endpoints together before using the opposite-category identity laws.
  change (𝟙 (Opposite.op ((F₁ ≫ F₂) ≫ F₃ : (⟨a⟩ : Adj B) ⟶ ⟨d⟩))).unop ≫
      𝟙 ((F₁ ≫ F₂) ≫ F₃ : (⟨a⟩ : Adj B) ⟶ ⟨d⟩) ≫
        (𝟙 (Opposite.op (F₁ ≫ F₂ : (⟨a⟩ : Adj B) ⟶ ⟨c⟩))).unop ▷ F₃ ≫
          𝟙 ((F₁ ≫ F₂) ≫ F₃ : (⟨a⟩ : Adj B) ⟶ ⟨d⟩) =
    (𝟙 (Opposite.op ((F₁ ≫ F₂) ≫ F₃ : (⟨a⟩ : Adj B) ⟶ ⟨d⟩))).unop
  simp only [unop_id, id_whiskerRight, Category.id_comp]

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
  have he : Path.evalAdjunctionComp
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ (F₂ ≫ F₃ : (⟨b⟩ : Adj B) ⟶ ⟨d⟩)) =
      Iso.refl (F₁ ≫ (F₂ ≫ F₃) : (⟨a⟩ : Adj B) ⟶ ⟨d⟩) :=
    (Path.evalAdjunctionComp_cons_toPath (@Path.nil B (adjunctionQuiver B) a) F₁
      ((F₂ ≫ F₃ : (⟨b⟩ : Adj B) ⟶ ⟨d⟩) : Adj.Hom b d)).trans rfl
  rw [Functor.mapIso_hom, HorizontalRepresentation.rightReductionIso_hom]
  erw [Functor.map_comp, unop_comp, verticalEvaluation_hWhiskerLeft,
    verticalRepresentation_mulIso_hom, verticalRepresentation_mulIso_hom,
    he, Path.evalAdjunctionComp_toPath_cons_toPath]
  simp only [Iso.refl_hom]
  -- Singleton evaluation occurs in both the opposite hom and its dependent endpoints.
  -- Rewriting evalAdjunction_toPath separately cannot transport the intervening cells;
  -- compute all endpoints together before using the opposite-category identity laws.
  change (𝟙 (Opposite.op (F₁ ≫ (F₂ ≫ F₃) : (⟨a⟩ : Adj B) ⟶ ⟨d⟩))).unop ≫
      𝟙 (F₁ ≫ (F₂ ≫ F₃) : (⟨a⟩ : Adj B) ⟶ ⟨d⟩) ≫
        F₁ ◁ (𝟙 (Opposite.op (F₂ ≫ F₃ : (⟨b⟩ : Adj B) ⟶ ⟨d⟩))).unop ≫
          (@CategoryTheory.Bicategory.associator (Adj B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).inv =
    (@CategoryTheory.Bicategory.associator (Adj B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).symm.op.hom.unop
  simp only [unop_id, whiskerLeft_id, Category.id_comp,
    Iso.op_hom, Quiver.Hom.unop_op, Iso.symm_hom]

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
  have hτ := congrArg (fun σ ↦ σ.unop.τl)
    (verticalEvaluation_map_associator_hom F₁ F₂ F₃)
  erw [verticalEvaluation_map_τl,
    VerticalGlobular.homEquiv_apply, Co.unop_associator_hom, Adj.associator_inv_τl] at hτ
  exact hτ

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
  apply HorizontalGlobular.hom_ext
  erw [Functor.mapIso_hom, HorizontalRepresentation.rightReductionIso_hom,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    HorizontalRepresentation.rightReductionIso_hom]
  exact eq_of_heq ((representedMatesDoubleIso B).hom.vertical.map_rightReduction_heq F₁ F₂ F₃)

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
  exact eq_of_heq ((representedMatesDoubleIso B).hom.vertical.map_generator_associator_heq F₁ F₂ F₃)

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
  -- Rewriting evalAdjunction_toPath here has an ill-typed motive: the surrounding
  -- 2-cells depend on both endpoints. Compute the singleton endpoints together instead.
  change (α_ F₃.r F₂.r F₁.r).inv =
    (ρ_ (F₃.r ≫ F₂.r ≫ F₁.r)).inv ≫
      ((ρ_ (F₃.r ≫ F₂.r ≫ F₁.r)).hom ≫ (α_ F₃.r F₂.r F₁.r).inv ≫
        (λ_ ((F₃.r ≫ F₂.r) ≫ F₁.r)).inv) ≫ (λ_ ((F₃.r ≫ F₂.r) ≫ F₁.r)).hom
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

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
  -- The chosen vertical representative is the full composite adjunction.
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
  -- The chosen vertical representative is the full composite adjunction.
  rfl

end rightAdjointDoubleCategory

end TauCeti.Bicategory
