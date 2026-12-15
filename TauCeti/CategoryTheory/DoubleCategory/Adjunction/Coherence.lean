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
applying `Prefunctor.rebracketIso` gives the corresponding boundary-change compatibility
for any formal bracketing. For three consecutive specified adjunctions, the same comparison
evaluates to the adjunction associator, whose right-adjoint component reverses the order
of factors. These formulas identify the coherence squares on both sides of the mates
double isomorphism.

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
  -- The evaluated codomain is `(f ≫ g) ≫ h` by `horizontalEvaluation_obj`,
  -- `Path.eval_cons_cons` and `horizontalRepresentation_mul` (all `rfl`).
  exact eq_of_heq ((heq_of_eq (Functor.mapIso_hom _ _)).trans
    ((heq_of_eq (horizontalRepresentation_repIso_hom _)).trans (eqToHom_heq_id_cod _ _ _)))

/-- Evaluating the right-associated reduction of a length-three horizontal path gives
the ambient associator. -/
@[simp]
theorem horizontalEvaluation_rightReductionIso {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (horizontalEvaluation B a d).mapIso
        ((horizontalRepresentation B).rightReductionIso f g h) =
      α_ f g h := by
  apply Iso.ext
  have he :
      ((horizontalEvaluation B a d).mapIso
          ((horizontalRepresentation B).rightReductionIso f g h)).hom =
        (α_ f g h).hom ≫
          eqToHom (by
            rw [horizontalEvaluation_obj, Path.eval_toPath, horizontalRepresentation_mul,
              horizontalRepresentation_mul]) :=
    congrArg Iso.hom ((horizontalPathEvaluation B).map_rightReductionIso f g h)
  exact eq_of_heq ((heq_of_eq he).trans (comp_eqToHom_heq (α_ f g h).hom _))

/-- The horizontal associator square of `leftAdjointDoubleCategory B` evaluates to the
ambient associator flanked by the horizontal globular unitors. -/
theorem cellEquiv_horizontalAssociator_hom {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cellEquiv ((f ≫ g) ≫ h).toPath (f ≫ g ≫ h).toPath
        (@Path.nil B (adjunctionQuiver B) a) (@Path.nil B (adjunctionQuiver B) d)
        (((leftAdjointDoubleCategory B).singletonFunctor a d).map
          (@CategoryTheory.Bicategory.associator
            (horizontalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom).cell =
      (ρ_ ((f ≫ g) ≫ h)).hom ≫ (α_ f g h).hom ≫ (λ_ (f ≫ g ≫ h)).inv :=
  -- The singleton path evaluates to its generating 1-cell on both endpoints.
  (cellEquiv_horizontalGlobular _).trans
    (congrArg (fun σ ↦ (ρ_ _).hom ≫ σ ≫ (λ_ _).inv)
      (horizontalEvaluation_map_associator_hom f g h))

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
        cellEquiv ((f.toPath.cons k).cons h) q l r α :=
  -- The chosen horizontal composite is ambient composition, so its singleton boundary computes.
  (cellEquiv_changeTop _ _).trans
    (congrArg (fun σ ↦ σ ▷ r.evalAdjunction.l ≫ _)
      (congrArg Iso.inv (horizontalEvaluation_rightReductionIso f k h)))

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
        l.evalAdjunction.l ◁ (α_ f k h).hom :=
  -- The chosen horizontal composite is ambient composition, so its singleton boundary computes.
  (cellEquiv_changeBottom _ _).trans
    (congrArg (fun σ ↦ _ ≫ l.evalAdjunction.l ◁ σ)
      (congrArg Iso.hom (horizontalEvaluation_rightReductionIso f k h)))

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

/-- Rebracketing a formal composite to itself gives the identity globular isomorphism. -/
@[simp]
theorem rebracketHorizontalIso_refl {a b : FreeBicategory B} (f : a ⟶ b) :
    rebracketHorizontalIso (B := B) (f := f) rfl = Iso.refl _ := by
  apply (horizontalEvaluation B
    ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso_injective
  rw [horizontalEvaluation_rebracketHorizontalIso, Prefunctor.rebracketIso_refl,
    Functor.mapIso_refl]
  -- `horizontalEvaluation_obj` and `Path.eval_toPath` reduce the singleton path endpoint.
  rfl

/-- Reversing a change of horizontal bracketing reverses the globular comparison. -/
theorem rebracketHorizontalIso_symm {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    rebracketHorizontalIso hf.symm = (rebracketHorizontalIso hf).symm := by
  apply (horizontalEvaluation B
    ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso_injective
  refine (horizontalEvaluation_rebracketHorizontalIso hf.symm).trans ?_
  -- The evaluated hom-category is `(Prefunctor.id B).obj a ⟶ (Prefunctor.id B).obj b`
  -- (`Prefunctor.id_obj`, `rfl`), where `Prefunctor.rebracketIso_symm` is stated.
  refine (Prefunctor.rebracketIso_symm (Prefunctor.id B) hf).trans ?_
  exact (congrArg Iso.symm (horizontalEvaluation_rebracketHorizontalIso hf).symm).trans
    (Functor.mapIso_symm _ _).symm

/-- Consecutive changes of horizontal bracketing compose to the canonical comparison. -/
@[simp]
theorem rebracketHorizontalIso_trans {a b : FreeBicategory B} {f f' f'' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    (hf' : FreeBicategory.normalizeAux Path.nil f' = FreeBicategory.normalizeAux Path.nil f'') :
    rebracketHorizontalIso hf ≪≫ rebracketHorizontalIso hf' =
      rebracketHorizontalIso (hf.trans hf') := by
  apply (horizontalEvaluation B
    ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso_injective
  refine (Functor.mapIso_trans _ _ _).trans ?_
  refine (congrArg₂ Iso.trans (horizontalEvaluation_rebracketHorizontalIso hf)
    (horizontalEvaluation_rebracketHorizontalIso hf')).trans ?_
  -- The evaluated hom-category is `(Prefunctor.id B).obj a ⟶ (Prefunctor.id B).obj b`
  -- (`Prefunctor.id_obj`, `rfl`), where `Prefunctor.rebracketIso_trans` is stated.
  exact (Prefunctor.rebracketIso_trans (Prefunctor.id B) hf hf').trans
    (horizontalEvaluation_rebracketHorizontalIso (hf.trans hf')).symm

private theorem horizontalEvaluation_mulIso_symm_hCompIso_mulIso {a b c : B}
    {f f' : a ⟶ b} {g g' : b ⟶ c}
    (ep : (leftAdjointDoubleCategory B).HorizontalIso f.toPath f'.toPath)
    (eq : (leftAdjointDoubleCategory B).HorizontalIso g.toPath g'.toPath) :
    (horizontalEvaluation B a c).map
        (((horizontalRepresentation B).mulIso f g).symm ≪≫
          (leftAdjointDoubleCategory B).hCompIso ep eq ≪≫
          (horizontalRepresentation B).mulIso f' g').hom =
      (horizontalEvaluation B a b).map ep.hom ▷ g ≫
        f' ◁ (horizontalEvaluation B b c).map eq.hom := by
  have hpaste :
      (horizontalEvaluation B a c).map ((leftAdjointDoubleCategory B).hCompIso ep eq).hom =
        (horizontalEvaluation B a b).map ep.hom ▷ g ≫
          f' ◁ (horizontalEvaluation B b c).map eq.hom := by
    have h := horizontalEvaluation_hComp (B := B) ep.hom eq.hom
    rw [← hCompHom_def, ← hCompIso_hom, Path.evalComp_toPath_toPath,
      Path.evalComp_toPath_toPath] at h
    -- `exact` unifies `Path.eval` / `horizontalEvaluation.obj` endpoints at default transparency.
    exact h.trans ((Category.id_comp _).trans (congrArg _ (Category.comp_id _)))
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp,
    horizontalRepresentation_mulIso_inv, horizontalRepresentation_mulIso_hom, hpaste]
  -- `exact` unifies `(horizontalEvaluation B a c).obj` endpoints with `f ≫ g` / `f' ≫ g'`.
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Rebracketing adjacent formal composites is the horizontal paste of their comparisons,
conjugated by the binary horizontal representation isomorphisms. -/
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
  apply (horizontalEvaluation B ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj c)).map_injective
  rw [← Functor.mapIso_hom, horizontalEvaluation_rebracketHorizontalIso,
    Prefunctor.rebracketIso_comp (Prefunctor.id B) hf hg]
  have hm := horizontalEvaluation_mulIso_symm_hCompIso_mulIso
    (a := (Prefunctor.id B).obj a) (b := (Prefunctor.id B).obj b) (c := (Prefunctor.id B).obj c)
    (rebracketHorizontalIso hf) (rebracketHorizontalIso hg)
  have he := congrArg Iso.hom (horizontalEvaluation_rebracketHorizontalIso hf)
  have he' := congrArg Iso.hom (horizontalEvaluation_rebracketHorizontalIso hg)
  simp only [Functor.mapIso_hom] at he he'
  rw [he, he'] at hm
  -- `hm` is stated over `B`; its endpoints are the `(Prefunctor.id B).obj` images of the
  -- `FreeBicategory B` objects (`Prefunctor.id_obj`, `rfl`).
  exact hm.symm

/-- Every formal coherence isomorphism gives the singleton image of its evaluated comparison.
This includes whiskered and composite coherence. -/
theorem rebracketHorizontalIso_eq_map₂Iso {a b : FreeBicategory B} {f g : a ⟶ b} (e : f ≅ g) :
    rebracketHorizontalIso (FreeBicategory.normalizeAux_congr Path.nil e.hom) =
      ((leftAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
        ((generatorInclusion B).map₂Iso
          ((FreeBicategory.lift (Prefunctor.id B)).map₂Iso e)) := by
  apply Iso.ext
  apply (horizontalEvaluation B ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).map_injective
  rw [← Functor.mapIso_hom, horizontalEvaluation_rebracketHorizontalIso,
    Prefunctor.rebracketIso_eq_map₂Iso (Prefunctor.id B) e]
  -- Singleton insertion and `map₂Iso` compute to `generatorEvaluation.map₂`.
  exact (generatorEvaluation_generatorInclusion_map₂ B
    (((FreeBicategory.lift (Prefunctor.id B)).map₂Iso e).hom)).symm

/-- Reassociating three formal composites `(f ≫ g) ≫ h` to `f ≫ (g ≫ h)` gives the singleton
image of the horizontal generator associator on their evaluated arrows. -/
@[simp]
theorem rebracketHorizontalIso_assoc {a b c d : FreeBicategory B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    rebracketHorizontalIso (B := B) (f := (f ≫ g) ≫ h) (f' := f ≫ (g ≫ h)) rfl =
      ((leftAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj d)).mapIso
        (@CategoryTheory.Bicategory.associator
          (horizontalRepresentation B).GeneratorBicategory _
          ⟨(Prefunctor.id B).obj a⟩ ⟨(Prefunctor.id B).obj b⟩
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

/-- Deleting a formal left identity gives the singleton image of the horizontal generator left
unitor on the evaluated arrow. -/
@[simp]
theorem rebracketHorizontalIso_id_comp {a b : FreeBicategory B} (f : a ⟶ b) :
    rebracketHorizontalIso (B := B) (f := 𝟙 a ≫ f) (f' := f) rfl =
      ((leftAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
        (@CategoryTheory.Bicategory.leftUnitor
          (horizontalRepresentation B).GeneratorBicategory _
          ⟨(Prefunctor.id B).obj a⟩ ⟨(Prefunctor.id B).obj b⟩
          (FreeBicategory.liftHom (Prefunctor.id B) f)) := by
  rw [rebracketHorizontalIso_eq_map₂Iso (λ_ f)]
  congr 1
  apply Iso.ext
  exact eq_of_heq ((generatorInclusion B).map₂_leftUnitor_hom_heq
    (FreeBicategory.liftHom (Prefunctor.id B) f))

/-- Deleting a formal right identity gives the singleton image of the horizontal generator right
unitor on the evaluated arrow. -/
@[simp]
theorem rebracketHorizontalIso_comp_id {a b : FreeBicategory B} (f : a ⟶ b) :
    rebracketHorizontalIso (B := B) (f := f ≫ 𝟙 b) (f' := f) rfl =
      ((leftAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
        (@CategoryTheory.Bicategory.rightUnitor
          (horizontalRepresentation B).GeneratorBicategory _
          ⟨(Prefunctor.id B).obj a⟩ ⟨(Prefunctor.id B).obj b⟩
          (FreeBicategory.liftHom (Prefunctor.id B) f)) := by
  rw [rebracketHorizontalIso_eq_map₂Iso (ρ_ f)]
  congr 1
  apply Iso.ext
  exact eq_of_heq ((generatorInclusion B).map₂_rightUnitor_hom_heq
    (FreeBicategory.liftHom (Prefunctor.id B) f))

/-- Evaluating a change of top path along `rebracketHorizontalIso` precomposes by the inverse
canonical comparison whiskered on the right by the evaluated left adjoint. -/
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
  (cellEquiv_changeTop _ _).trans
    (congrArg (fun σ ↦ σ ▷ r.evalAdjunction.l ≫ _)
      (congrArg Iso.inv (horizontalEvaluation_rebracketHorizontalIso hf)))

/-- Evaluating a change of bottom path along `rebracketHorizontalIso` postcomposes by the
forward canonical comparison whiskered on the left by the evaluated left adjoint. -/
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
  (cellEquiv_changeBottom _ _).trans
    (congrArg (fun σ ↦ _ ≫ l.evalAdjunction.l ◁ σ)
      (congrArg Iso.hom (horizontalEvaluation_rebracketHorizontalIso hg)))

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
  have hm : (((matesDoubleIso B).hom.horizontalGlobularFunctor a d).mapIso
      ((leftAdjointDoubleCategory.horizontalRepresentation B).rightReductionIso f g h)).hom.cell =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.horizontalRepresentation B).rightReductionIso f g h).hom.cell :=
    (congrArg HorizontalGlobular.Hom.cell (Functor.mapIso_hom _ _)).trans
      (StrictDoubleFunctor.horizontalGlobularFunctor_map_cell _ _)
  have hred := eq_of_heq ((representedMatesDoubleIso B).hom.horizontal.map_rightReduction_heq f g h)
  rw [← HorizontalRepresentation.rightReductionIso_hom,
    ← HorizontalRepresentation.rightReductionIso_hom] at hred
  exact hm.trans hred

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
  refine (mates_map_horizontalAssociator_hom f g h).symm.trans ?_
  have hm : (matesDoubleIso B).hom.map
      (((leftAdjointDoubleCategory B).singletonFunctor a d).map
        (@CategoryTheory.Bicategory.associator
          (leftAdjointDoubleCategory.horizontalRepresentation B).GeneratorBicategory _
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ f g h).hom).cell =
      mateEquiv (Bicategory.Adjunction.id a) (Bicategory.Adjunction.id d)
        ((ρ_ ((f ≫ g) ≫ h)).hom ≫ (α_ f g h).hom ≫ (λ_ (f ≫ g ≫ h)).inv) := by
    refine (mates_map _).trans ?_
    exact congrArg (mateEquiv (Bicategory.Adjunction.id a) (Bicategory.Adjunction.id d))
      (leftAdjointDoubleCategory.cellEquiv_horizontalAssociator_hom f g h)
  -- The singleton square carrier is the ambient 2-cell type on both sides of the mate formula.
  exact hm.trans (mateEquiv_adjunction_id (α_ f g h).hom)

/-- Changing a length-three top path via `rightReductionIso` commutes with taking mates. -/
theorem mates_map_changeTop_rightReductionIso {a b c d e g : B}
    {f : a ⟶ b} {k : b ⟶ c} {h : c ⟶ d} {q : Path e g}
    {l : @Path B (adjunctionQuiver B) a e} {r : @Path B (adjunctionQuiver B) d g}
    (α : (leftAdjointDoubleCategory B).Cell ((f.toPath.cons k).cons h) q l r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeTop
          ((leftAdjointDoubleCategory.horizontalRepresentation B).rightReductionIso f k h) α) =
      l.evalAdjunction.r ◁ (α_ f k h).inv ≫ (matesDoubleIso B).hom.map α :=
  -- The chosen horizontal composite is ambient composition, so its singleton boundary computes.
  (mates_map_changeTop _ _).trans
    (congrArg (fun σ ↦ l.evalAdjunction.r ◁ σ ≫ _)
      (congrArg Iso.inv (leftAdjointDoubleCategory.horizontalEvaluation_rightReductionIso f k h)))

/-- Changing a length-three bottom path via `rightReductionIso` commutes with taking mates. -/
theorem mates_map_changeBottom_rightReductionIso {a b c d e g : B}
    {p : Path a b} {f : e ⟶ c} {k : c ⟶ d} {h : d ⟶ g}
    {l : @Path B (adjunctionQuiver B) a e} {r : @Path B (adjunctionQuiver B) b g}
    (α : (leftAdjointDoubleCategory B).Cell p ((f.toPath.cons k).cons h) l r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeBottom
          ((leftAdjointDoubleCategory.horizontalRepresentation B).rightReductionIso f k h) α) =
      (matesDoubleIso B).hom.map α ≫ (α_ f k h).hom ▷ r.evalAdjunction.r :=
  -- The chosen horizontal composite is ambient composition, so its singleton boundary computes.
  (mates_map_changeBottom _ _).trans
    (congrArg (fun σ ↦ _ ≫ σ ▷ r.evalAdjunction.r)
      (congrArg Iso.hom (leftAdjointDoubleCategory.horizontalEvaluation_rightReductionIso f k h)))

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
        (matesDoubleIso B).hom.map α :=
  -- Evaluation of the singleton path is its liftHom generator.
  (mates_map_changeTop _ _).trans
    (congrArg (fun σ ↦ l.evalAdjunction.r ◁ σ ≫ _)
      (congrArg Iso.inv (leftAdjointDoubleCategory.horizontalEvaluation_rebracketHorizontalIso hf)))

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
        (Prefunctor.rebracketIso (Prefunctor.id B) hg).hom ▷ r.evalAdjunction.r :=
  -- Evaluation of the singleton path is its liftHom generator.
  (mates_map_changeBottom _ _).trans
    (congrArg (fun σ ↦ _ ≫ σ ▷ r.evalAdjunction.r)
      (congrArg Iso.hom (leftAdjointDoubleCategory.horizontalEvaluation_rebracketHorizontalIso hg)))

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
          (Prefunctor.rebracketIso (Prefunctor.id B) hg).hom ▷ r.evalAdjunction.r :=
  -- Evaluation of each singleton boundary is its liftHom generator.
  (mates_map_changeBottom_rebracketHorizontalIso hg _).trans
    ((congrArg (· ≫ _) (mates_map_changeTop_rebracketHorizontalIso hf α)).trans
      (Category.assoc _ _ _))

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

/-- Taking mates sends the left-adjoint horizontal rebracketing isomorphism to the
right-adjoint one. -/
@[simp]
theorem mates_horizontalGlobularFunctor_mapIso_rebracketHorizontalIso
    {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
      (leftAdjointDoubleCategory.rebracketHorizontalIso hf) =
      rebracketHorizontalIso hf :=
  -- `rightAdjointDoubleCategory.rebracketHorizontalIso` is defined as this mates image.
  (rfl)

/-- Taking the inverse mate sends the right-adjoint horizontal rebracketing isomorphism back
to the left-adjoint one. -/
@[simp]
theorem mates_inv_horizontalGlobularFunctor_mapIso_rebracketHorizontalIso
    {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    ((matesDoubleIso B).inv.horizontalGlobularFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
      (rebracketHorizontalIso hf) =
      leftAdjointDoubleCategory.rebracketHorizontalIso hf :=
  mates_inv_horizontalGlobularFunctor_mapIso_hom _

/-- Evaluating a right-adjoint horizontal rebracketing isomorphism recovers
`Prefunctor.rebracketIso`. -/
@[simp]
theorem horizontalEvaluation_rebracketHorizontalIso
    {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    (horizontalEvaluation B ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
      (rebracketHorizontalIso hf) = Prefunctor.rebracketIso (Prefunctor.id B) hf := by
  rw [← mates_horizontalGlobularFunctor_mapIso_rebracketHorizontalIso]
  apply Iso.ext
  exact (Functor.mapIso_hom _ _).trans
    ((horizontalEvaluation_mates_map _).trans
      (congrArg Iso.hom (leftAdjointDoubleCategory.horizontalEvaluation_rebracketHorizontalIso hf)))

/-- Rebracketing a formal composite to itself gives the identity globular isomorphism in
`R(B)`. -/
@[simp]
theorem rebracketHorizontalIso_refl {a b : FreeBicategory B} (f : a ⟶ b) :
    rebracketHorizontalIso (B := B) (f := f) rfl = Iso.refl _ := by
  have h := congrArg ((matesDoubleIso B).hom.horizontalGlobularFunctor
      ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
    (leftAdjointDoubleCategory.rebracketHorizontalIso_refl f)
  exact h.trans (Functor.mapIso_refl _ _)

/-- Reversing a change of horizontal bracketing reverses the right-adjoint globular
comparison. -/
theorem rebracketHorizontalIso_symm {a b : FreeBicategory B} {f f' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f') :
    rebracketHorizontalIso hf.symm = (rebracketHorizontalIso hf).symm := by
  have h := congrArg ((matesDoubleIso B).hom.horizontalGlobularFunctor
      ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
    (leftAdjointDoubleCategory.rebracketHorizontalIso_symm hf)
  exact h.trans (Functor.mapIso_symm _ _)

/-- Consecutive changes of horizontal bracketing in `R(B)` compose to the canonical
comparison. -/
@[simp]
theorem rebracketHorizontalIso_trans {a b : FreeBicategory B} {f f' f'' : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    (hf' : FreeBicategory.normalizeAux Path.nil f' = FreeBicategory.normalizeAux Path.nil f'') :
    rebracketHorizontalIso hf ≪≫ rebracketHorizontalIso hf' =
      rebracketHorizontalIso (hf.trans hf') := by
  have h := congrArg ((matesDoubleIso B).hom.horizontalGlobularFunctor
      ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
    (leftAdjointDoubleCategory.rebracketHorizontalIso_trans hf hf')
  exact (Functor.mapIso_trans _ _ _).symm.trans h

/-- Rebracketing adjacent formal composites in `R(B)` is the horizontal paste of their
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
      (rightAdjointDoubleCategory B).hCompIso
        (rebracketHorizontalIso hf) (rebracketHorizontalIso hg) ≪≫
      (horizontalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id B) f')
        (FreeBicategory.liftHom (Prefunctor.id B) g') := by
  refine (congrArg ((matesDoubleIso B).hom.horizontalGlobularFunctor
      ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj c)).mapIso
    (leftAdjointDoubleCategory.rebracketHorizontalIso_comp hf hg)).trans ?_
  refine (Functor.mapIso_trans _ _ _).trans (congrArg₂ Iso.trans ?_ ?_)
  · exact (Functor.mapIso_symm _ _).trans
      (congrArg Iso.symm (mates_horizontalGlobularFunctor_mapIso_mulIso _ _))
  · refine (Functor.mapIso_trans _ _ _).trans (congrArg₂ Iso.trans ?_ ?_)
    · exact mates_horizontalGlobularFunctor_mapIso_hCompIso _ _
    · exact mates_horizontalGlobularFunctor_mapIso_mulIso _ _

/-- Every formal coherence isomorphism gives the singleton image of its evaluated right-adjoint
comparison. -/
theorem rebracketHorizontalIso_eq_map₂Iso {a b : FreeBicategory B} {f g : a ⟶ b} (e : f ≅ g) :
    rebracketHorizontalIso (FreeBicategory.normalizeAux_congr Path.nil e.hom) =
      ((rightAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
        ((generatorInclusion B).map₂Iso
          ((FreeBicategory.lift (Prefunctor.id B)).map₂Iso e)) := by
  apply Iso.ext
  apply (horizontalEvaluation B ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).map_injective
  rw [← Functor.mapIso_hom, horizontalEvaluation_rebracketHorizontalIso,
    Prefunctor.rebracketIso_eq_map₂Iso (Prefunctor.id B) e]
  -- Singleton insertion and `map₂Iso` compute to `generatorEvaluation.map₂`.
  exact (generatorEvaluation_generatorInclusion_map₂ B
    (((FreeBicategory.lift (Prefunctor.id B)).map₂Iso e).hom)).symm

/-- Reassociating three formal composites gives the singleton image of the right-adjoint
horizontal generator associator on their evaluated arrows. -/
@[simp]
theorem rebracketHorizontalIso_assoc {a b c d : FreeBicategory B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    rebracketHorizontalIso (B := B) (f := (f ≫ g) ≫ h) (f' := f ≫ (g ≫ h)) rfl =
      ((rightAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj d)).mapIso
        (@CategoryTheory.Bicategory.associator
          (horizontalRepresentation B).GeneratorBicategory _
          ⟨(Prefunctor.id B).obj a⟩ ⟨(Prefunctor.id B).obj b⟩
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

/-- Deleting a formal left identity gives the singleton image of the right-adjoint horizontal
generator left unitor on the evaluated arrow. -/
@[simp]
theorem rebracketHorizontalIso_id_comp {a b : FreeBicategory B} (f : a ⟶ b) :
    rebracketHorizontalIso (B := B) (f := 𝟙 a ≫ f) (f' := f) rfl =
      ((rightAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
        (@CategoryTheory.Bicategory.leftUnitor
          (horizontalRepresentation B).GeneratorBicategory _
          ⟨(Prefunctor.id B).obj a⟩ ⟨(Prefunctor.id B).obj b⟩
          (FreeBicategory.liftHom (Prefunctor.id B) f)) := by
  rw [rebracketHorizontalIso_eq_map₂Iso (λ_ f)]
  congr 1
  apply Iso.ext
  exact eq_of_heq ((generatorInclusion B).map₂_leftUnitor_hom_heq
    (FreeBicategory.liftHom (Prefunctor.id B) f))

/-- Deleting a formal right identity gives the singleton image of the right-adjoint horizontal
generator right unitor on the evaluated arrow. -/
@[simp]
theorem rebracketHorizontalIso_comp_id {a b : FreeBicategory B} (f : a ⟶ b) :
    rebracketHorizontalIso (B := B) (f := f ≫ 𝟙 b) (f' := f) rfl =
      ((rightAdjointDoubleCategory B).singletonFunctor
        ((Prefunctor.id B).obj a) ((Prefunctor.id B).obj b)).mapIso
        (@CategoryTheory.Bicategory.rightUnitor
          (horizontalRepresentation B).GeneratorBicategory _
          ⟨(Prefunctor.id B).obj a⟩ ⟨(Prefunctor.id B).obj b⟩
          (FreeBicategory.liftHom (Prefunctor.id B) f)) := by
  rw [rebracketHorizontalIso_eq_map₂Iso (ρ_ f)]
  congr 1
  apply Iso.ext
  exact eq_of_heq ((generatorInclusion B).map₂_rightUnitor_hom_heq
    (FreeBicategory.liftHom (Prefunctor.id B) f))

/-- Changing the top path of a right-adjoint square along `rebracketHorizontalIso` precomposes
by the inverse canonical comparison whiskered on the left by the evaluated right adjoint. -/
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
  (changeTop_eq _ _).trans
    (congrArg (fun σ ↦ l.evalAdjunction.r ◁ σ ≫ β)
      (congrArg Iso.inv (horizontalEvaluation_rebracketHorizontalIso hf)))

/-- Changing the bottom path of a right-adjoint square along `rebracketHorizontalIso`
postcomposes by the forward canonical comparison whiskered on the right by the evaluated
right adjoint. -/
theorem changeBottom_rebracketHorizontalIso {a b : B} {c d : FreeBicategory B}
    {p : Path a b} {g g' : c ⟶ d}
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g')
    {l : @Path B (adjunctionQuiver B) a ((Prefunctor.id B).obj c)}
    {r : @Path B (adjunctionQuiver B) b ((Prefunctor.id B).obj d)}
    (β : (rightAdjointDoubleCategory B).Cell p
      (FreeBicategory.liftHom (Prefunctor.id B) g).toPath l r) :
    (rightAdjointDoubleCategory B).changeBottom (rebracketHorizontalIso hg) β =
      β ≫ (Prefunctor.rebracketIso (Prefunctor.id B) hg).hom ▷ r.evalAdjunction.r :=
  (changeBottom_eq _ _).trans
    (congrArg (fun σ ↦ β ≫ σ ▷ r.evalAdjunction.r)
      (congrArg Iso.hom (horizontalEvaluation_rebracketHorizontalIso hg)))

/-- Taking the inverse mate after changing the top path of a right-adjoint square along
`rebracketHorizontalIso` precomposes by the inverse canonical comparison. -/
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
  (cellEquiv_mates_inv_map_changeTop _ _).trans
    (congrArg (fun σ ↦ σ ▷ r.evalAdjunction.l ≫ _)
      (congrArg Iso.inv (horizontalEvaluation_rebracketHorizontalIso hf)))

/-- Taking the inverse mate after changing the bottom path of a right-adjoint square along
`rebracketHorizontalIso` postcomposes by the forward canonical comparison. -/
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
  (cellEquiv_mates_inv_map_changeBottom _ _).trans
    (congrArg (fun σ ↦ _ ≫ l.evalAdjunction.l ◁ σ)
      (congrArg Iso.hom (horizontalEvaluation_rebracketHorizontalIso hg)))

/-- Simultaneously rebracketing both horizontal boundaries of a right-adjoint square commutes
with taking the inverse mate, in an arbitrary bicategory without strictness. -/
theorem cellEquiv_mates_inv_map_changeBottom_changeTop_rebracketHorizontalIso
    {a b c d : FreeBicategory B} {f f' : a ⟶ b} {g g' : c ⟶ d}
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
  -- The evaluated codomain is `op ((F₁ ≫ F₂) ≫ F₃)` by `verticalEvaluation_obj`,
  -- `Path.evalAdjunction_cons_cons` and `verticalRepresentation_mul` (all `rfl`).
  exact eq_of_heq ((heq_of_eq (Functor.mapIso_hom _ _)).trans
    ((heq_of_eq (verticalRepresentation_repIso_hom _)).trans (eqToHom_heq_id_cod _ _ _)))

/-- Evaluating the right-associated reduction of a length-three vertical path of specified
adjunctions gives the reversed adjunction associator in the 2-cell dual. -/
@[simp]
theorem verticalEvaluation_rightReductionIso {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    (verticalEvaluation B a d).mapIso
        ((verticalRepresentation B).rightReductionIso F₁ F₂ F₃) =
      (@CategoryTheory.Bicategory.associator (Adj B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).symm.op := by
  have hrep := congrArg (fun i ↦ ((verticalEvaluation B a d).mapIso i).hom)
    ((verticalRepresentation B).repIso_triple_symm_trans_rightReductionIso F₁ F₂ F₃)
  rw [Functor.mapIso_trans, Iso.trans_hom, Functor.mapIso_symm, Iso.symm_hom, Functor.mapIso_inv,
    verticalRepresentation_repIso_inv] at hrep
  have he : ((verticalEvaluation B a d).mapIso
      ((verticalRepresentation B).rightReductionIso F₁ F₂ F₃)).hom ≍
      ((verticalEvaluation B a d).map
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a d).map
          (@CategoryTheory.Bicategory.associator
            (verticalRepresentation B).GeneratorBicategory _
            ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom)) :=
    (eqToHom_comp_heq _ _).symm.trans (heq_of_eq hrep)
  have hassoc : (((leftAdjointDoubleCategory.verticalEvaluation B a d).map
      (((leftAdjointDoubleCategory B).transpose.singletonFunctor a d).map
        (@CategoryTheory.Bicategory.associator
          (verticalRepresentation B).GeneratorBicategory _
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom))).unop =
      (@CategoryTheory.Bicategory.associator (Adj B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).inv :=
    (congrArg Quiver.Hom.unop (verticalEvaluation_map_associator_hom F₁ F₂ F₃)).trans
      (Co.unop_associator_hom _ _ _)
  apply Iso.ext
  apply Quiver.Hom.unop_inj
  exact (congrArg Quiver.Hom.unop (eq_of_heq he)).trans hassoc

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
  let α := ((leftAdjointDoubleCategory B).transpose.singletonFunctor a d).map
    (@CategoryTheory.Bicategory.associator
      (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom
  have hcell : verticalCellEquiv _ _ α.cell = ((verticalEvaluation B a d).map α).unop.τl :=
    (congrArg (verticalCellEquiv _ _) (VerticalGlobular.homEquiv_apply α)).symm.trans
      (verticalEvaluation_map_τl B α).symm
  have hc : ((verticalEvaluation B a d).map α).unop =
      (@CategoryTheory.Bicategory.associator (Adj B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).inv :=
    (congrArg Quiver.Hom.unop (verticalEvaluation_map_associator_hom F₁ F₂ F₃)).trans
      (Co.unop_associator_hom _ _ _)
  exact hcell.trans ((congrArg (fun σ ↦ σ.τl) hc).trans (Adj.associator_inv_τl F₁ F₂ F₃))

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
  have hm : (((matesDoubleIso B).hom.verticalGlobularFunctor a d).mapIso
      ((leftAdjointDoubleCategory.verticalRepresentation B).rightReductionIso F₁ F₂ F₃)).hom.cell =
      (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalRepresentation B).rightReductionIso
          F₁ F₂ F₃).hom.cell :=
    (congrArg HorizontalGlobular.Hom.cell (Functor.mapIso_hom _ _)).trans
      (StrictDoubleFunctor.verticalGlobularFunctor_map_cell _ _)
  have hred := eq_of_heq
    ((representedMatesDoubleIso B).hom.vertical.map_rightReduction_heq F₁ F₂ F₃)
  rw [← HorizontalRepresentation.rightReductionIso_hom,
    ← HorizontalRepresentation.rightReductionIso_hom] at hred
  exact hm.trans hred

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
  have hc := verticalGlobular_cell
    (((rightAdjointDoubleCategory B).transpose.singletonFunctor a d).map
      (@CategoryTheory.Bicategory.associator
        (rightAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
        ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom)
  have hm : (verticalEvaluation B a d).map
      (((rightAdjointDoubleCategory B).transpose.singletonFunctor a d).map
        (@CategoryTheory.Bicategory.associator
          (rightAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom) =
      (leftAdjointDoubleCategory.verticalEvaluation B a d).map
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a d).map
          (@CategoryTheory.Bicategory.associator
            (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
            ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom) := by
    refine (congrArg (verticalEvaluation B a d).map
      (HorizontalGlobular.hom_ext (mates_map_verticalAssociator_hom F₁ F₂ F₃).symm)).trans ?_
    exact verticalEvaluation_mates_map _
  have hτ : ((verticalEvaluation B a d).map
      (((rightAdjointDoubleCategory B).transpose.singletonFunctor a d).map
        (@CategoryTheory.Bicategory.associator
          (rightAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory _
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom)).unop.τr = (α_ F₃.r F₂.r F₁.r).inv := by
    have h1 := (congrArg Quiver.Hom.unop
      (hm.trans (leftAdjointDoubleCategory.verticalEvaluation_map_associator_hom F₁ F₂ F₃))).trans
      (Co.unop_associator_hom _ _ _)
    exact (congrArg Adj.Hom₂.τr h1).trans (Adj.associator_inv_τr F₁ F₂ F₃)
  exact hc.trans (congrArg (fun σ ↦ (ρ_ _).hom ≫ σ ≫ (λ_ _).inv) hτ)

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
    -- `(α_ F₁ F₂ F₃).symm.op.inv.unop` unfolds to `(α_ F₁ F₂ F₃).hom` (`Iso.op_inv`,
    -- `Iso.symm_inv`, `Quiver.Hom.unop_op`; all `rfl`), so `Adj.associator_hom_τr` applies.
    exact (congrArg (fun i ↦ i.inv.unop.τr)
      (leftAdjointDoubleCategory.verticalEvaluation_rightReductionIso F₁ F₂ F₃)).trans
        (Adj.associator_hom_τr F₁ F₂ F₃)
  -- The chosen vertical representative is the full composite adjunction.
  exact (mates_map_changeLeft _ _).trans (congrArg (fun σ ↦ σ ▷ p.eval ≫ _) hinv)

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
    -- `(α_ F₁ F₂ F₃).symm.op.hom.unop` unfolds to `(α_ F₁ F₂ F₃).inv` (`Iso.op_hom`,
    -- `Iso.symm_hom`, `Quiver.Hom.unop_op`; all `rfl`), so `Adj.associator_inv_τr` applies.
    exact (congrArg (fun i ↦ i.hom.unop.τr)
      (leftAdjointDoubleCategory.verticalEvaluation_rightReductionIso F₁ F₂ F₃)).trans
        (Adj.associator_inv_τr F₁ F₂ F₃)
  -- The chosen vertical representative is the full composite adjunction.
  exact (mates_map_changeRight _ _).trans (congrArg (fun σ ↦ _ ≫ q.eval ◁ σ) hhom)

end rightAdjointDoubleCategory

end TauCeti.Bicategory
