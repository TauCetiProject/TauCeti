/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.CategoryTheory.Functor.Const
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Projective objects of functor categories

For an object `X` of `C`, Mathlib's `evaluationLeftAdjoint A X` sends `V : A` to the free
corepresentable functor `c ↦ ∐_{X ⟶ c} V`, left adjoint to evaluation at `X`. When evaluation at
`X` preserves epimorphisms, for instance when `A` has pushouts, it preserves projective objects
(`CategoryTheory.preservesProjectiveObjects_evaluationLeftAdjoint`).

Every functor `M : C ⥤ A` is a quotient of the coproduct, over the objects `X` of `C`, of these
functors at projective presentations of `M.obj X`
(`CategoryTheory.epi_sigmaDescEvaluationLeftAdjoint`). So if `A` has enough
projectives and pushouts, so does `C ⥤ A` (`CategoryTheory.functorCategoryEnoughProjectives`); for
abelian `A` this gives projective resolutions of functors by coproducts of free corepresentable
functors, for instance of coefficient systems for the homology of a small category.

When `C` has an initial object `i`, the constant functor functor is left adjoint to evaluation at
`i` (`CategoryTheory.Limits.IsInitial.constEvaluationAdj`). So constant functors at projective
objects are projective (`CategoryTheory.Limits.IsInitial.preservesProjectiveObjects_const`), and
`Ext` out of them vanishes in positive degrees (`CategoryTheory.Abelian.Ext.eq_zero_of_projective`).

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, p. 91.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u v' u'

namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A]
  [∀ a b : C, HasCoproductsOfShape (a ⟶ b) A]

/-- The free corepresentable functor `c ↦ ∐_{X ⟶ c} V` on a projective object `V` is projective,
when evaluation at `X` preserves epimorphisms. -/
instance preservesProjectiveObjects_evaluationLeftAdjoint (X : C)
    [((evaluation C A).obj X).PreservesEpimorphisms] :
    (evaluationLeftAdjoint A X).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (evaluationAdjunctionRight A X)

variable [HasColimitsOfShape (Discrete C) A]

/-- The map from the coproduct of free corepresentables on `V X` to `M` whose component on
`X` is adjoint to `f X : V X ⟶ M.obj X`. -/
def sigmaDescEvaluationLeftAdjoint {M : C ⥤ A} {V : C → A} (f : ∀ X, V X ⟶ M.obj X) :
    (∐ fun X : C ↦ (evaluationLeftAdjoint A X).obj (V X)) ⟶ M :=
  Sigma.desc fun X ↦ ((evaluationAdjunctionRight A X).homEquiv _ _).symm (f X)

@[reassoc (attr := simp)]
lemma ι_sigmaDescEvaluationLeftAdjoint {M : C ⥤ A} {V : C → A}
    (f : ∀ X, V X ⟶ M.obj X) (X : C) :
    Sigma.ι (fun X : C ↦ (evaluationLeftAdjoint A X).obj (V X)) X ≫
      sigmaDescEvaluationLeftAdjoint f = ((evaluationAdjunctionRight A X).homEquiv _ _).symm
        (f X) :=
  Sigma.ι_comp_desc _ _

/-- Objectwise epimorphisms induce an epimorphism from the coproduct of free corepresentables. -/
instance epi_sigmaDescEvaluationLeftAdjoint {M : C ⥤ A} {V : C → A}
    (f : ∀ X, V X ⟶ M.obj X) [∀ X, Epi (f X)] : Epi (sigmaDescEvaluationLeftAdjoint f) := by
  suffices ∀ c, Epi ((sigmaDescEvaluationLeftAdjoint f).app c) from NatTrans.epi_of_epi_app _
  intro c
  -- The map `f c` factors through the identity coefficient in the summand indexed by `c`.
  refine epi_of_epi_fac (f := (evaluationAdjunctionRight A c).unit.app _ ≫
    (Sigma.ι (fun X : C ↦ (evaluationLeftAdjoint A X).obj (V X)) c).app c) (h := f c) ?_
  rw [Category.assoc, ← NatTrans.comp_app, ι_sigmaDescEvaluationLeftAdjoint]
  exact ((evaluationAdjunctionRight A c).homEquiv_unit _ _ _).symm.trans
    (Equiv.apply_symm_apply _ _)

/-- If `A` has enough projectives and pushouts, then so has the functor category `C ⥤ A`: every
functor is a quotient of a coproduct of free corepresentable functors on projective objects. -/
instance functorCategoryEnoughProjectives [EnoughProjectives A] [HasPushouts A] :
    EnoughProjectives (C ⥤ A) where
  presentation M := ⟨{
    p := _
    projective := Projective.of_isColimit_cofan (coproductIsCoproduct _)
    f := sigmaDescEvaluationLeftAdjoint (fun X ↦ Projective.π (M.obj X)) }⟩

end

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A]

/-- If `i` is an initial object of `C` and evaluation at `i` preserves epimorphisms, for instance
when `A` has pushouts, a constant functor `C ⥤ A` at a projective object is projective. -/
theorem Limits.IsInitial.preservesProjectiveObjects_const {i : C} (h : IsInitial i)
    [((evaluation C A).obj i).PreservesEpimorphisms] :
    (Functor.const C : A ⥤ C ⥤ A).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (h.constEvaluationAdj A)

/-- If `C` has an initial object and `A` has pushouts, a constant functor `C ⥤ A` at a projective
object is projective. -/
instance preservesProjectiveObjects_const [HasInitial C] [HasPushouts A] :
    (Functor.const C : A ⥤ C ⥤ A).PreservesProjectiveObjects :=
  initialIsInitial.preservesProjectiveObjects_const

/-- An abelian functor category admits projective resolutions when the coefficient category
has enough projectives and coproducts of size `max u v`. -/
instance functorCategoryHasProjectiveResolutions [Abelian A] [EnoughProjectives A]
    [HasCoproducts.{max u v} A] : HasProjectiveResolutions (C ⥤ A) := by
  have : HasCoproducts.{u} A := hasCoproducts_shrink.{u, v}
  have : HasCoproducts.{v} A := hasCoproducts_shrink.{v, u}
  have : EnoughProjectives (C ⥤ A) := functorCategoryEnoughProjectives
  infer_instance

end CategoryTheory
