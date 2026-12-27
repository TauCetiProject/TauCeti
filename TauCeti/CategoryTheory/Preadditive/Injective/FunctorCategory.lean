/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import TauCeti.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Preadditive.Projective.FunctorCategory

/-!
# Injective objects of functor categories

This file proves that a functor category `J ⥤ C` has enough injectives when `C` has, and that an
injective functor sends epimorphisms to split epimorphisms. It is used to compute derived functors
on categories of diagrams, such as the derived functors of the limit of a tower.

## Main results

The first two results assume that `C` has zero morphisms and coproducts indexed by the hom-types of
`J`, so that evaluation has left adjoints.

* `CategoryTheory.Functor.mono_of_ι_comp_app_evaluationLeftAdjoint`: an epimorphism `a ⟶ b` of
  `J` induces a monomorphism from the left adjoint of evaluation at `b` to that at `a`.
* `CategoryTheory.Functor.isSplitEpi_map_of_injective`: an injective functor `F : J ⥤ C` sends an
  epimorphism of `J` to a split epimorphism.
* `CategoryTheory.Functor.enoughInjectives`: `J ⥤ C` has enough injectives if `C` has enough
  injectives, pullbacks, products indexed by the hom-types of `J`, and products indexed by the
  objects of `J`. This is dual to `CategoryTheory.functorCategoryEnoughProjectives`.

## References

* C. A. Weibel, *An introduction to homological algebra*, §2.3.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C]

section LeftAdjoint

variable [∀ a b : J, HasCoproductsOfShape (a ⟶ b) C]

variable [HasZeroMorphisms C]

/-- If `C` has zero morphisms and coproducts indexed by the hom-types of `J`, a morphism between the
functors left adjoint to evaluation at `b` and at `a` which sends the summand of `𝟙 b` to the
summand of an epimorphism `f : a ⟶ b` is a monomorphism. -/
theorem mono_of_ι_comp_app_evaluationLeftAdjoint (X : C) {a b : J} (f : a ⟶ b) [Epi f]
    (i : (evaluationLeftAdjoint C b).obj X ⟶ (evaluationLeftAdjoint C a).obj X)
    (hi : ιEvaluationLeftAdjoint X (𝟙 b) ≫ i.app b = ιEvaluationLeftAdjoint X f) : Mono i := by
  have (t : J) : Mono (i.app t) := by
    have hix (x : b ⟶ t) :
        ιEvaluationLeftAdjoint X x ≫ i.app t = ιEvaluationLeftAdjoint X (f ≫ x) := by
      calc ιEvaluationLeftAdjoint X x ≫ i.app t
        _ = ιEvaluationLeftAdjoint X (𝟙 b) ≫
              ((evaluationLeftAdjoint C b).obj X).map x ≫ i.app t := by
          rw [ιEvaluationLeftAdjoint_map_assoc, Category.id_comp]
        _ = (ιEvaluationLeftAdjoint X (𝟙 b) ≫ i.app b) ≫
              ((evaluationLeftAdjoint C a).obj X).map x := by
          rw [i.naturality, Category.assoc]
        _ = ιEvaluationLeftAdjoint X (f ≫ x) := by rw [hi, ιEvaluationLeftAdjoint_map]
    -- `i.app t` reindexes the coproduct along the injective map `f ≫ ·`.
    let r : (∐ fun _ : b ⟶ t ↦ X) ⟶ ∐ fun _ : a ⟶ t ↦ X := Sigma.map' (f ≫ ·) fun _ ↦ 𝟙 X
    have hr (x : b ⟶ t) : Sigma.ι (fun _ : b ⟶ t ↦ X) x ≫ r = Sigma.ι (fun _ ↦ X) (f ≫ x) := by
      simp [r]
    have hir : i.app t = r := evaluationLeftAdjoint_hom_ext fun x ↦ by
      rw [hix, ιEvaluationLeftAdjoint_eq, ιEvaluationLeftAdjoint_eq]
      exact (hr x).symm
    have : IsSplitMono r := TauCeti.isSplitMono_sigmaMap' (fun _ : a ⟶ t ↦ X) (f ≫ ·)
      fun _ _ h ↦ (cancel_epi f).1 h
    exact hir ▸ (inferInstance : Mono r)
  exact NatTrans.mono_of_mono_app i

/-- If `C` has zero morphisms and coproducts indexed by the hom-types of `J`, an injective functor
`J ⥤ C` sends an epimorphism of `J` to a split epimorphism. -/
theorem isSplitEpi_map_of_injective (F : J ⥤ C) [Injective F] {a b : J} (f : a ⟶ b) [Epi f] :
    IsSplitEpi (F.map f) := by
  obtain ⟨i, hi⟩ := ((evaluationAdjunctionRight C b).homEquiv (F.obj b)
    ((evaluationLeftAdjoint C a).obj (F.obj b))).surjective (ιEvaluationLeftAdjoint (F.obj b) f)
  obtain ⟨e, he⟩ :=
    ((evaluationAdjunctionRight C b).homEquiv (F.obj b) F).surjective (𝟙 (F.obj b))
  simp only [evaluation_obj_obj, evaluationAdjunctionRight_homEquiv_apply] at hi he
  have := mono_of_ι_comp_app_evaluationLeftAdjoint (F.obj b) f i hi
  let e' := Injective.factorThru e i
  refine IsSplitEpi.mk' ⟨(evaluationAdjunctionRight C a).homEquiv _ F e', ?_⟩
  calc (evaluationAdjunctionRight C a).homEquiv _ F e' ≫ F.map f
    _ = ιEvaluationLeftAdjoint (F.obj b) (𝟙 a) ≫
          ((evaluationLeftAdjoint C a).obj (F.obj b)).map f ≫ e'.app b := by
      simp only [evaluation_obj_obj, evaluationAdjunctionRight_homEquiv_apply, Category.assoc,
        e'.naturality]
    _ = (ιEvaluationLeftAdjoint (F.obj b) (𝟙 b) ≫ i.app b) ≫ e'.app b := by
      rw [ιEvaluationLeftAdjoint_map_assoc, Category.id_comp, hi]
    _ = 𝟙 (F.obj b) := by
      rw [Category.assoc, ← NatTrans.comp_app, Injective.comp_factorThru, he]

end LeftAdjoint

/-- `J ⥤ C` has enough injectives if `C` has enough injectives, pullbacks, products indexed by the
hom-types of `J`, and products indexed by the objects of `J`. This is dual to
`CategoryTheory.functorCategoryEnoughProjectives`. -/
instance enoughInjectives [EnoughInjectives C] [HasPullbacks C]
    [∀ a b : J, HasProductsOfShape (a ⟶ b) C] [HasProductsOfShape J C] :
    EnoughInjectives (J ⥤ C) := by
  -- This is `functorCategoryEnoughProjectives` for `Jᵒᵖ ⥤ Cᵒᵖ`, the opposite category of `J ⥤ C`.
  have (a b : Jᵒᵖ) : HasCoproductsOfShape (a ⟶ b) Cᵒᵖ :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (opEquiv a b).symm)
  have : HasCoproductsOfShape Jᵒᵖ Cᵒᵖ :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Opposite.equivToOpposite)
  have : EnoughProjectives (J ⥤ C)ᵒᵖ := (opUnopEquiv J C).enoughProjectives_iff.2 inferInstance
  exact Injective.enoughInjectives_of_enoughProjectives_op

end CategoryTheory.Functor
