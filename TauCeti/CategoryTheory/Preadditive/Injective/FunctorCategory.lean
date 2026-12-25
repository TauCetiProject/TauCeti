/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Injective objects of functor categories

This file relates injective objects of a functor category `J ⥤ C` to those of `C`, through the
two adjoints of evaluation. It is used to compute derived functors on categories of diagrams, such
as the derived functors of the limit of a tower.

## Main results

* `CategoryTheory.Functor.mono_of_ι_comp_app_evaluationLeftAdjoint`: an epimorphism `a ⟶ b` of
  `J` induces a monomorphism from the left adjoint of evaluation at `b` to that at `a`.
* `CategoryTheory.Functor.isSplitEpi_map_of_injective`: an injective functor `F : J ⥤ C` sends an
  epimorphism of `J` to a split epimorphism.
* `CategoryTheory.Functor.enoughInjectives`: `J ⥤ C` has enough injectives if `C` has enough
  injectives and enough products.

## References

* C. A. Weibel, *An introduction to homological algebra*, §2.3.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C]

/-- A morphism between the functors left adjoint to evaluation at `b` and at `a` which sends the
summand of `𝟙 b` to the summand of an epimorphism `f : a ⟶ b` is a monomorphism. -/
theorem mono_of_ι_comp_app_evaluationLeftAdjoint [HasZeroMorphisms C]
    [∀ a b : J, HasCoproductsOfShape (a ⟶ b) C] (X : C) {a b : J} (f : a ⟶ b) [Epi f]
    (i : (evaluationLeftAdjoint C b).obj X ⟶ (evaluationLeftAdjoint C a).obj X)
    (hi : Sigma.ι (fun _ : b ⟶ b ↦ X) (𝟙 b) ≫ i.app b =
      Sigma.ι (fun _ : a ⟶ b ↦ X) f) : Mono i := by
  classical
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ i fun t ↦ ?_
  -- Reindexing the coproduct along the injective map `f ≫ ·` has an evident retraction.
  refine SplitMono.mono ⟨Sigma.desc fun k : a ⟶ t ↦
    if h : ∃ x : b ⟶ t, f ≫ x = k then Sigma.ι (fun _ : b ⟶ t ↦ X) h.choose else 0,
    Sigma.hom_ext _ _ fun x ↦ ?_⟩
  have hix : Sigma.ι (fun _ : b ⟶ t ↦ X) x ≫ i.app t =
      Sigma.ι (fun _ : a ⟶ t ↦ X) (f ≫ x) := by
    have hx₁ : Sigma.ι (fun _ : b ⟶ b ↦ X) (𝟙 b) ≫
        ((evaluationLeftAdjoint C b).obj X).map x =
          Sigma.ι (fun _ : b ⟶ t ↦ X) x :=
      (Sigma.ι_comp_desc (fun g : b ⟶ b ↦ Sigma.ι (fun _ : b ⟶ t ↦ X) (g ≫ x))
        (𝟙 b)).trans (by rw [Category.id_comp])
    exact (congrArg (· ≫ i.app t) hx₁.symm).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (Sigma.ι (fun _ : b ⟶ b ↦ X) (𝟙 b) ≫ ·) (i.naturality x)).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ ((evaluationLeftAdjoint C a).obj X).map x) hi).trans
        (Sigma.ι_comp_desc (fun g : a ⟶ b ↦ Sigma.ι (fun _ : a ⟶ t ↦ X) (g ≫ x)) f)
  have h : ∃ y : b ⟶ t, f ≫ y = f ≫ x := ⟨x, rfl⟩
  have hx : h.choose = x := (cancel_epi f).1 h.choose_spec
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hix).trans <|
    (Sigma.ι_comp_desc _ _).trans <| (dite_eq_left h).trans <|
    (congrArg (Sigma.ι (fun _ : b ⟶ t ↦ X)) hx).trans (Category.comp_id _).symm

/-- An injective functor sends an epimorphism of the source category to a split epimorphism. -/
theorem isSplitEpi_map_of_injective [HasZeroMorphisms C]
    [∀ a b : J, HasCoproductsOfShape (a ⟶ b) C] (F : J ⥤ C) [Injective F] {a b : J} (f : a ⟶ b)
    [Epi f] : IsSplitEpi (F.map f) := by
  let i : (evaluationLeftAdjoint C b).obj (F.obj b) ⟶
      (evaluationLeftAdjoint C a).obj (F.obj b) :=
    ((evaluationAdjunctionRight C b).homEquiv _ _).symm
      (Sigma.ι (fun _ : a ⟶ a ↦ F.obj b) (𝟙 a) ≫
        ((evaluationLeftAdjoint C a).obj (F.obj b)).map f)
  have hf : Sigma.ι (fun _ : a ⟶ a ↦ F.obj b) (𝟙 a) ≫
      ((evaluationLeftAdjoint C a).obj (F.obj b)).map f =
        Sigma.ι (fun _ : a ⟶ b ↦ F.obj b) f :=
    (Sigma.ι_comp_desc _ _).trans (by rw [Category.id_comp])
  have hi : Sigma.ι (fun _ : b ⟶ b ↦ F.obj b) (𝟙 b) ≫ i.app b =
      Sigma.ι (fun _ : a ⟶ b ↦ F.obj b) f := by
    have h₁ : (evaluationAdjunctionRight C b).homEquiv _ _ i =
        Sigma.ι (fun _ : b ⟶ b ↦ F.obj b) (𝟙 b) ≫ i.app b := by
      simp [evaluationAdjunctionRight]
    exact h₁.symm.trans ((Equiv.apply_symm_apply _ _).trans hf)
  have := mono_of_ι_comp_app_evaluationLeftAdjoint (F.obj b) f i hi
  let e := ((evaluationAdjunctionRight C b).homEquiv _ F).symm (𝟙 (F.obj b))
  let e' := Injective.factorThru e i
  refine IsSplitEpi.mk' ⟨(evaluationAdjunctionRight C a).homEquiv _ F e', ?_⟩
  have he : Sigma.ι (fun _ : b ⟶ b ↦ F.obj b) (𝟙 b) ≫ e.app b = 𝟙 (F.obj b) := by
    simp [e, evaluationAdjunctionRight]
  have hs : (evaluationAdjunctionRight C a).homEquiv _ F e' =
      Sigma.ι (fun _ : a ⟶ a ↦ F.obj b) (𝟙 a) ≫ e'.app a := by
    simp [evaluationAdjunctionRight]
  have hfac : i.app b ≫ e'.app b = e.app b := by
    rw [← NatTrans.comp_app, Injective.comp_factorThru]
  exact (congrArg (· ≫ F.map f) hs).trans <| (Category.assoc _ _ _).trans <|
    (congrArg (Sigma.ι (fun _ : a ⟶ a ↦ F.obj b) (𝟙 a) ≫ ·) (e'.naturality f).symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ e'.app b) (hf.trans hi.symm)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hfac).trans he

/-- A functor category has enough injectives if the target category has enough injectives and the
products needed to form the right adjoints of the evaluation functors. -/
instance enoughInjectives [EnoughInjectives C] [HasPullbacks C]
    [∀ a b : J, HasProductsOfShape (a ⟶ b) C] [HasProductsOfShape J C] :
    EnoughInjectives (J ⥤ C) where
  presentation F := by
    let R (j : J) : J ⥤ C := (evaluationRightAdjoint C j).obj (Injective.under (F.obj j))
    have (j : J) : Injective (R j) :=
      (evaluationAdjunctionLeft C j).map_injective _ inferInstance
    let ι : F ⟶ ∏ᶜ R :=
      Pi.lift fun j ↦ (evaluationAdjunctionLeft C j).homEquiv F _ (Injective.ι (F.obj j))
    have : Mono ι := by
      refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ ι fun j ↦ ?_
      have h : (ι ≫ Pi.π R j).app j ≫
          (evaluationAdjunctionLeft C j).counit.app (Injective.under (F.obj j)) =
            Injective.ι (F.obj j) := by
        rw [Pi.lift_comp_π]
        exact ((evaluationAdjunctionLeft C j).homEquiv_counit ..).symm.trans
          (Equiv.symm_apply_apply _ _)
      rw [NatTrans.comp_app, Category.assoc] at h
      exact mono_of_mono_fac h
    exact ⟨{ J := ∏ᶜ R, f := ι }⟩

end CategoryTheory.Functor
