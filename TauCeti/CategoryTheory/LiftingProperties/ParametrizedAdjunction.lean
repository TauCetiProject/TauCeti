/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Pushout-products of saturated classes of morphisms

Let `F : C₁ ⥤ C₂ ⥤ C₃` be a bifunctor and let `I₁`, `I₂` and `K` be classes of morphisms of `C₁`,
`C₂` and `C₃`. Suppose that `C₁` and `C₂` have pullbacks and that `C₃` has pushouts. If `F` is part
of an adjunction of two variables and the pushout-product of a morphism of `I₁` and a morphism of
`I₂` always lies in `K.rlp.llp`, then so does the pushout-product of a morphism of `I₁.rlp.llp` and
a morphism of `I₂.rlp.llp` (`CategoryTheory.ParametrizedAdjunction.llp_rlp_ι`). Thus the
pushout-product axiom for cofibrantly generated classes may be checked on generators.

The argument treats one variable at a time. If `C₂` has pullbacks, `C₃` has pushouts and `F` has a
parametrized right adjoint `F ⊣₂ G`, then the condition that the pushout-products with a fixed class
of morphisms of `C₁` have the left lifting property against a class `R` extends from a class `I₂` of
morphisms of `C₂` to `I₂.rlp.llp` (`CategoryTheory.ParametrizedAdjunction.llp_ι_of_llp_rlp`),
because it says that the morphisms of `I₂` have the left lifting property against certain
pullback-homs.

Following Mathlib, an adjunction of two variables is given by two parametrized adjunctions
`F ⊣₂ G` and `F.flip ⊣₂ H`.

## References

* M. Hovey, *Model categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society, 1999, Lemma 4.2.4.
* E. Riehl, *Inductive presentations of generalized Reedy categories*, 2017, Lemma 3.10 and
  Remark 3.11.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.ParametrizedAdjunction

open Limits MorphismProperty

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃] [HasPushouts C₃]
  {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}

/-- Let `C₂` have pullbacks and `C₃` have pushouts, let `F ⊣₂ G` be a parametrized adjunction and
`f₁` a morphism of `C₁`. If the pushout-product of `f₁` with every morphism of `I₂` has the left
lifting property against `R`, then so does the pushout-product of `f₁` with every morphism of
`I₂.rlp.llp`. -/
lemma llp_ι_of_llp_rlp [HasPullbacks C₂] (adj₂ : F ⊣₂ G) {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁}
    {I₂ : MorphismProperty C₂} {R : MorphismProperty C₃}
    (h : ∀ ⦃X₂ Y₂ : C₂⦄ (f₂ : X₂ ⟶ Y₂) (sq : F.PushoutObjObj f₁ f₂), I₂ f₂ → R.llp sq.ι)
    {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂} (sq : F.PushoutObjObj f₁ f₂) (hf₂ : I₂.rlp.llp f₂) :
    R.llp sq.ι := by
  intro X₃ Y₃ p hp
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback G f₁ p
  refine (adj₂.hasLiftingProperty_iff sq sq₁₃).2 (hf₂ _ fun A B i hi ↦ ?_)
  exact (adj₂.hasLiftingProperty_iff (.ofHasPushout F f₁ i) sq₁₃).1 (h i _ hi p hp)

/-- Let `C₁` and `C₂` have pullbacks and `C₃` have pushouts, and let `F` be part of an adjunction of
two variables. If the pushout-product of every morphism of `I₁` with every morphism of `I₂` lies in
`K.rlp.llp`, then so does the pushout-product of every morphism of `I₁.rlp.llp` with every morphism
of `I₂.rlp.llp`. -/
theorem llp_rlp_ι [HasPullbacks C₁] [HasPullbacks C₂] (adj₂ : F ⊣₂ G) (adj₁ : F.flip ⊣₂ H)
    {I₁ : MorphismProperty C₁} {I₂ : MorphismProperty C₂} {K : MorphismProperty C₃}
    (h : ∀ ⦃X₁ Y₁ : C₁⦄ (f₁ : X₁ ⟶ Y₁) ⦃X₂ Y₂ : C₂⦄ (f₂ : X₂ ⟶ Y₂) (sq : F.PushoutObjObj f₁ f₂),
      I₁ f₁ → I₂ f₂ → K.rlp.llp sq.ι)
    {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂} (sq : F.PushoutObjObj f₁ f₂)
    (hf₁ : I₁.rlp.llp f₁) (hf₂ : I₂.rlp.llp f₂) : K.rlp.llp sq.ι :=
  adj₂.llp_ι_of_llp_rlp (fun _ _ i₂ sq' hi₂ ↦
    adj₁.llp_ι_of_llp_rlp (fun _ _ i₁ sq'' hi₁ ↦ h i₁ i₂ sq''.flip hi₁ hi₂) sq'.flip hf₁) sq hf₂

end CategoryTheory.ParametrizedAdjunction
