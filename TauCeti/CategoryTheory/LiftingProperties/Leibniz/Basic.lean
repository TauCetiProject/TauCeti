/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import Mathlib.Tactic.TFAE
public import TauCeti.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Leibniz bifunctors

Let `F : C₁ ⥤ C₂ ⥤ C₃` be a bifunctor. The *Leibniz tensor* (or pushout-product) of morphisms
`f₁ : X₁ ⟶ Y₁` and `f₂ : X₂ ⟶ Y₂` is the map `sq.ι` out of the pushout of `F(Y₁, X₂)` and
`F(X₁, Y₂)` over `F(X₁, X₂)` into `F(Y₁, Y₂)`, for `sq : F.PushoutObjObj f₁ f₂`. Dually, for a
bifunctor `G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂`, the *Leibniz cotensor* (or pullback-hom) of `f₁` and
`f₃ : X₃ ⟶ Y₃` is the map `sq.π` into the pullback of `G(X₁, X₃)` and `G(Y₁, Y₃)` over
`G(X₁, Y₃)`, for `sq : G.PullbackObjObj f₁ f₃`.

Given classes of morphisms of the three categories, we define:

* `CategoryTheory.Functor.IsLeftLeibniz F W₁ W₂ W₃`: the Leibniz tensor of a morphism of `W₁` and
  a morphism of `W₂` lies in `W₃`;
* `CategoryTheory.Functor.IsRightLeibniz G W₁ W₃ W₂`: the Leibniz cotensor of a morphism of `W₁`
  and a morphism of `W₃` lies in `W₂`.

When the classes are the left and right classes of weak factorization systems, these are the
conditions on the Leibniz tensor and cotensor in Riehl's left and right Leibniz bifunctors. Riehl
also asks a left Leibniz bifunctor to be cocontinuous in each variable, and a right Leibniz
bifunctor to turn colimits in its first and limits in its second variable into limits. These
conditions are not part of the definitions here; where they are needed they are the separate
hypotheses `PreservesColimitsOfSize` and `PreservesLimitsOfSize`. For the left adjoint of an
adjunction of two variables, cocontinuity in each variable is automatic.

For the left adjoint `F` of an adjunction of two variables, the left Leibniz condition for the
classes `I₁`, `I₂`, `K.rlp.llp` extends from the generating classes `I₁`, `I₂` to the generated
classes `I₁.rlp.llp`, `I₂.rlp.llp` (`CategoryTheory.Functor.IsLeftLeibniz.llp_rlp`).

For a parametrized adjunction `F ⊣₂ G`, the Leibniz tensor of `f₁` and `f₂` has the left lifting
property against `f₃` exactly when `f₂` has it against the Leibniz cotensor of `f₁` and `f₃`
(Mathlib's `CategoryTheory.ParametrizedAdjunction.hasLiftingProperty_iff`). Consequently
`F.IsLeftLeibniz W₁ W₂ W₃.llp ↔ G.IsRightLeibniz W₁ W₃ W₂.rlp`
(`CategoryTheory.ParametrizedAdjunction.isLeftLeibniz_llp_iff`). For an adjunction of two variables,
given by `F ⊣₂ G` and `F.flip ⊣₂ H`, and weak factorization systems `(Lᵢ, Rᵢ)` on the three
categories, the following are then equivalent
(`CategoryTheory.ParametrizedAdjunction.isLeftLeibniz_tfae`): the Leibniz tensor of `F` sends
`L₁ × L₂` into `L₃`; the Leibniz cotensor of `G` sends `L₁ × R₃` into `R₂`; the Leibniz cotensor of
`H` sends `L₂ × R₃` into `R₁`. Such an adjunction of two variables is a *Leibniz two-variable
adjunction*.

## References

* E. Riehl, [*Inductive presentations of generalized Reedy
  categories*](https://emilyriehl.github.io/files/generalized-reedy.pdf), Definitions 3.8 and 3.9,
  Lemma 3.10.
* M. Hovey, *Model categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society, 1999, Lemma 4.2.2.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Limits MorphismProperty

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]

namespace Functor

/-- A bifunctor `F : C₁ ⥤ C₂ ⥤ C₃` is *left Leibniz* for classes of morphisms `W₁`, `W₂`, `W₃`
when the Leibniz tensor (pushout-product) of a morphism of `W₁` and a morphism of `W₂` lies in
`W₃`, for every choice of the pushout. Unlike Riehl's left Leibniz bifunctors, this does not ask
`F` to be cocontinuous in each variable. -/
structure IsLeftLeibniz (F : C₁ ⥤ C₂ ⥤ C₃) (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
    (W₃ : MorphismProperty C₃) : Prop where
  /-- The Leibniz tensor of a morphism of `W₁` and a morphism of `W₂` lies in `W₃`. -/
  mem_ι ⦃X₁ Y₁ : C₁⦄ ⦃f₁ : X₁ ⟶ Y₁⦄ ⦃X₂ Y₂ : C₂⦄ ⦃f₂ : X₂ ⟶ Y₂⦄
    (sq : F.PushoutObjObj f₁ f₂) (hf₁ : W₁ f₁) (hf₂ : W₂ f₂) : W₃ sq.ι

/-- A bifunctor `G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂` is *right Leibniz* for classes of morphisms `W₁`, `W₃`, `W₂`
when the Leibniz cotensor (pullback-hom) of a morphism of `W₁` and a morphism of `W₃` lies in
`W₂`, for every choice of the pullback. Unlike Riehl's right Leibniz bifunctors, this does not ask
`G` to turn colimits in its first variable and limits in its second variable into limits. -/
structure IsRightLeibniz (G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂) (W₁ : MorphismProperty C₁)
    (W₃ : MorphismProperty C₃) (W₂ : MorphismProperty C₂) : Prop where
  /-- The Leibniz cotensor of a morphism of `W₁` and a morphism of `W₃` lies in `W₂`. -/
  mem_π ⦃X₁ Y₁ : C₁⦄ ⦃f₁ : X₁ ⟶ Y₁⦄ ⦃X₃ Y₃ : C₃⦄ ⦃f₃ : X₃ ⟶ Y₃⦄
    (sq : G.PullbackObjObj f₁ f₃) (hf₁ : W₁ f₁) (hf₃ : W₃ f₃) : W₂ sq.π

variable {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
  {W₁ W₁' : MorphismProperty C₁} {W₂ W₂' : MorphismProperty C₂} {W₃ W₃' : MorphismProperty C₃}

/-- Being left Leibniz does not depend on the order of the two variables. -/
@[simp]
lemma isLeftLeibniz_flip_iff : F.flip.IsLeftLeibniz W₂ W₁ W₃ ↔ F.IsLeftLeibniz W₁ W₂ W₃ :=
  ⟨fun h ↦ ⟨fun _ _ _ _ _ _ sq hf₁ hf₂ ↦ h.mem_ι sq.flip hf₂ hf₁⟩,
    fun h ↦ ⟨fun _ _ _ _ _ _ sq hf₂ hf₁ ↦ h.mem_ι sq.flip hf₁ hf₂⟩⟩

/-- The left Leibniz condition is antitone in the classes of the two variables and monotone in the
class of the target. -/
lemma IsLeftLeibniz.mono (h : F.IsLeftLeibniz W₁ W₂ W₃) (h₁ : W₁' ≤ W₁) (h₂ : W₂' ≤ W₂)
    (h₃ : W₃ ≤ W₃') : F.IsLeftLeibniz W₁' W₂' W₃' :=
  ⟨fun _ _ _ _ _ _ sq hf₁ hf₂ ↦ h₃ _ (h.mem_ι sq (h₁ _ hf₁) (h₂ _ hf₂))⟩

/-- The right Leibniz condition is antitone in the classes of the two variables and monotone in the
class of the target. -/
lemma IsRightLeibniz.mono (h : G.IsRightLeibniz W₁ W₃ W₂) (h₁ : W₁' ≤ W₁) (h₃ : W₃' ≤ W₃)
    (h₂ : W₂ ≤ W₂') : G.IsRightLeibniz W₁' W₃' W₂' :=
  ⟨fun _ _ _ _ _ _ sq hf₁ hf₃ ↦ h₂ _ (h.mem_π sq (h₁ _ hf₁) (h₃ _ hf₃))⟩

/-- Let `F` be the left adjoint of an adjunction of two variables, given by `F ⊣₂ G` and
`F.flip ⊣₂ H`. If the Leibniz tensor of `F` sends `I₁ × I₂` into `K.rlp.llp`, then it sends
`I₁.rlp.llp × I₂.rlp.llp` into `K.rlp.llp`: the left Leibniz condition may be checked on
generators. -/
lemma IsLeftLeibniz.llp_rlp [HasPushouts C₃] [HasPullbacks C₁] [HasPullbacks C₂]
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁} (adj₂ : F ⊣₂ G) (adj₁ : F.flip ⊣₂ H) {I₁ : MorphismProperty C₁}
    {I₂ : MorphismProperty C₂} {K : MorphismProperty C₃} (h : F.IsLeftLeibniz I₁ I₂ K.rlp.llp) :
    F.IsLeftLeibniz I₁.rlp.llp I₂.rlp.llp K.rlp.llp :=
  ⟨fun _ _ _ _ _ _ sq hf₁ hf₂ ↦
    adj₂.llp_rlp_ι adj₁ (fun _ _ _ _ _ _ sq' hi₁ hi₂ ↦ h.mem_ι sq' hi₁ hi₂) sq hf₁ hf₂⟩

end Functor

namespace ParametrizedAdjunction

variable {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} (adj₂ : F ⊣₂ G)
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} {W₃ : MorphismProperty C₃}

include adj₂

/-- For a parametrized adjunction `F ⊣₂ G`, if the Leibniz tensor of `F` sends `W₁ × W₂` into the
morphisms with the left lifting property against `W₃`, then the Leibniz cotensor of `G` sends
`W₁ × W₃` into the morphisms with the right lifting property against `W₂`. -/
lemma isRightLeibniz_rlp [HasPushouts C₃] (h : F.IsLeftLeibniz W₁ W₂ W₃.llp) :
    G.IsRightLeibniz W₁ W₃ W₂.rlp :=
  ⟨fun _ _ f₁ _ _ _ sq hf₁ hf₃ _ _ f₂ hf₂ ↦
    (adj₂.hasLiftingProperty_iff (.ofHasPushout F f₁ f₂) sq).1 (h.mem_ι _ hf₁ hf₂ _ hf₃)⟩

/-- For a parametrized adjunction `F ⊣₂ G`, if the Leibniz cotensor of `G` sends `W₁ × W₃` into the
morphisms with the right lifting property against `W₂`, then the Leibniz tensor of `F` sends
`W₁ × W₂` into the morphisms with the left lifting property against `W₃`. -/
lemma isLeftLeibniz_llp [HasPullbacks C₂] (h : G.IsRightLeibniz W₁ W₃ W₂.rlp) :
    F.IsLeftLeibniz W₁ W₂ W₃.llp :=
  ⟨fun _ _ f₁ _ _ _ sq hf₁ hf₂ _ _ f₃ hf₃ ↦
    (adj₂.hasLiftingProperty_iff sq (.ofHasPullback G f₁ f₃)).2 (h.mem_π _ hf₁ hf₃ _ hf₂)⟩

/-- For a parametrized adjunction `F ⊣₂ G`, the Leibniz tensor of `F` sends `W₁ × W₂` into the
morphisms with the left lifting property against `W₃` exactly when the Leibniz cotensor of `G`
sends `W₁ × W₃` into the morphisms with the right lifting property against `W₂`. -/
lemma isLeftLeibniz_llp_iff [HasPushouts C₃] [HasPullbacks C₂] :
    F.IsLeftLeibniz W₁ W₂ W₃.llp ↔ G.IsRightLeibniz W₁ W₃ W₂.rlp :=
  ⟨adj₂.isRightLeibniz_rlp, adj₂.isLeftLeibniz_llp⟩

omit adj₂

/-- Let `F` be the left adjoint of an adjunction of two variables, given by `F ⊣₂ G` and
`F.flip ⊣₂ H`, and let `(L₁, R₁)`, `(L₂, R₂)`, `(L₃, R₃)` be weak factorization systems on the
three categories. The following are equivalent, and then the adjunction of two variables is a
*Leibniz two-variable adjunction*:
* the Leibniz tensor of `F` sends `L₁ × L₂` into `L₃`;
* the Leibniz cotensor of `G` sends `L₁ × R₃` into `R₂`;
* the Leibniz cotensor of `H` sends `L₂ × R₃` into `R₁`.

This is Riehl's Lemma 3.10. -/
theorem isLeftLeibniz_tfae [HasPushouts C₃] [HasPullbacks C₁] [HasPullbacks C₂]
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁} (adj₂ : F ⊣₂ G) (adj₁ : F.flip ⊣₂ H)
    (L₁ R₁ : MorphismProperty C₁) (L₂ R₂ : MorphismProperty C₂) (L₃ R₃ : MorphismProperty C₃)
    [IsWeakFactorizationSystem L₁ R₁] [IsWeakFactorizationSystem L₂ R₂]
    [IsWeakFactorizationSystem L₃ R₃] :
    [F.IsLeftLeibniz L₁ L₂ L₃, G.IsRightLeibniz L₁ R₃ R₂, H.IsRightLeibniz L₂ R₃ R₁].TFAE := by
  have h₁ := rlp_eq_of_wfs L₁ R₁
  have h₂ := rlp_eq_of_wfs L₂ R₂
  have h₃ := llp_eq_of_wfs L₃ R₃
  tfae_have 1 ↔ 2 := by
    rw [← h₃, ← h₂]
    exact adj₂.isLeftLeibniz_llp_iff
  tfae_have 1 ↔ 3 := by
    rw [← Functor.isLeftLeibniz_flip_iff, ← h₃, ← h₁]
    exact adj₁.isLeftLeibniz_llp_iff
  tfae_finish

end ParametrizedAdjunction

end CategoryTheory
