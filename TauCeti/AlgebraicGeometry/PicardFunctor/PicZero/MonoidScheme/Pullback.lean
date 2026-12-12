/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme

/-!
# Pullback of the translation-invariant rigidified Picard functor

A homomorphism of monoid schemes induces a map of their translation-invariant
rigidified Picard functors in the opposite direction. The Mumford class commutes
with pullback along the induced homomorphism on every geometric fibre.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonObj Opposite TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

noncomputable section

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G H : Over S} [MonObj G] [MonObj H]

private abbrev baseChangeHom {T : Scheme.{u}} (t : T ⟶ S) (f : G ⟶ H) :
    Over.mk (pullback.fst t G.hom) ⟶ Over.mk (pullback.fst t H.hom) :=
  Over.homMk (Over.mk t ◁ f).left (Over.whiskerLeft_left_fst (R := Over.mk t) f)

/-- A homomorphism of monoid schemes carries the unit section to the unit section. -/
lemma unit_comp_left_of_isMonHom (f : G ⟶ H) [IsMonHom f] :
    η[G].left ≫ f.left = η[H].left :=
  congrArg (fun a ↦ a.left) (IsMonHom.one_hom f)

private instance {T : Scheme.{u}} (t : T ⟶ S) (f : G ⟶ H) [IsMonHom f] :
    IsMonHom (baseChangeHom t f) where
  one_hom := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp [baseChangeHom, Over.whiskerLeft_left, Category.assoc]
    · simp [baseChangeHom, Over.whiskerLeft_left, Category.assoc, unit_comp_left_of_isMonHom]
  mul_hom := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp [baseChangeHom, Over.whiskerLeft_left, Over.tensorHom_left, Category.assoc]
    · have hm := congrArg (fun a ↦ Over.Hom.left a) (IsMonHom.mul_hom f)
      rw [Over.comp_left, Over.comp_left, Over.tensorHom_left] at hm
      have hs : (baseChangeHom t f).left ≫ pullback.snd t H.hom =
          pullback.snd t G.hom ≫ f.left :=
        Over.whiskerLeft_left_snd (R := Over.mk t) f
      simp only [Over.comp_left, Category.assoc]
      rw [hs, baseChangeMonObj_mul_left_snd_assoc (G := G) t,
        baseChangeMonObj_mul_left_snd (G := H) t, hm]
      simp only [← Category.assoc]
      congr 1
      apply pullback.hom_ext <;>
        simp [Category.assoc, Over.tensorHom_left, Over.whiskerLeft_left]

/-- Pulling a rigidified class back along a monoid homomorphism preserves the
triviality of its Mumford class on geometric fibres. -/
theorem rigidifiedPicardFunctorPullback_app_mem_zero (f : G ⟶ H) [IsMonHom f]
    (T : (Over S)ᵒᵖ)
    (a : RigidifiedLineBundleClass (baseChangeSection H.hom η[H].left
      (η[H].w.trans Over.tensorUnit_hom) T.unop))
    (ha : a ∈ rigidifiedPicardZeroSubgroup H T.unop) :
    (rigidifiedPicardFunctorPullback
        (η[G].w.trans Over.tensorUnit_hom) (η[H].w.trans Over.tensorUnit_hom)
        f (unit_comp_left_of_isMonHom f)).app T a ∈
      rigidifiedPicardZeroSubgroup G T.unop := by
  have h := rigidifiedPicardFunctorPullback_app_apply
    (η[G].w.trans Over.tensorUnit_hom) (η[H].w.trans Over.tensorUnit_hom)
    f (unit_comp_left_of_isMonHom f) T a
  refine h ▸ (mem_rigidifiedPicardZeroSubgroup_iff G).2 ?_
  have ha' := (mem_rigidifiedPicardZeroSubgroup_iff H).1 ha
  intro Ω _ _ t
  let b := baseChangeHom (t ≫ T.unop.hom) f
  have hb : fiberToBaseChange G.hom t ≫ (T.unop ◁ f).left =
      b.left ≫ fiberToBaseChange H.hom t := by
    apply pullback.hom_ext <;> simp [b, baseChangeHom, Over.whiskerLeft_left, fiberToBaseChange]
  rw [RigidifiedLineBundleClass.toLineBundleClass_pullback, LineBundleClass.pullback_comp,
    hb, ← LineBundleClass.pullback_comp,
    ← pullback_mumfordClass b, ha' Ω t, LineBundleClass.pullback_one]

/-- A monoid homomorphism induces pullback on translation-invariant rigidified
Picard classes over every test scheme. -/
def rigidifiedPicardZeroFunctorPullback (f : G ⟶ H) [IsMonHom f] :
    rigidifiedPicardZeroFunctor H ⟶ rigidifiedPicardZeroFunctor G :=
  rigidifiedPicardZeroFunctor.lift G (H := 𝟭 _)
    (rigidifiedPicardZeroFunctorι H ≫ rigidifiedPicardFunctorPullback
      (η[G].w.trans Over.tensorUnit_hom) (η[H].w.trans Over.tensorUnit_hom)
      f (unit_comp_left_of_isMonHom f))
    fun T a ↦ rigidifiedPicardFunctorPullback_app_mem_zero f T _
      (rigidifiedPicardZeroFunctorι_app_mem H a)

/-- Forgetting the fibrewise condition commutes with pullback. -/
@[reassoc (attr := simp)]
theorem rigidifiedPicardZeroFunctorPullback_comp_ι (f : G ⟶ H) [IsMonHom f] :
    rigidifiedPicardZeroFunctorPullback f ≫ rigidifiedPicardZeroFunctorι G =
      rigidifiedPicardZeroFunctorι H ≫ rigidifiedPicardFunctorPullback
        (η[G].w.trans Over.tensorUnit_hom) (η[H].w.trans Over.tensorUnit_hom)
        f (unit_comp_left_of_isMonHom f) := by
  unfold rigidifiedPicardZeroFunctorPullback
  exact rigidifiedPicardZeroFunctor.lift_comp_ι _ _ _

/-- Pullback along the identity acts identically on translation-invariant rigidified classes. -/
@[simp]
theorem rigidifiedPicardZeroFunctorPullback_id :
    rigidifiedPicardZeroFunctorPullback (𝟙 G) = 𝟙 (rigidifiedPicardZeroFunctor G) := by
  apply (cancel_mono (rigidifiedPicardZeroFunctorι G)).mp
  simp

/-- Pullback of translation-invariant rigidified classes reverses composition. -/
@[reassoc]
theorem rigidifiedPicardZeroFunctorPullback_comp {J : Over S} [MonObj J]
    (f : G ⟶ H) (g : H ⟶ J) [IsMonHom f] [IsMonHom g] :
    rigidifiedPicardZeroFunctorPullback (f ≫ g) =
      rigidifiedPicardZeroFunctorPullback g ≫ rigidifiedPicardZeroFunctorPullback f := by
  apply (cancel_mono (rigidifiedPicardZeroFunctorι G)).mp
  simp only [Category.assoc, rigidifiedPicardZeroFunctorPullback_comp_ι,
    rigidifiedPicardZeroFunctorPullback_comp_ι_assoc]
  exact congrArg (rigidifiedPicardZeroFunctorι J ≫ ·)
    (rigidifiedPicardFunctorPullback_comp _ _ _ f g
      (unit_comp_left_of_isMonHom f) (unit_comp_left_of_isMonHom g))

end

end TauCeti.GroupScheme
