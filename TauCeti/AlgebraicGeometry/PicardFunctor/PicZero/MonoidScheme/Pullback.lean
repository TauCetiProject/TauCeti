/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom
import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Basic

/-!
# Pullback of the translation-invariant rigidified Picard functor

A homomorphism of monoid schemes induces a map of their translation-invariant
rigidified Picard functors in the opposite direction. The Mumford class commutes
with pullback along the induced homomorphism on every geometric fibre.

## References

* `relativePicardDegreeZeroFppfSheafPullback` in
  `TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Pullback` for the analogous
  pullback on degree-zero Picard classes.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonObj Opposite TauCeti.AlgebraicGeometry TauCeti.GroupScheme

namespace CategoryTheory.Over.Hom

universe u

noncomputable section

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G H : Over S} [MonObj G] [MonObj H]

/-- Pulling a rigidified class back along a monoid homomorphism preserves the
triviality of its Mumford class on geometric fibres. -/
theorem rigidifiedPicardFunctorPullback_app_mem_rigidifiedPicardZeroSubgroup
    (f : G ⟶ H) [IsMonHom f]
    (T : (Over S)ᵒᵖ)
    (a : RigidifiedLineBundleClass (baseChangeSection H.hom η[H].left
      (η[H].w.trans Over.tensorUnit_hom) T.unop))
    (ha : a ∈ rigidifiedPicardZeroSubgroup H T.unop) :
    (rigidifiedPicardFunctorPullback
        (η[G].w.trans Over.tensorUnit_hom) (η[H].w.trans Over.tensorUnit_hom)
        f (Over.one_hom_left f)).app T a ∈
      rigidifiedPicardZeroSubgroup G T.unop := by
  have h := rigidifiedPicardFunctorPullback_app_apply
    (η[G].w.trans Over.tensorUnit_hom) (η[H].w.trans Over.tensorUnit_hom)
    f (Over.one_hom_left f) T a
  refine h ▸ (mem_rigidifiedPicardZeroSubgroup_iff G).2 ?_
  have ha' := (mem_rigidifiedPicardZeroSubgroup_iff H).1 ha
  intro Ω _ _ t
  let b := Over.pullbackLeftHom (t ≫ T.unop.hom) f
  have hb : fiberToBaseChange G.hom t ≫ (T.unop ◁ f).left =
      b.left ≫ fiberToBaseChange H.hom t := by
    apply pullback.hom_ext <;> simp [b, Over.whiskerLeft_left, fiberToBaseChange]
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
      f (Over.one_hom_left f))
    fun T a ↦ rigidifiedPicardFunctorPullback_app_mem_rigidifiedPicardZeroSubgroup f T _
      (rigidifiedPicardZeroFunctorι_app_mem H a)

/-- Forgetting the fibrewise condition commutes with pullback. -/
@[reassoc (attr := simp)]
theorem rigidifiedPicardZeroFunctorPullback_comp_ι (f : G ⟶ H) [IsMonHom f] :
    rigidifiedPicardZeroFunctorPullback f ≫ rigidifiedPicardZeroFunctorι G =
      rigidifiedPicardZeroFunctorι H ≫ rigidifiedPicardFunctorPullback
        (η[G].w.trans Over.tensorUnit_hom) (η[H].w.trans Over.tensorUnit_hom)
        f (Over.one_hom_left f) := by
  unfold rigidifiedPicardZeroFunctorPullback
  exact rigidifiedPicardZeroFunctor.lift_comp_ι _ _ _

/-- The underlying rigidified class of a pulled-back `Pic⁰` class is the rigidified pullback. -/
@[simp]
theorem rigidifiedPicardZeroFunctorPullback_ι_app (f : G ⟶ H) [IsMonHom f]
    (T : (Over S)ᵒᵖ) (a : (rigidifiedPicardZeroFunctor H).obj T) :
    (rigidifiedPicardZeroFunctorι G).app T ((f.rigidifiedPicardZeroFunctorPullback).app T a) =
      (rigidifiedPicardFunctorPullback
        (η[G].w.trans Over.tensorUnit_hom) (η[H].w.trans Over.tensorUnit_hom)
        f (Over.one_hom_left f)).app T ((rigidifiedPicardZeroFunctorι H).app T a) := by
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (f.rigidifiedPicardZeroFunctorPullback_comp_ι) T) a

/-- The line-bundle class underlying rigidified `Pic⁰` pullback is the ordinary pullback
along the induced map of families. -/
theorem toLineBundleClass_rigidifiedPicardZeroFunctorPullback_app (f : G ⟶ H) [IsMonHom f]
    (T : (Over S)ᵒᵖ) (a : (rigidifiedPicardZeroFunctor H).obj T) :
    RigidifiedLineBundleClass.toLineBundleClass
        ((rigidifiedPicardZeroFunctorι G).app T ((f.rigidifiedPicardZeroFunctorPullback).app T a)) =
      LineBundleClass.pullback (Over.pullbackLeftMap T.unop.hom f)
        (RigidifiedLineBundleClass.toLineBundleClass
          ((rigidifiedPicardZeroFunctorι H).app T a)) := by
  -- The functor object unfolds to rigidified classes at default transparency. Compose
  -- the equations as terms so the ascription can use that unfolding.
  apply Eq.trans (congrArg RigidifiedLineBundleClass.toLineBundleClass
    (rigidifiedPicardZeroFunctorPullback_ι_app f T a))
  let a' : RigidifiedLineBundleClass
      (baseChangeSection H.hom η[H].left (η[H].w.trans Over.tensorUnit_hom) T.unop) :=
    (rigidifiedPicardZeroFunctorι H).app T a
  apply Eq.trans (congrArg RigidifiedLineBundleClass.toLineBundleClass
    (rigidifiedPicardFunctorPullback_app_apply
      (η[G].w.trans Over.tensorUnit_hom) (η[H].w.trans Over.tensorUnit_hom)
      f (Over.one_hom_left f) T a'))
  have hmap : (T.unop ◁ f).left = Over.pullbackLeftMap T.unop.hom f := by
    apply pullback.hom_ext <;> simp
  rw [← hmap]
  exact RigidifiedLineBundleClass.toLineBundleClass_pullback _ a'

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
      (Over.one_hom_left f) (Over.one_hom_left g))

/-- Applying two rigidified `Pic⁰` pullbacks successively pulls back along their composite. -/
@[simp]
theorem rigidifiedPicardZeroFunctorPullback_comp_app {J : Over S} [MonObj J]
    (f : G ⟶ H) (g : H ⟶ J) [IsMonHom f] [IsMonHom g]
    (T : (Over S)ᵒᵖ) (a : (rigidifiedPicardZeroFunctor J).obj T) :
    f.rigidifiedPicardZeroFunctorPullback.app T
        (g.rigidifiedPicardZeroFunctorPullback.app T a) =
      (f ≫ g).rigidifiedPicardZeroFunctorPullback.app T a := by
  rw [rigidifiedPicardZeroFunctorPullback_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]

open scoped CategoryTheory.MonObj in
/-- Pullback along the unit-valued map gives the trivial rigidified `Pic⁰` class. -/
@[simp]
theorem rigidifiedPicardZeroFunctorPullback_one_app (T : (Over S)ᵒᵖ)
    (a : (rigidifiedPicardZeroFunctor H).obj T) :
    (Over.Hom.rigidifiedPicardZeroFunctorPullback (1 : G ⟶ H)).app T a = 1 := by
  apply rigidifiedPicardZeroFunctorι_app_injective G T
  rw [map_one]
  apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
    (baseChangeSection_fst G.hom η[G].left _ T.unop)
  -- Compose the class equations as terms: the functor object unfolds at default transparency.
  refine (toLineBundleClass_rigidifiedPicardZeroFunctorPullback_app (1 : G ⟶ H) T a).trans ?_
  refine Eq.trans ?_ RigidifiedLineBundleClass.toLineBundleClass_one.symm
  let a' : RigidifiedLineBundleClass
      (baseChangeSection H.hom η[H].left (η[H].w.trans Over.tensorUnit_hom) T.unop) :=
    (rigidifiedPicardZeroFunctorι H).app T a
  have hunit : LineBundleClass.pullback η[Over.mk (pullback.fst T.unop.hom H.hom)].left
      a'.toLineBundleClass = 1 :=
    RigidifiedLineBundleClass.lineBundleClassPullback_toLineBundleClass_eq_one a'
  change LineBundleClass.pullback (Over.pullbackLeftMap T.unop.hom (1 : G ⟶ H))
    a'.toLineBundleClass = 1
  rw [← Over.pullbackLeftHom_left, Over.pullbackLeftHom_one]
  exact LineBundleClass.pullback_one_point hunit

end

end CategoryTheory.Over.Hom
