/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom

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

end

end CategoryTheory.Over.Hom
