/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Component
import Mathlib.CategoryTheory.Subfunctor.Image
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.BaseChange

/-!
# Degrees under finite flat pullback of curves

Pullback along a rank-`n` finite flat morphism to a proper family with geometrically integral
fibres of dimension at most one multiplies the fibre degree of a relative Picard class by `n`,
so it takes degree `d` to degree `n * d` over every test scheme.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {X Y : Over S}
  [IsProper Y.hom] [GeometricallyIntegral Y.hom] [RelativeDimensionLE 1 Y.hom]

/-- The geometric fibre degree of the pullback of a Picard class is the original degree
times the constant rank of the finite flat map. -/
theorem relativePicardFppfSheafFiberDegree_pullback_of_finrank_eq (h : X ⟶ Y)
    [IsFinite h.left] [Flat h.left] {n : ℕ} (hn : ∀ y, h.left.finrank y = n)
    {T : (Over S)ᵒᵖ} {K : Type u} [Field K] [IsAlgClosed K]
    (ξ : Spec (.of K) ⟶ T.unop.left) (a : (relativePicardFppfSheaf Y.hom).obj.obj T) :
    relativePicardFppfSheafFiberDegree X.hom ξ
      ((relativePicardFppfSheafPullback h).hom.app T a) =
      n * relativePicardFppfSheafFiberDegree Y.hom ξ a := by
  obtain ⟨b, hb, hp⟩ := exists_relativePicardFppfSheafFiberDegree_pullback_eq_eulerDegree h ξ a
  rw [hb, hp]
  exact LineBundleClass.eulerDegree_pullback_baseChange_of_finrank_eq h hn (ξ ≫ T.unop.hom) b

/-- A rank-`n` finite flat map takes a degree-`d` Picard class to degree `n * d`. -/
theorem mem_relativePicardDegreeFppfSubfunctor_pullback_of_finrank_eq (h : X ⟶ Y)
    [IsFinite h.left] [Flat h.left] {n : ℕ} (hn : ∀ y, h.left.finrank y = n)
    {d : ℤ} {T : (Over S)ᵒᵖ} {a : (relativePicardFppfSheaf Y.hom).obj.obj T}
    (ha : a ∈ (relativePicardDegreeFppfSubfunctor Y.hom d).obj T) :
    (relativePicardFppfSheafPullback h).hom.app T a ∈
      (relativePicardDegreeFppfSubfunctor X.hom (n * d)).obj T := by
  apply (mem_relativePicardDegreeFppfSubfunctor_obj_iff X.hom _).2
  intro K _ _ ξ
  rw [relativePicardFppfSheafFiberDegree_pullback_of_finrank_eq h hn,
    (mem_relativePicardDegreeFppfSubfunctor_obj_iff Y.hom _).1 ha K ξ]

variable (h : X ⟶ Y) [IsFinite h.left] [Flat h.left] {n : ℕ} (hn : ∀ y, h.left.finrank y = n)

/-- Pull back relative Picard classes of degree `d` along a finite flat map of rank `n`. -/
def relativePicardDegreeFppfSubfunctorPullback (d : ℤ) :
    (relativePicardDegreeFppfSubfunctor Y.hom d).toFunctor ⟶
      (relativePicardDegreeFppfSubfunctor X.hom (n * d)).toFunctor :=
  Subfunctor.lift ((relativePicardDegreeFppfSubfunctor Y.hom d).ι ≫
    Functor.whiskerRight (relativePicardFppfSheafPullback h).hom (forget AddCommGrpCat)) (by
      rintro T _ ⟨a, rfl⟩
      exact mem_relativePicardDegreeFppfSubfunctor_pullback_of_finrank_eq h hn a.property)

/-- The map between degree components agrees with full Picard pullback under the inclusions. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeFppfSubfunctorPullback_comp_ι (d : ℤ) :
    relativePicardDegreeFppfSubfunctorPullback h hn d ≫
        (relativePicardDegreeFppfSubfunctor X.hom (n * d)).ι =
      (relativePicardDegreeFppfSubfunctor Y.hom d).ι ≫
        Functor.whiskerRight (relativePicardFppfSheafPullback h).hom (forget AddCommGrpCat) :=
  Subfunctor.lift_ι _ _

/-- The map on degree-component sections pulls back the underlying relative Picard class. -/
@[simp↓]
theorem relativePicardDegreeFppfSubfunctorPullback_app_val {d : ℤ} {T : (Over S)ᵒᵖ}
    (a : (relativePicardDegreeFppfSubfunctor Y.hom d).toFunctor.obj T) :
    ((relativePicardDegreeFppfSubfunctorPullback h hn d).app T a).val =
      (relativePicardFppfSheafPullback h).hom.app T a.val := by
  simpa only [NatTrans.comp_app, types_comp_apply, Functor.whiskerRight_app,
    Subfunctor.ι_app, ConcreteCategory.hom_ofHom, TypeCat.Fun.mk_apply] using
    congrArg (fun f ↦ f a) (congr_app (relativePicardDegreeFppfSubfunctorPullback_comp_ι h hn d) T)

end TauCeti.AlgebraicGeometry
