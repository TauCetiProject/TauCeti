/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fppf.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.BaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-!
# Base change of the Abel–Jacobi morphism

The graph of a point over the new base corresponds to the graph of the same point over the
original base. This identifies the normalized line-bundle classes in the relative Picard
presheaves and then in the degree-zero Picard fppf sheaves.
The unnormalized Abel class of a degree divisor also commutes with base change under
the comparison of degree-divisor functors.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S S' X : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)

section DegreeDivisor

variable [IsProper f] [SmoothOfRelativeDimension 1 f] (n : ℕ) (T : Over S')

local notation "q" => pullback.fst g f
local notation "Tₛ" => Functor.obj (Over.map g) T
local notation "α" => pullbackRightPullbackFstIso g f T.hom
local notation "D" =>
  Functor.obj (Subfunctor.toFunctor (relativeEffectiveCartierDegreeSubfunctor q n)) (op T)

/-- The ambient pullback comparison transports the class of the divisor line bundle. -/
theorem pullback_divisorBundleClass_eq_forgetBase (E : D) :
    LineBundleClass.pullback (α).inv (divisorBundleClass q E.val) =
      divisorBundleClass f ((divisorBaseChangeIso f g n).hom.app (op T) E).val := by
  let F := divisorBaseChangeIso f g n
  have h := divisorBaseChangeIso_hom_app_val f g n T E
  rw [divisorBundleClass_def, divisorBundleClass_def, LineBundleClass.pullback_inv]
  congr 1
  have hE :=
    ((mem_relativeEffectiveCartierSubfunctor_obj_iff q).mp E.val.property).isEffectiveCartier
  have hF := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
    (F.hom.app (op T) E).val.property).isEffectiveCartier
  exact (hE.pullback_mk_toInvertibleSheaf (h ▸ hF)).trans
    (LineBundleClass.mk_toInvertibleSheaf_congr _ hF h.symm)

/-- The unnormalized fppf Abel class of a degree divisor commutes with base change. -/
theorem relativePicardFppfSheafBaseChangeIso_hom_app_abelMap_of_degreeDivisor
    (E : D) :
    (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app (op T)
      ((relativePicardToFppfSheafOfMul q).app (op T) ((abelMap q).app (op T) (ULift.up E.val))) =
    (relativePicardToFppfSheafOfMul f).app (op Tₛ)
      ((abelMap f).app (op Tₛ) (ULift.up ((divisorBaseChangeIso f g n).hom.app (op T) E).val)) := by
  rw [abelMap_app_apply, abelMap_app_apply, relativePicardToFppfSheafOfMul_app_mk,
    relativePicardToFppfSheafOfMul_app_mk,
    relativePicardFppfSheafBaseChangeIso_hom_app_toFppfSheaf_mk,
    pullback_divisorBundleClass_eq_forgetBase]
  -- The remaining expressions use the same test object `(Over.map g).obj T`.
  rfl

end DegreeDivisor

private theorem abelMap_graph_baseChange [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {T : Over S'} (x : T ⟶ Over.mk (pullback.fst g f)) :
    (relativePicardPresheafBaseChangeIso f g).hom.app (op T)
        ((abelMap (pullback.fst g f)).app (op T)
          (ULift.up ((graphDivisor (pullback.fst g f)).app (op T) x))) =
      (abelMap f).app (op ((Over.map g).obj T))
        (ULift.up ((graphDivisor f).app (op ((Over.map g).obj T))
          (baseChangePointToBase f g x))) := by
  rw [abelMap_app_graphDivisor, abelMap_app_graphDivisor,
    relativePicardPresheafBaseChangeIso_hom_app_mk, LineBundleClass.pullback_inv,
    pullback_graphDivisorIdealClass]

section Presheaf

variable [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- The normalized Abel–Jacobi class of a point on the base-changed curve maps to the
Abel–Jacobi class of the same point over the original base. -/
theorem relativePicardPresheafBaseChangeIso_hom_app_abelJacobiMap {T : Over S'}
    (x : T ⟶ Over.mk (pullback.fst g f)) :
    (relativePicardPresheafBaseChangeIso f g).hom.app (op T)
        ((abelJacobiMap (pullback.fst g f) (baseChangeSection_fst f x₀ hx₀ (Over.mk g))).app
          (op T) (ULift.up x)) =
      (abelJacobiMap f hx₀).app (op ((Over.map g).obj T))
        (ULift.up (baseChangePointToBase f g x)) := by
  rw [abelJacobiMap_app_apply, map_div, abelMap_graph_baseChange, abelMap_graph_baseChange,
    baseChangePointToBase_basePoint, abelJacobiMap_app_apply]

end Presheaf

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- The degree-zero Picard fppf comparison sends the Abel–Jacobi image of a point on the
base-changed curve to the Abel–Jacobi image of the same point over the original base. -/
theorem relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_abelJacobiMapToPicZeroFppf
    {T : Over S'}
    (x : T ⟶ Over.mk (pullback.fst g f)) :
    (relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op T)
        ((abelJacobiMapToPicZeroFppf (pullback.fst g f)
          (baseChangeSection_fst f x₀ hx₀ (Over.mk g))).app (op T) (ULift.up x)) =
      (abelJacobiMapToPicZeroFppf f hx₀).app (op ((Over.map g).obj T))
        (ULift.up (baseChangePointToBase f g x)) := by
  rw [abelJacobiMapToPicZeroFppf_app_apply,
    relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_toFppfSheaf,
    relativePicardDegreeZeroAddPresheafBaseChangeIso_hom_app_addEquiv_ofMul,
    abelJacobiMapToPicZeroFppf_app_apply]
  refine congrArg ((relativePicardDegreeZeroToFppfSheaf f).app _ ∘
    relativePicardDegreeZeroAddPresheafAddEquiv f _ ∘ Additive.ofMul) ?_
  apply relativePicardDegreeZeroFunctorι_app_injective f _
  simp only [Functor.op_obj, unop_op]
  rw [relativePicardDegreeZeroFunctorι_app_relativePicardDegreeZeroFunctorBaseChangeIso_hom_app
      f g (T := op T),
    relativePicardDegreeZeroFunctorι_app_mk, relativePicardDegreeZeroFunctorι_app_mk,
    abelJacobiMapToPicZero_app_apply_val, abelJacobiMapToPicZero_app_apply_val]
  exact relativePicardPresheafBaseChangeIso_hom_app_abelJacobiMap f g hx₀ x

end

end TauCeti.AlgebraicGeometry
