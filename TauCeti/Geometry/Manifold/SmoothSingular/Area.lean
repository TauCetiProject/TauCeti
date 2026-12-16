/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MinimalGenus
public import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass

/-!
# Area of a two-dimensional homology class

The signed area of a class `A : secondHomology X` for a closed two-form `ω` is normalized so
that `u_*[S]` has area `∫_S u*ω` for a smooth map from a closed oriented connected surface.
This gives the area functional on the integral classes used to label spaces of curves, without
requiring a surface representative as part of the data.

There are two conventions to reconcile. The fundamental class uses `ULift ℤ` coefficients,
whereas `closedFormHomologyPeriod` uses `ℤ`. And the period on the fundamental class is the
*negative* of the oriented integral, by
`TauCeti.closedFormHomologyPeriod_intFundamentalClass_eq_neg_integralTopForm`.
`TauCeti.closedForms.classArea` incorporates both conversions and is natural under smooth maps.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti.closedForms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SigmaCompactSpace X]

/-- The signed area homomorphism of a closed two-form on integral second homology, with the
sign chosen to integrate the form over oriented surfaces. -/
def classArea (σ : closedForms I X 2) : secondHomology X →+ ℝ :=
  -- With coefficients `ℤ`, the homology of `TopCat.toSSet` is definitionally the homology
  -- of `singularChains ℤ`, the domain of the period.
  let φ : secondHomology X →+ ((singularChains ℤ).obj (TopCat.of X)).homology 2 :=
    (uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom
  (-(closedFormHomologyPeriod σ).comp φ)

/-- Area in terms of the de Rham period with integer coefficients. -/
theorem classArea_apply (σ : closedForms I X 2) (A : secondHomology X) :
    classArea σ A =
      -closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom A) := by
  refine (AddMonoidHom.neg_apply _ A).trans ?_
  refine congrArg Neg.neg ((AddMonoidHom.comp_apply _ _ A).trans ?_)
  exact congrArg (closedFormHomologyPeriod σ)
    (congrFun (LinearMap.toAddMonoidHom_coe (uliftIntHomologyIso (TopCat.of X) 2).hom.hom) A)

/-- Adding closed two-forms adds their area homomorphisms. -/
@[simp]
theorem classArea_add (σ τ : closedForms I X 2) :
    classArea (σ + τ) = classArea σ + classArea τ := by
  unfold classArea
  rw [closedFormHomologyPeriod_add]
  exact (congrArg Neg.neg (AddMonoidHom.add_comp _ _ _)).trans (neg_add _ _)

/-- Scaling a closed two-form scales its area homomorphism. -/
@[simp]
theorem classArea_smul (a : ℝ) (σ : closedForms I X 2) :
    classArea (a • σ) = a • classArea σ := by
  unfold classArea
  rw [closedFormHomologyPeriod_smul]
  exact (congrArg Neg.neg (AddMonoidHom.smul_comp _ _ _)).trans (smul_neg _ _).symm

/-- The zero form gives zero area on every class. -/
@[simp]
theorem classArea_zero : classArea (0 : closedForms I X 2) = 0 := by
  unfold classArea
  rw [closedFormHomologyPeriod_zero]
  exact (congrArg Neg.neg (AddMonoidHom.zero_comp _)).trans neg_zero

/-- Negating a closed two-form reverses the sign of its area homomorphism. -/
@[simp]
theorem classArea_neg (σ : closedForms I X 2) : classArea (-σ) = -classArea σ := by
  unfold classArea
  rw [closedFormHomologyPeriod_neg]
  exact congrArg Neg.neg (AddMonoidHom.neg_comp _ _)

/-- Subtracting closed two-forms subtracts their area homomorphisms. -/
@[simp]
theorem classArea_sub (σ τ : closedForms I X 2) :
    classArea (σ - τ) = classArea σ - classArea τ := by
  rw [sub_eq_add_neg σ τ, classArea_add, classArea_neg, sub_eq_add_neg]

/-- Pulling back the form computes the area of the pushed-forward class. -/
theorem classArea_mpullback {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y] [T2Space Y]
    [SigmaCompactSpace Y] {f : X → Y} (hf : ContMDiff I J ∞ f) (σ : closedForms J Y 2)
    (A : secondHomology X) :
    classArea (mpullback f hf 2 σ) A = classArea σ
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨f, hf.continuous⟩)).hom A) := by
  rw [classArea_apply, classArea_apply]
  apply congrArg Neg.neg
  refine (closedFormHomologyPeriod_mpullback hf σ _).trans ?_
  apply congrArg (closedFormHomologyPeriod σ)
  -- Transport the naturality square across the chain and functor presentations of homology.
  rw [ContinuousMap.singularHomologyMap_eq_homologyMap_toSSet_map,
    singularHomologyFunctor_obj_map]
  have h := homologyMap_comp_uliftIntHomologyIso_hom (TopCat.ofHom ⟨f, hf.continuous⟩) 2
  exact (ModuleCat.comp_apply _ _ A).symm.trans
    ((congrArg (fun g ↦ g A) h.symm).trans (ModuleCat.comp_apply _ _ A))

/-- The area of the class carried by a smooth map from a closed oriented connected surface
is the oriented integral of the pulled-back form. -/
theorem classArea_mapFundamentalClass {W K S : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace K] {J : ModelWithCorners ℝ W K} [J.Boundaryless]
    [TopologicalSpace S] [ChartedSpace K S] [IsManifold J ∞ S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace W S] (hW : finrank ℝ W = 1 + 1)
    (o : Manifold.Orientation J S (Fin 2)) {u : S → X} (hu : ContMDiff J I ∞ u)
    (σ : closedForms I X 2) :
    classArea σ ((o.toHomologicalOrientation hW).mapFundamentalClass hW ⟨u, hu.continuous⟩) =
      integralTopForm o (TauCeti.mpullback J I u σ.val.val) := by
  rw [classArea_apply, neg_eq_iff_eq_neg,
    ← closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm
      hW o hu σ]
  rw [uliftIntHomologyIso_hom, ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  exact congrArg _ (HomologicalOrientation.map_uliftIntIso_mapFundamentalClass _ _ _)

end TauCeti.closedForms
