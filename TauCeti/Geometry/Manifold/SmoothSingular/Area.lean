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
  -(closedFormHomologyPeriod σ).comp
    (uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom

/-- Area in terms of the de Rham period with integer coefficients. -/
theorem classArea_apply (σ : closedForms I X 2) (A : secondHomology X) :
    classArea σ A = -closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom A) :=
  (rfl)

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
  rw [ContinuousMap.singularHomologyMap_eq_homologyMap_toSSet_map]
  exact congrArg (fun g ↦ g.hom A)
    (homologyMap_comp_uliftIntHomologyIso_hom (TopCat.ofHom ⟨f, hf.continuous⟩) 2).symm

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
  rw [HomologicalOrientation.mapFundamentalClass_def]
  let c := (o.toHomologicalOrientation hW).fundamentalClass hW
  refine (classArea_mpullback hu σ c).symm.trans ?_
  refine (classArea_apply (mpullback u hu 2 σ) c).trans ?_
  have h := closedFormHomologyPeriod_intFundamentalClass_eq_neg_integralTopForm hW o
    (mpullback u hu 2 σ)
  rw [← HomologicalOrientation.uliftIntHomologyIso_hom_fundamentalClass] at h
  exact (congrArg Neg.neg h).trans (by rw [neg_neg, coe_mpullback, SmoothForm.coe_mpullback])

end TauCeti.closedForms
