/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle.PeriodTorus
public import TauCeti.Geometry.Manifold.Instances.ComplexTorus.AppellHumbert.Curvature
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Torus
import TauCeti.Topology.VectorBundle.Orientation.Complex.OrthonormalFrame

/-!
# The first Chern class of the line bundle of an Appell–Humbert datum
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module
open scoped ContDiff Manifold Real TauCeti.ComplexManifold

namespace TauCeti.AppellHumbertData

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V} [DiscreteTopology L] (D : AppellHumbertData L)

/-- The integral of the curvature form of `L(H, χ)` over the torus `(s, t) ↦ s a + t b` of two
periods is `2π E (a, b)`. -/
theorem integralTopForm_mpullback_lineCurvatureForm_lineBundleConnection (a b : L) :
    integralTopForm ((AddCircle.orientation 1).prod (AddCircle.orientation 1))
      (mpullback (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, V) (L.orbitRelQuotientPeriodTorus a b)
        (D.lineBundleConnection.lineCurvatureForm
          fun x ↦ (Complex.smulIEquiv (D.LineBundle x)).toContinuousLinearMap)) =
      2 * π * D.riemannForm a b := by
  set f := D.lineBundleConnection.lineCurvatureForm
    fun x ↦ (Complex.smulIEquiv (D.LineBundle x)).toContinuousLinearMap
  have hval (x : UnitAddCircle × UnitAddCircle) :
      mpullback (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, V) (L.orbitRelQuotientPeriodTorus a b) f x
        ![((1 : ℝ), (0 : ℝ)), (0, 1)] = 2 * π * D.riemannForm a b := by
    -- The tangent spaces of the two tori are their models `ℝ × ℝ` and `V`.
    have h₁ := (L.mfderiv_orbitRelQuotientPeriodTorus_apply a b x (1, 0)).trans
      (show (1 : ℝ) • (a : V) + (0 : ℝ) • (b : V) = a by simp)
    have h₂ := (L.mfderiv_orbitRelQuotientPeriodTorus_apply a b x (0, 1)).trans
      (show (0 : ℝ) • (a : V) + (1 : ℝ) • (b : V) = b by simp)
    refine (mpullback_apply_pair _ f x _ _).trans ?_
    rw [h₁, h₂]
    exact D.lineCurvatureForm_lineBundleConnection_apply _ _ _
  have hint : IntegrableTopForm
      (mpullback (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, V) (L.orbitRelQuotientPeriodTorus a b) f) :=
    (D.isHermitianLine_lineBundleConnection.isSmoothForm_lineCurvatureForm.mpullback
      (L.orbitRelQuotientPeriodTorus a b).contMDiff).integrableTopForm
      (isClosed_tsupport _).isCompact (Basis.finTwoProd ℝ)
  rw [AddCircle.integralTopForm_prod_eq_setIntegral 1 1 hint 0 0]
  calc _ = ∫ _ in Set.Ico (0 : ℝ) (0 + 1) ×ˢ Set.Ico (0 : ℝ) (0 + 1), 2 * π * D.riemannForm a b :=
        MeasureTheory.setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico)
          fun z _ ↦ hval _
    _ = 2 * π * D.riemannForm a b := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.measureReal_prod_prod]
      simp

attribute [local instance 1100] ModuleCat.instLinear in
/-- **The first Chern class of `L(H, χ)` is `-E`.** -/
theorem singularKronecker_lineFirstChernClass_lineBundle (a b : L) :
    (((TopCat.of (AddAction.orbitRel.Quotient L V)).singularKronecker ℤ 2
        ((TopCat.of (AddAction.orbitRel.Quotient L V)).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ D.LineBundle (finrank_self ℂ)))
        (ContinuousMap.singularHomologyMap ℤ 2
          (ContinuousMap.ofClass (L.orbitRelQuotientPeriodTorus a b))
          (addCircleProdFundamentalClass 1 1)) : ℤ) : ℝ) = -D.riemannForm a b := by
  have h := D.isHermitianLine_lineBundleConnection.integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_singularKronecker_addCircleProd
    (VectorBundleOrientation.reindex (finCongr (by simp))
      (VectorBundleOrientation.complex ℂ D.LineBundle))
    (fun x ↦ by
      obtain ⟨e, he, he₁⟩ :=
        VectorBundleOrientation.exists_orthonormalBasis_orientation_eq_complex
          (F := ℂ)
          D.inner_I_smul_I_smul_lineBundle (by simp) x
      exact ⟨e, he, by simpa using he₁.symm⟩)
    (L.orbitRelQuotientPeriodTorus a b)
  rw [integralTopForm_mpullback_lineCurvatureForm_lineBundleConnection] at h
  rw [lineFirstChernClass_def, complexEulerClass_def]
  refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
  rw [mul_neg, h, neg_neg]

end TauCeti.AppellHumbertData
