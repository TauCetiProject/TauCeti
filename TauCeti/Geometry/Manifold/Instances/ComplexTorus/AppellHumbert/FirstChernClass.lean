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

Let `D = (B, χ)` be an Appell–Humbert datum for a discrete subgroup `L` of a finite-dimensional
complex vector space `V`, with Riemann form `E` (`TauCeti.AppellHumbertData.riemannForm`), and let
`L(H, χ)` be its line bundle on `V / L` (`TauCeti.AppellHumbertData.LineBundle`). For periods
`a, b ∈ L` let `[a, b] ∈ H₂(V / L; ℤ)` be the class of the oriented torus `ℝ² / ℤ² → V / L`,
`(s, t) ↦ s a + t b` (`Submodule.orbitRelQuotientPeriodTorus`). This file proves

`⟨c₁(L(H, χ)), [a, b]⟩ = -E(a, b)`

(`TauCeti.AppellHumbertData.singularKronecker_lineFirstChernClass_lineBundle`). The sign is that of
the complex orientation: on `ℤ + iℤ`, with `H (z, w) = z conj(w)` and `E = Im H`, the value on
`[1, i]` is `-E(1, i) = 1`, the degree of an ample line bundle.

The proof integrates the curvature: the real curvature form of the Chern connection of the invariant
metric is the constant form `f = 2π E`
(`TauCeti.AppellHumbertData.lineCurvatureForm_lineBundleConnection_apply`), its integral over the
torus is `2π E(a, b)`, and the integral of `f` over a torus is `-2π` times the value of `c₁`.

The value of the first Chern class is stated for `V` in `Type`, as is the integral first Chern class
of a line bundle.

## Main results

* `TauCeti.AppellHumbertData.`
  `integralTopForm_mpullback_lineCurvatureForm_lineBundleConnection`: the curvature integral over
  the torus of two periods is `2π E(a, b)`.
* `TauCeti.AppellHumbertData.singularKronecker_lineFirstChernClass_lineBundle`: the first Chern
  class of `L(H, χ)` has the value `-E(a, b)` on `[a, b]`.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorems 1.17–1.18 and
  Corollary 1.20.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, Chapter 2.
-/

public section

noncomputable section

open Bundle CategoryTheory CovariantDerivative.IsHermitianLine MonoidalCategory Module
open scoped ContDiff Manifold Real TauCeti.ComplexManifold

namespace TauCeti.AppellHumbertData

section CurvatureIntegral

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V} [DiscreteTopology L] (D : AppellHumbertData L)

/-- **The curvature integral over the torus of two periods.** The integral of the real curvature
form `f = 2π E` of `L(H, χ)` over the torus `(s, t) ↦ s a + t b` is `2π E(a, b)`. -/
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

end CurvatureIntegral

section FirstChernClass

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V} [DiscreteTopology L] (D : AppellHumbertData L)

/- Cohomology with unit coefficients, the target of `TopCat.uliftIntegralCohomologyEquiv`, is taken
with the `ℤ`-linear structure `ModuleCat.instLinear` of a category of modules. -/
attribute [local instance 1100] ModuleCat.instLinear in
/-- **The first Chern class of `L(H, χ)` takes the value `-E(a, b)` on the torus `[a, b]`.** Here
`[a, b]` is the class of the oriented torus `(s, t) ↦ s a + t b` of two periods `a, b ∈ L`, and `E`
is the Riemann form of the datum. -/
theorem singularKronecker_lineFirstChernClass_lineBundle (a b : L) :
    (((TopCat.of (AddAction.orbitRel.Quotient L V)).singularKronecker ℤ 2
        ((TopCat.of (AddAction.orbitRel.Quotient L V)).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ D.LineBundle (finrank_self ℂ)))
        (ContinuousMap.singularHomologyMap ℤ 2
          (ContinuousMap.ofClass (L.orbitRelQuotientPeriodTorus a b))
          (addCircleProdFundamentalClass 1 1)) : ℤ) : ℝ) = -D.riemannForm a b := by
  have hL := D.isHermitianLine_lineBundleConnection
  -- The complex orientation has the orthonormal frames `(e, i e)`.
  have h :=
    integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_singularKronecker_addCircleProd hL
      (VectorBundleOrientation.reindex (finCongr (by simp))
        (VectorBundleOrientation.complex ℂ D.LineBundle))
      (fun x ↦ by
        obtain ⟨e, he, he₁⟩ :=
          VectorBundleOrientation.exists_orthonormalBasis_orientation_eq_complex (F := ℂ)
            D.inner_I_smul_I_smul_lineBundle (by simp) x
        exact ⟨e, he, by simpa using he₁.symm⟩)
      (L.orbitRelQuotientPeriodTorus a b)
  rw [integralTopForm_mpullback_lineCurvatureForm_lineBundleConnection] at h
  rw [lineFirstChernClass_def, complexEulerClass_def]
  refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
  rw [mul_neg, h, neg_neg]

end FirstChernClass

end TauCeti.AppellHumbertData
