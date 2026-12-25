/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
public import TauCeti.Geometry.Manifold.SmoothSingular.Period

/-!
# Periods on loops

The period of a closed one-form `β` on the class `[ℓ] ∈ H₁(N; ℤ)` of a smooth loop `ℓ` is the line
integral of `β` along `ℓ` (`TauCeti.closedFormHomologyPeriod_loopClass`). For the circuit class of
the circle `ℝ / pℤ` this is the integral of `β` over the circle
(`AddCircle.closedFormHomologyPeriod_fundamentalClass`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 18 (integration over smooth chains).
-/

public section

noncomputable section

open CategoryTheory TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti

variable {E' H' : Type*} {N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [SigmaCompactSpace N] [IsManifold J ∞ N]
  {γ : ℝ → N} {x : N} {ℓ : Path x x}

/-- **The period of a one-form on a loop is its line integral.** For a closed one-form `β` of `N`
and a smooth loop `ℓ`, the period of `β` on the class of `ℓ` is the integral of `β` along `ℓ`. -/
theorem closedFormHomologyPeriod_loopClass (hγ : ContMDiff 𝓘(ℝ) J ∞ γ)
    (hℓ : ∀ t : unitInterval, ℓ t = γ t) (β : closedForms J N 1) :
    closedFormHomologyPeriod β
        (H₁AddEquivHomology ℤ (TopCat.of N) (loopClass ℤ (X := TopCat.of N) ℓ)) =
      pathIntegral β.val.val γ 0 1 := by
  have hγ₀₁ : γ 1 = γ 0 := by
    simpa using (hℓ 1).symm.trans ((ℓ.target.trans ℓ.source.symm).trans (hℓ 0))
  -- The smooth simplex of `γ` is a cycle lying over the `1`-simplex of `ℓ`.
  have hd : (((smoothSingularSubcomplex J N : SSet).chainComplex (ModuleCat.of ℤ ℤ)).d 1 0).hom
      (((smoothSingularSubcomplex J N : SSet).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        (SmoothSimplex.ofCurve hγ)).hom 1) = 0 := by
    rw [← ConcreteCategory.comp_apply, SSet.ιChainComplex_d]
    simp [Fin.sum_univ_two, hγ₀₁]
  let b := ((smoothSingularSubcomplex J N : SSet).chainComplex (ModuleCat.of ℤ ℤ)).moduleCatCyclesMk
    _ 0 (ChainComplex.next_nat_succ 0) hd
  have hb : (((smoothSingularSubcomplex J N : SSet).chainComplex
      (ModuleCat.of ℤ ℤ)).iCycles 1).hom b = _ := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  let ιN := SSet.chainComplexMap (smoothSingularSubcomplex J N).ι (ModuleCat.of ℤ ℤ)
  have hsimplex : (SmoothSimplex.ofCurve hγ).val =
      TopCat.simplex₁ (X := TopCat.of N) ℓ.toContinuousMap := by
    rw [SmoothSimplex.coe_ofCurve]
    exact congrArg _ (ContinuousMap.ext fun t ↦ (hℓ t).symm)
  rw [H₁AddEquivHomology_loopClass _ ((HomologicalComplex.cyclesMap ιN 1).hom b)
    ((congrArg (fun u ↦ u.hom b) (HomologicalComplex.cyclesMap_i ιN 1)).trans
      ((congrArg _ hb).trans ((chainComplexMap_ι_f_ιChainComplex _ _ 1).trans
        (congrArg (simplexChain · 1) hsimplex))))]
  refine (congrArg (closedFormHomologyPeriod β) (congrArg (fun u ↦ u.hom b)
    (HomologicalComplex.homologyπ_naturality ιN 1)).symm).trans ?_
  refine (closedFormHomologyPeriod_homologyMap_ι_homologyπ β b).trans ?_
  rw [hb, integrationCochain_ιChainComplex, one_smul, SmoothSimplex.integral_ofCurve]

end TauCeti

/-! ### The circuit class of a circle -/

namespace AddCircle

open TauCeti

variable (p : ℝ) [Fact (0 < p)]

/-- **The period of a one-form on the circuit class is its integral over the circle.** -/
theorem closedFormHomologyPeriod_fundamentalClass (β : closedForms 𝓘(ℝ) (AddCircle p) 1) :
    closedFormHomologyPeriod β (fundamentalClass p) =
      integralTopForm (AddCircle.orientation p) β.val.val := by
  rw [fundamentalClass_def, closedFormHomologyPeriod_loopClass
    (γ := fun t : ℝ ↦ ((p * t : ℝ) : AddCircle p))
    ((contMDiff_coe p ∞).comp (contMDiff_const.mul contMDiff_id)) (zsmulLoop_zero_one_apply p),
    pathIntegral_coe_mul_eq_integralTopForm]

end AddCircle
