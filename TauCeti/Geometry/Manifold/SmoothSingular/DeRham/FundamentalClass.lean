/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Period
public import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass

/-!
# Integration is the pairing with the real fundamental class

Let `C` be a compact Hausdorff boundaryless smooth manifold of dimension `m ≥ 1` with an
orientation `o`, not necessarily connected. The homological orientation of `o` has a real
fundamental class `[C]_ℝ ∈ Hₘ(C; ℝ)`, the image of the integral fundamental class under the change
of coefficients `ℤ → ℝ`, taken in the homology of singular chains over `ℝ`
(`TauCeti.HomologicalOrientation.fundamentalClassOver`). This file proves that for every closed
top form `η` on `C`, the real singular class `deRhamHom [η]` of `η` takes the value `∫_C η` on it:

`⟨deRhamHom [η], [C]_ℝ⟩ = ∫_C η`

(`TauCeti.singularKronecker_deRhamHom_mk_fundamentalClassOver_eq_integralTopForm`). Here
`⟨·, ·⟩` is the Kronecker pairing `TopCat.singularKronecker` of real singular cohomology with
real singular homology. So integration of top forms is the evaluation on the fundamental class,
through the de Rham homomorphism into singular cohomology.

The pairing with the real image of an integral class is the period of the form on that class
(`TauCeti.singularKronecker_deRhamHom_mk_restrictScalarsHomologyMap`), and the period of `η` on
the integral fundamental class is its integral
(`TauCeti.closedFormHomologyPeriod_intFundamentalClass_eq_integralTopForm`).

## Main results

* `TauCeti.singularKronecker_deRhamHom_mk_fundamentalClassOver_eq_integralTopForm`: the de Rham
  class of a closed top form takes the value `∫_C η` on the real fundamental class.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, Springer, 1982, §5
  (integration and the fundamental class).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 18 (the de Rham theorem and integration over smooth chains).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Module
open scoped Manifold ContDiff

namespace TauCeti

variable {W H C : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C] [T2Space C] [CompactSpace C]
  {n : ℕ}

/-- **Integration is the pairing with the real fundamental class.** For a compact boundaryless
manifold `C` of dimension `m = n + 1` with an orientation `o`, not necessarily connected, and a
closed top form `η` on `C`, the real singular class `deRhamHom [η]` takes the value `∫_C η` on the
real fundamental class `[C]_ℝ` of the homological orientation of `o`:

`⟨deRhamHom [η], [C]_ℝ⟩ = ∫_C η`. -/
theorem singularKronecker_deRhamHom_mk_fundamentalClassOver_eq_integralTopForm [ChartedSpace W C]
    (hW : finrank ℝ W = n + 1) (o : Manifold.Orientation I C (Fin (n + 1)))
    (η : closedForms I C (n + 1)) :
    ((TopCat.of C).singularKronecker ℝ (n + 1)
        (deRhamHom I C (n + 1) (deRhamCohomology.mk I (n + 1) η))).hom
      ((o.toHomologicalOrientation hW).fundamentalClassOver hW ℝ) =
      integralTopForm o η.val.val := by
  -- The real fundamental class is the real image of the integral fundamental class: both come from
  -- the fundamental class with coefficients `ULift ℤ`, along coefficient maps which agree.
  have hc : uliftIntIso.hom ≫ ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ) =
      ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℝ) := by
    ext x
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, uliftIntIso_hom_apply,
      ModuleCat.unitToRestrictScalars_apply, ModuleCat.uliftUnitToRestrictScalars_apply]
  have hρ : ((SSet.chainComplexFunctor _).map uliftIntIso.hom).app _ ≫
      (TopCat.of C).restrictScalarsChainMap (Int.castRingHom ℝ)
        (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ)) =
      (TopCat.of C).restrictScalarsChainMap (Int.castRingHom ℝ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℝ)) := by
    ext k : 1
    refine SSet.chainComplex_hom_ext fun σ ↦ ?_
    simp [← hc]
  have h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).map uliftIntIso.hom).app
        (TopCat.of C) ≫ (TopCat.of C).restrictScalarsHomologyMap (Int.castRingHom ℝ)
          (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ)) (n + 1) =
      (TopCat.of C).restrictScalarsHomologyMap (Int.castRingHom ℝ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℝ)) (n + 1) := by
    rw [TopCat.restrictScalarsHomologyMap_eq, TopCat.restrictScalarsHomologyMap_eq, ← hρ,
      HomologicalComplex.homologyMap_comp, Category.assoc]
    -- The map induced on singular homology by a coefficient map is, by definition, the map
    -- induced on the homology of singular chains.
    rfl
  rw [HomologicalOrientation.fundamentalClassOver_def]
  exact (congrArg _ (ConcreteCategory.congr_hom h _)).symm.trans
    ((singularKronecker_deRhamHom_mk_restrictScalarsHomologyMap η _).trans
      ((congrArg _ (HomologicalOrientation.intFundamentalClass_def _ hW).symm).trans
        (closedFormHomologyPeriod_intFundamentalClass_eq_integralTopForm hW o η)))

end TauCeti
