/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
public import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology

/-!
# Periods of closed forms are values of their de Rham classes

Let `M` be a Hausdorff `σ`-compact smooth manifold modelled on a finite-dimensional real model with
corners, and `φ` a closed `p`-form on `M`. There are two ways to evaluate `φ` on an integral
singular homology class `z ∈ H_p(M; ℤ)`:

* its **period** `TauCeti.closedFormHomologyPeriod φ z`, the integral of `φ` over a smooth integral
  cycle representing `z`;
* the **Kronecker pairing** `⟨deRhamHom [φ], z_ℝ⟩` of the real singular class of `φ` with the image
  `z_ℝ ∈ H_p(M; ℝ)` of `z` under the change of coefficients `ℤ → ℝ`
  (`TopCat.restrictScalarsHomologyMap`), formed with singular chains over `ℝ`.

This file proves that they agree
(`TauCeti.singularKronecker_deRhamHom_mk_restrictScalarsHomologyMap`). So a statement about periods
of closed forms on integral classes, such as the computation of the period on a fundamental class,
is a statement about the de Rham homomorphism `TauCeti.deRhamHom` into real singular cohomology.

The proof represents `z` by a smooth integral cycle `w`, by the smoothing theorem. Changing the
coefficients of `w` from `ℤ` to `ℝ` (`SSet.restrictScalarsCyclesMap`, for the simplicial set of
smooth simplices) gives a smooth real cycle representing `z_ℝ`, over which
`deRhamHom [φ]` evaluates to the integral of `φ`
(`TauCeti.singularKronecker_deRhamHom_mk_apply`); this integral is the integral of `φ` over `w`.

## Main results

* `TauCeti.singularKronecker_deRhamHom_mk_restrictScalarsHomologyMap`: the Kronecker pairing of the
  de Rham class of a closed form with the real image of an integral class is the period of the form
  on that class.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 18 (integration over smooth chains and the de Rham homomorphism).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex AlgebraicTopology
open scoped Manifold ContDiff Simplicial

namespace TauCeti

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Integrating a form over a smooth integral chain with its coefficients cast to `ℝ` is
integrating it over the integral chain. -/
private theorem integrationCochain_restrictScalarsChainMap_f {p : ℕ} (φ : RoughForm I M ℝ p)
    (x : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).X p) :
    (integrationCochain (R := ℝ) φ).hom
        (((smoothSingularSubcomplex I M : SSet).restrictScalarsChainMap (Int.castRingHom ℝ)
          (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ))).f p x) =
      (integrationCochain (R := ℤ) φ).hom x := by
  obtain ⟨f, rfl⟩ :=
    ((smoothSingularSubcomplex I M : SSet).chainsLinearEquivFinsupp ℤ p).symm.surjective x
  induction f using Finsupp.induction_linear with
  -- In the first two cases, `exact` reads the zero and the sum of the restriction of scalars of the
  -- real chains as those of the real chains, which are the same by definition; `rw` does not see
  -- this, as the two modules have different types.
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact map_zero (integrationCochain (R := ℝ) φ).hom
  | add f g hf hg =>
    rw [map_add, map_add, map_add, ← hf, ← hg]
    exact map_add (integrationCochain (R := ℝ) φ).hom _ _
  | single σ v =>
    rw [SSet.chainsLinearEquivFinsupp_symm_single, ← ConcreteCategory.comp_apply,
      SSet.ιChainComplex_restrictScalarsChainMap_f, ConcreteCategory.comp_apply,
      ModuleCat.unitToRestrictScalars_apply]
    -- Restriction of scalars does not change the underlying function of `ιChainComplex σ`, so
    -- the left side is the integral of the real chain of `σ` with coefficient `v`.
    refine (integrationCochain_ιChainComplex (R := ℝ) φ σ _).trans ?_
    rw [integrationCochain_ιChainComplex, eq_intCast, Int.cast_smul_eq_zsmul]

/-- Changing the coefficients of the integral class of a smooth cycle `w` to `ℝ` gives the class of
the smooth real cycle obtained by casting the coefficients of `w`. -/
private theorem restrictScalarsHomologyMap_homologyMap_ι_homologyπ {p : ℕ}
    (w : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).cycles p) :
    (TopCat.of M).restrictScalarsHomologyMap (Int.castRingHom ℝ)
        (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ)) p
        ((SSet.homologyMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ) p)
          (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ p w)) =
      SSet.homologyMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℝ ℝ) p
        (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).homologyπ p
          ((smoothSingularSubcomplex I M : SSet).restrictScalarsCyclesMap (Int.castRingHom ℝ)
            (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ)) p w)) := by
  rw [TopCat.restrictScalarsHomologyMap_eq_toSSet,
    ← SSet.restrictScalarsHomologyMap_homologyπ_apply]
  -- Restriction of scalars keeps the underlying function of the map induced by the inclusion.
  exact ConcreteCategory.congr_hom (SSet.restrictScalarsHomologyMap_naturality (Int.castRingHom ℝ)
    (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ)) (smoothSingularSubcomplex I M).ι p) _

/-! ### Periods as Kronecker pairings -/

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]

/-- **Periods of a closed form are the values of its de Rham class.** For a closed `p`-form `φ`
and an integral class `z ∈ H_p(M; ℤ)`, the Kronecker pairing of the real singular class
`deRhamHom [φ]` with the image of `z` in `H_p(M; ℝ)` is the period of `φ` on `z`:

`⟨deRhamHom [φ], z_ℝ⟩ = ⟨[φ], z⟩`. -/
theorem singularKronecker_deRhamHom_mk_restrictScalarsHomologyMap {p : ℕ}
    (φ : closedForms I M p) (z : ((singularChains ℤ).obj (TopCat.of M)).homology p) :
    ((TopCat.of M).singularKronecker ℝ p (deRhamHom I M p (deRhamCohomology.mk I p φ))).hom
        ((TopCat.of M).restrictScalarsHomologyMap (Int.castRingHom ℝ)
          (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ)) p z) =
      closedFormHomologyPeriod φ z := by
  -- Represent `z` by a smooth integral cycle `w`, by the smoothing theorem.
  obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (smoothSingularHomologyIso I M (ModuleCat.of ℤ ℤ) p).hom).2 z
  obtain ⟨w, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p s
  rw [smoothSingularHomologyIso_hom, restrictScalarsHomologyMap_homologyMap_ι_homologyπ,
    ← smoothSingularHomologyIso_hom]
  -- Applied as a term: the real cycle is an element of the restriction of scalars of the real
  -- cycles, which has the same elements as the real cycles by definition.
  refine (singularKronecker_deRhamHom_mk_apply I M p φ _).trans ?_
  rw [SSet.iCycles_restrictScalarsCyclesMap_apply, integrationCochain_restrictScalarsChainMap_f,
    closedFormHomologyPeriod_homologyMap_ι_homologyπ]

end TauCeti
