/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
public import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MapCoefficients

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
coefficients of `w` from `ℤ` to `ℝ` gives a smooth real cycle representing `z_ℝ`, over which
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

/-! ### Changing the coefficients of smooth chains from `ℤ` to `ℝ` -/

variable (I M) in
/-- The change of coefficients `ℤ → ℝ` on smooth singular chains: the chain map keeping each
smooth simplex and casting its integer coefficient to a real one, with values in the real smooth
chains viewed as abelian groups. It is the smooth counterpart of
`TopCat.restrictScalarsChainMap`. -/
private def smoothChainsIntToReal :
    (smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ) ⟶
      ((ModuleCat.restrictScalars (Int.castRingHom ℝ)).mapHomologicalComplex _).obj
        ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)) :=
  ((SSet.chainComplexFunctor _).map (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ))).app _ ≫
    (SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars (Int.castRingHom ℝ))
      (ModuleCat.of ℝ ℝ)).inv.app _

/-- The change of coefficients keeps a smooth simplex and casts its coefficient. -/
@[reassoc]
private theorem ιChainComplex_smoothChainsIntToReal_f {p : ℕ}
    (σ : (smoothSingularSubcomplex I M : SSet) _⦋p⦌) :
    (smoothSingularSubcomplex I M : SSet).ιChainComplex σ ≫ (smoothChainsIntToReal I M).f p =
      ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ) ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℝ)).map
          ((smoothSingularSubcomplex I M : SSet).ιChainComplex σ) := by
  rw [smoothChainsIntToReal, HomologicalComplex.comp_f,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc,
    SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f]

/-- The change of coefficients of smooth chains commutes with the one of singular chains,
`TopCat.restrictScalarsChainMap`, along the inclusion of smooth simplices. -/
private theorem chainComplexMap_f_restrictScalarsChainMap_f (p : ℕ) :
    (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ)).f p ≫
      ((TopCat.of M).restrictScalarsChainMap (Int.castRingHom ℝ)
        (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ))).f p =
    (smoothChainsIntToReal I M).f p ≫ (ModuleCat.restrictScalars (Int.castRingHom ℝ)).map
      ((SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℝ ℝ)).f p) := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [SSet.ι_chainComplexMap_f_assoc, TopCat.ιChainComplex_restrictScalarsChainMap_f,
    ιChainComplex_smoothChainsIntToReal_f_assoc, ← Functor.map_comp, SSet.ι_chainComplexMap_f]

/-- Integrating a form over a smooth integral chain with its coefficients cast to `ℝ` is
integrating it over the integral chain. -/
private theorem integrationCochain_smoothChainsIntToReal_f {p : ℕ} (φ : RoughForm I M ℝ p)
    (x : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).X p) :
    (integrationCochain (R := ℝ) φ).hom ((smoothChainsIntToReal I M).f p x) =
      (integrationCochain (R := ℤ) φ).hom x := by
  obtain ⟨f, rfl⟩ :=
    ((smoothSingularSubcomplex I M : SSet).chainsLinearEquivFinsupp ℤ p).symm.surjective x
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact map_zero (integrationCochain (R := ℝ) φ).hom
  | add f g hf hg =>
    rw [map_add, map_add, map_add, ← hf, ← hg]
    exact map_add (integrationCochain (R := ℝ) φ).hom _ _
  | single σ v =>
    rw [SSet.chainsLinearEquivFinsupp_symm_single, ← ConcreteCategory.comp_apply,
      ιChainComplex_smoothChainsIntToReal_f, ConcreteCategory.comp_apply,
      ModuleCat.unitToRestrictScalars_apply]
    -- Restriction of scalars does not change the underlying function of `ιChainComplex σ`, so
    -- the left side is the integral of the real chain of `σ` with coefficient `v`.
    refine (integrationCochain_ιChainComplex (R := ℝ) φ σ _).trans ?_
    rw [integrationCochain_ιChainComplex, eq_intCast, Int.cast_smul_eq_zsmul]

variable (I M) in
/-- A smooth integral cycle with its coefficients cast to `ℝ`, as a smooth real cycle. -/
private def smoothCyclesIntToReal {p : ℕ}
    (w : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).cycles p) :
    ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).cycles p :=
  ((((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).sc p).mapCyclesIso
    (ModuleCat.restrictScalars (Int.castRingHom ℝ))).hom (cyclesMap (smoothChainsIntToReal I M) p w)

/-- The chain underlying `smoothCyclesIntToReal w` is the chain of `w` with its coefficients cast
to `ℝ`. -/
private theorem iCycles_smoothCyclesIntToReal {p : ℕ}
    (w : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).cycles p) :
    ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).iCycles p
        (smoothCyclesIntToReal I M w) =
      (smoothChainsIntToReal I M).f p
        (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).iCycles p w) := by
  have h₁ := ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles
    (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).sc p)
    (ModuleCat.restrictScalars (Int.castRingHom ℝ))) (cyclesMap (smoothChainsIntToReal I M) p w)
  have h₂ := ConcreteCategory.congr_hom (cyclesMap_i (smoothChainsIntToReal I M) p) w
  rw [ConcreteCategory.comp_apply] at h₁ h₂
  -- The restriction of scalars of the map `iCycles` has the underlying function of `iCycles`.
  exact h₁.trans h₂

/-- Changing the coefficients of the integral class of a smooth cycle `w` to `ℝ` gives the real
class of `smoothCyclesIntToReal w`. -/
private theorem restrictScalarsHomologyMap_homologyMap_ι_homologyπ {p : ℕ}
    (w : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).cycles p) :
    (TopCat.of M).restrictScalarsHomologyMap (Int.castRingHom ℝ)
        (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ)) p
        ((SSet.homologyMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ) p)
          (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ p w)) =
      SSet.homologyMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℝ ℝ) p
        (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).homologyπ p
          (smoothCyclesIntToReal I M w)) := by
  set ρ := (TopCat.of M).restrictScalarsChainMap (Int.castRingHom ℝ)
    (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ))
  set C := (TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℝ ℝ)
  have hℤ := ConcreteCategory.congr_hom (homologyπ_naturality
    (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ)) p) w
  have hℝ := ConcreteCategory.congr_hom (homologyπ_naturality
    (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℝ ℝ)) p)
    (smoothCyclesIntToReal I M w)
  have hL := ConcreteCategory.congr_hom (TopCat.homologyπ_restrictScalarsHomologyMap
    (TopCat.of M) (Int.castRingHom ℝ) (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ)) p)
    (cyclesMap (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ)) p w)
  simp only [ConcreteCategory.comp_apply] at hℤ hℝ hL
  refine (congrArg _ hℤ).trans (hL.trans (Eq.trans ?_ hℝ.symm))
  -- Both sides are classes of cycles of the real singular chains; compare the underlying chains.
  refine congrArg (C.homologyπ p)
    ((ModuleCat.mono_iff_injective (C.iCycles p)).1 inferInstance ?_)
  have h₁ := ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles (C.sc p)
    (ModuleCat.restrictScalars (Int.castRingHom ℝ)))
    (cyclesMap ρ p
      (cyclesMap (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ)) p w))
  have h₂ := ConcreteCategory.congr_hom (cyclesMap_i ρ p)
    (cyclesMap (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ)) p w)
  have h₃ := ConcreteCategory.congr_hom (cyclesMap_i
    (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ)) p) w
  have h₄ := ConcreteCategory.congr_hom (cyclesMap_i
    (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℝ ℝ)) p)
    (smoothCyclesIntToReal I M w)
  have h₅ := ConcreteCategory.congr_hom (chainComplexMap_f_restrictScalarsChainMap_f (I := I)
    (M := M) p)
    (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).iCycles p w)
  simp only [ConcreteCategory.comp_apply] at h₁ h₂ h₃ h₄ h₅
  rw [h₄, iCycles_smoothCyclesIntToReal]
  -- As in `iCycles_smoothCyclesIntToReal`, restriction of scalars keeps underlying functions.
  exact h₁.trans (h₂.trans ((congrArg _ h₃).trans h₅))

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
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective
    (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ p)).1
      inferInstance s
  rw [smoothSingularHomologyIso_hom, restrictScalarsHomologyMap_homologyMap_ι_homologyπ,
    ← smoothSingularHomologyIso_hom, singularKronecker_deRhamHom_mk_apply,
    iCycles_smoothCyclesIntToReal, integrationCochain_smoothChainsIntToReal_f,
    closedFormHomologyPeriod_homologyMap_ι_homologyπ]

end TauCeti
