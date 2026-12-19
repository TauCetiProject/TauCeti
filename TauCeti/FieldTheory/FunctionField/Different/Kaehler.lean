/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.FieldTheory.FunctionField.Different.Completion
public import TauCeti.RingTheory.FittingIdeal.Basic
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.RingTheory.DedekindDomain.Different.Kaehler
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime

/-!
# The Kähler different of a place with separable residue field

Let `F' / F` be a finite separable extension of function fields and `P'` a place of `F'` over
`P = P'.restrict k F`. The Kähler different of the extension of valuation rings `𝒪_{P'} / 𝒪_P` is
the zeroth Fitting ideal of `Ω[𝒪_{P'}⁄𝒪_P]`; it is the stalk at the point of `P'` of the
ramification ideal sheaf `TauCeti.AlgebraicGeometry.ramificationIdealSheaf` of a finite map of
curves. The Kähler different of the completed extension `𝒪̂_{P'} / 𝒪̂_P` is its completed form.

When the residue extension at `P'` is separable, both are the corresponding powers of the maximal
ideal, `𝔪_{P'} ^ d(P' ∣ P)` and `𝔪̂_{P'} ^ d(P' ∣ P)`, with `d(P' ∣ P)` the exponent of the
trace-dual different. Only the residue extension at `P'` is assumed separable: the constant fields
are arbitrary, and other places of `F'` may be wildly ramified or have inseparable residue
extensions.

The valuation ring `𝒪_{P'}` is the localization at the centre of `P'` of the integral closure
`𝒪'_P` of `𝒪_P` in `F'`, which is a Dedekind domain module-finite over `𝒪_P`. So `𝒪_{P'}` is
essentially of finite type over `𝒪_P`, and its Kähler different is the localization of the Kähler
different of `𝒪'_P / 𝒪_P`. At a centre with separable residue extension, that localization is the
localization of the trace-dual different
(`TauCeti.fittingIdeal_kaehlerDifferential_map_eq_differentIdeal_map`), which is
`𝔪_{P'} ^ d(P' ∣ P)` by the definition of `d(P' ∣ P)` as a multiplicity.

## Main results

* `TauCeti.Place.essFiniteType_integers`: `𝒪_{P'}` is essentially of finite type over `𝒪_P`; in
  particular `Ω[𝒪_{P'}⁄𝒪_P]` is a finite `𝒪_{P'}`-module.
* `TauCeti.Place.fittingIdeal_kaehlerDifferential_integers_eq_maximalIdeal_pow`:
  `Fitt₀(Ω[𝒪_{P'}⁄𝒪_P]) = 𝔪_{P'} ^ d(P' ∣ P)` when the residue extension is separable.
* `TauCeti.Place.fittingIdeal_kaehlerDifferential_completionIntegers_eq_maximalIdeal_pow`:
  `Fitt₀(Ω[𝒪̂_{P'}⁄𝒪̂_P]) = 𝔪̂_{P'} ^ d(P' ∣ P)` when the residue extension is separable.

## References

* [Stacks Project, Tag 0BVH](https://stacks.math.columbia.edu/tag/0BVH): the Kähler different.
* J.-P. Serre, *Local Fields*, Chapter III, §6, Corollary 2 of Proposition 11 and Proposition 12.
-/

public section

open IsLocalRing

namespace TauCeti.Place

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
  [Algebra k F] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [Algebra F F']
  [IsScalarTower k k' F'] [IsScalarTower k F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

section Local

attribute [local instance 10] algebraIntegersExtension isScalarTowerIntegersExtension

/-- **The valuation ring of `P'` is essentially of finite type over that of `P`**: it is the
localization at the centre of `P'` of the integral closure `𝒪'_P` of `𝒪_P` in `F'`, which is
module-finite over `𝒪_P`. In particular `Ω[𝒪_{P'}⁄𝒪_P]` is a finite `𝒪_{P'}`-module. -/
instance essFiniteType_integers (P' : Place k' F') :
    Algebra.EssFiniteType (P'.restrict k F).integers P'.integers := by
  let O := (P'.restrict k F).integers
  let B := integralClosure O F'
  have hB := algebraMap_mem_integers_of_mem_integralClosure k F P'
  let _ := P'.integersAlgebra hB
  have := P'.isScalarTower_integers hB
  have : IsScalarTower O B P'.integers := IsScalarTower.to₁₂₃ O B P'.integers F'
  have : IsLocalization.AtPrime P'.integers (centerIntegralClosure k F P').asIdeal := by
    rw [centerIntegralClosure_def]
    exact P'.isLocalization_integers_center hB
  have : Algebra.EssFiniteType B P'.integers :=
    .of_isLocalization P'.integers (centerIntegralClosure k F P').asIdeal.primeCompl
  exact .comp O B P'.integers

/-- **The local Kähler different at a place with separable residue field.** If the residue
extension at `P'` over `P = P'.restrict k F` is separable, the zeroth Fitting ideal of the
differentials of the valuation ring `𝒪_{P'}` over `𝒪_P` is `𝔪_{P'} ^ d(P' ∣ P)`, the trace-dual
different of `P'`. -/
theorem fittingIdeal_kaehlerDifferential_integers_eq_maximalIdeal_pow (P' : Place k' F')
    [Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField] :
    fittingIdeal P'.integers Ω[P'.integers⁄(P'.restrict k F).integers] 0 =
      maximalIdeal P'.integers ^ differentExponent k F P' := by
  let O := (P'.restrict k F).integers
  let B := integralClosure O F'
  let q := centerIntegralClosure k F P'
  have hB := algebraMap_mem_integers_of_mem_integralClosure k F P'
  let _ := P'.integersAlgebra hB
  have := P'.isScalarTower_integers hB
  have : IsScalarTower O B P'.integers := IsScalarTower.to₁₂₃ O B P'.integers F'
  have : IsLocalization.AtPrime P'.integers (centerIntegralClosure k F P').asIdeal := by
    rw [centerIntegralClosure_def]
    exact P'.isLocalization_integers_center hB
  have : q.asIdeal.IsMaximal := q.isPrime.isMaximal q.ne_bot
  have : Algebra.IsSeparable (O ⧸ maximalIdeal O) (B ⧸ q.asIdeal) :=
    (isSeparable_quotient_centerIntegralClosure_iff k F P').mpr ‹_›
  have : Algebra.FormallyEtale B P'.integers := .of_isLocalization q.asIdeal.primeCompl
  -- Localize `Fitt₀(Ω[𝒪'_P⁄𝒪_P])` at the centre `q` of `P'`, where it agrees with the different.
  rw [(KaehlerDifferential.isBaseChange_of_formallyEtale O B P'.integers).fittingIdeal_eq_map 0,
    fittingIdeal_kaehlerDifferential_map_eq_differentIdeal_map F F' (p := maximalIdeal O)
      q.asIdeal,
    Ideal.map_algebraMap_eq_maximalIdeal_pow_multiplicity q.ne_bot
      (differentIdeal_ne_bot_of_isSeparable (K := F) (L := F')), differentExponent_def]

end Local

/-- **The Kähler different at a place with separable residue field.** If the residue extension at
`P'` over `P = P'.restrict k F` is separable, the zeroth Fitting ideal of the differentials of the
completed valuation ring `𝒪̂_{P'}` over `𝒪̂_P` is `𝔪̂_{P'} ^ d(P' ∣ P)`, the trace-dual different
of `P'`. -/
theorem fittingIdeal_kaehlerDifferential_completionIntegers_eq_maximalIdeal_pow (P' : Place k' F')
    [Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField] :
    letI := (P'.restrict k F).completionIntegersExtensionAlgebra P' rfl
    haveI := (P'.restrict k F).moduleFinite_completionIntegers P' rfl
    fittingIdeal P'.completionPlace.integers
        Ω[P'.completionPlace.integers⁄(P'.restrict k F).completionPlace.integers] 0 =
      maximalIdeal P'.completionPlace.integers ^ differentExponent k F P' := by
  let _ := (P'.restrict k F).completionExtensionAlgebra P' rfl
  let _ := (P'.restrict k F).completionIntegersExtensionAlgebra P' rfl
  have := (P'.restrict k F).moduleFinite_completionIntegers P' rfl
  have := (P'.restrict k F).isSeparable_completion P' rfl
  have := (P'.isSeparable_residueField_completion_iff (k := k) (F := F)).mpr ‹_›
  rw [IsDiscreteValuationRing.fittingIdeal_kaehlerDifferential_eq_differentIdeal
      (P'.restrict k F).Completion P'.Completion,
    (P'.restrict k F).differentIdeal_completionIntegers_eq_maximalIdeal_pow P' rfl]

end TauCeti.Place
