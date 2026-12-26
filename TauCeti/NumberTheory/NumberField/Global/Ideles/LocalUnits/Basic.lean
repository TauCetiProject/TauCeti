/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.Padics.HeightOneSpectrum.PrimesDividing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition

/-!
# Local units above a rational integer

For a number field and a rational prime `p`, extending local units above `p` by one gives
the ideles `u_p` whose inverse global Artin symbols describe the action of these units on
the ray class tower of moduli `f · p^∞`, with `f` prime to `p`. The diagonal map sends global
units into the same product of local units. For the ray class exact sequence at each finite
level, see Milne, *Class Field Theory*, Chapter V, Theorem 1.7.

Let `R` be a Dedekind domain with fraction field `K`. For a natural number `p`,
`TauCeti.GlobalNumberFields.LocalUnitsAt R K p` is the product of the local unit groups
at the prime divisors of `(p)`. When `p` is prime, `PrimesDividingNat.equivLiesOver`
identifies these divisors with the places above `p`. If there is at least one divisor,
`LocalUnitsAt.diagonal` is injective on global units.

The continuous homomorphism `LocalUnitsAt.toIntegralAdelesUnits` extends a tuple by one at
the other finite places. Composing with `integralUnitIdele` gives the continuous injection
`LocalUnitsAt.toIdele` into the ideles, with value one at every infinite place.

The integral projection formulas generalize the component calculation in
`LocalUnitsAt.coe_reduction_eq_mk_iff` from Tau Ceti PR #65190 to Dedekind domains.
-/

public noncomputable section

open NumberField IsDedekindDomain FiniteAdeleRing

namespace TauCeti.GlobalNumberFields

/-- The product of local unit groups over primes dividing `p`, with the product topology. -/
abbrev LocalUnitsAt (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (p : ℕ) :=
  ∀ v : PrimesDividingNat R p, (v.val.adicCompletionIntegers K)ˣ

namespace LocalUnitsAt

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {p : ℕ}

variable (R K p) in
/-- Extend local units by one at the other finite places. -/
def toIntegralAdelesUnits :
    LocalUnitsAt R K p →* (integralAdeles R K)ˣ :=
  extendByOneIntegralUnits K {v : HeightOneSpectrum R | v.asIdeal ∣ Ideal.span {(p : R)}}

/-- Extend by one from the set of prime divisors of `(p)`. -/
theorem toIntegralAdelesUnits_def :
    toIntegralAdelesUnits R K p = extendByOneIntegralUnits K
      {v : HeightOneSpectrum R | v.asIdeal ∣ Ideal.span {(p : R)}} := (rfl)

/-- At a prime dividing `p`, extension preserves the given component. -/
@[simp]
theorem toIntegralAdelesUnits_apply_of_dvd (u : LocalUnitsAt R K p) (v : HeightOneSpectrum R)
    (h : v.asIdeal ∣ Ideal.span {(p : R)}) :
    ((toIntegralAdelesUnits R K p u).val : FiniteAdeleRing R K) v = (u ⟨v, h⟩).val.val := by
  rw [toIntegralAdelesUnits_def, extendByOneIntegralUnits_apply_of_mem _ h]

/-- Integral projection at a prime dividing `p` recovers the given local unit value. -/
@[simp]
theorem integralProj_toIntegralAdelesUnits_of_dvd (u : LocalUnitsAt R K p)
    (v : HeightOneSpectrum R) (h : v.asIdeal ∣ Ideal.span {(p : R)}) :
    integralProj K v (toIntegralAdelesUnits R K p u).val = (u ⟨v, h⟩).val := by
  apply Subtype.ext
  rw [coe_integralProj_apply, toIntegralAdelesUnits_apply_of_dvd _ _ h]

/-- At any other prime the extended tuple has value one. -/
@[simp]
theorem toIntegralAdelesUnits_apply_of_not_dvd (u : LocalUnitsAt R K p) (v : HeightOneSpectrum R)
    (h : ¬ v.asIdeal ∣ Ideal.span {(p : R)}) :
    ((toIntegralAdelesUnits R K p u).val : FiniteAdeleRing R K) v = 1 := by
  rw [toIntegralAdelesUnits_def, extendByOneIntegralUnits_apply_of_notMem _ h]

/-- Integral projection at a prime not dividing `p` gives one. -/
@[simp]
theorem integralProj_toIntegralAdelesUnits_of_not_dvd (u : LocalUnitsAt R K p)
    (v : HeightOneSpectrum R) (h : ¬ v.asIdeal ∣ Ideal.span {(p : R)}) :
    integralProj K v (toIntegralAdelesUnits R K p u).val = 1 := by
  apply Subtype.ext
  rw [coe_integralProj_apply, OneMemClass.coe_one, toIntegralAdelesUnits_apply_of_not_dvd _ _ h]

variable (R K p) in
/-- Extend by one at every place away from `p`, including the infinite places. -/
def toIdele :
    LocalUnitsAt R K p →* IdeleGroup R K :=
  (integralUnitIdele R K).comp (toIntegralAdelesUnits R K p)

/-- The local unit idele factors through the integral adelic units. -/
theorem toIdele_apply (u : LocalUnitsAt R K p) :
    toIdele R K p u = integralUnitIdele R K (toIntegralAdelesUnits R K p u) :=
  MonoidHom.comp_apply _ _ _

/-- The finite component of the local unit idele is the tuple extended by one. Being the image
of an integral adelic unit, it has trivial fractional ideal by `toFractionalIdeal_unitsMap_val`. -/
@[simp] theorem toFiniteIdele_toIdele (u : LocalUnitsAt R K p) :
    IdeleGroup.toFiniteIdele R K (toIdele R K p u) =
      Units.map ((integralAdeles R K).val : integralAdeles R K →* FiniteAdeleRing R K)
        (toIntegralAdelesUnits R K p u) := by
  rw [toIdele_apply, toFiniteIdele_integralUnitIdele]

/-- At a place dividing `p`, the idele has the prescribed local unit as its coordinate. -/
@[simp] theorem ideleFiniteCoord_toIdele_of_dvd (u : LocalUnitsAt R K p)
    (v : HeightOneSpectrum R) (h : v.asIdeal ∣ Ideal.span {(p : R)}) :
    v.ideleFiniteCoord (toIdele R K p u) =
      Units.map (v.adicCompletionIntegers K).subtype (u ⟨v, h⟩) := by
  apply Units.ext
  simp [toIdele_apply, h]

/-- Away from the divisors of `p`, the finite coordinate is one. -/
@[simp] theorem ideleFiniteCoord_toIdele_of_not_dvd (u : LocalUnitsAt R K p)
    (v : HeightOneSpectrum R) (h : ¬ v.asIdeal ∣ Ideal.span {(p : R)}) :
    v.ideleFiniteCoord (toIdele R K p u) = 1 := by
  apply Units.ext
  simp [toIdele_apply, h]

@[simp] theorem ideleInfiniteCoord_toIdele (u : LocalUnitsAt R K p) (w : InfinitePlace K) :
    w.ideleInfiniteCoord (toIdele R K p u) = 1 := by
  rw [toIdele_apply, ideleInfiniteCoord_integralUnitIdele]

/-- The map `toIdele` is injective since the finite coordinates at the divisors of `p`
recover the tuple. -/
theorem toIdele_injective : Function.Injective (toIdele R K p) := by
  intro u w h
  rw [toIdele_apply, toIdele_apply, integralUnitIdele_injective.eq_iff,
    toIntegralAdelesUnits_def] at h
  exact extendByOneIntegralUnits_injective h

/-- Extension by one is continuous for the topology on integral adelic units. -/
@[continuity, fun_prop]
theorem continuous_toIntegralAdelesUnits : Continuous (toIntegralAdelesUnits R K p) := by
  rw [toIntegralAdelesUnits_def]
  exact continuous_extendByOneIntegralUnits

/-- Extension by one is continuous into the idele group. -/
@[continuity, fun_prop] theorem continuous_toIdele : Continuous (toIdele R K p) :=
  continuous_integralUnitIdele.comp continuous_toIntegralAdelesUnits

variable (R K p) in
/-- Diagonal localisation of global units. -/
def diagonal : Rˣ →* LocalUnitsAt R K p :=
  MonoidHom.pi fun v ↦ Units.map (algebraMap R (v.val.adicCompletionIntegers K)).toMonoidHom

/-- At each place the diagonal unit is the image under the local algebra map. -/
@[simp] theorem diagonal_apply (u : Rˣ) (v) :
    (diagonal R K p u v).val = algebraMap R (v.val.adicCompletionIntegers K) u.val := by
  simp only [diagonal, MonoidHom.pi_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

@[simp] theorem diagonal_neg_one : diagonal R K p (-1) = -1 := by
  funext v
  exact Units.ext (by simp)

/-- The diagonal map on global units is injective if at least one prime divides `(p)`. -/
theorem diagonal_injective [Nonempty (PrimesDividingNat R p)] :
    Function.Injective (diagonal R K p) := by
  unfold diagonal
  apply MonoidHom.pi_injective
  intro v
  exact Units.map_injective (FaithfulSMul.algebraMap_injective _ _)

end LocalUnitsAt

end TauCeti.GlobalNumberFields
