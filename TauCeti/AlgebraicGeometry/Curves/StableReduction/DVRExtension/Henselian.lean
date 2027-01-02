/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
public import TauCeti.RingTheory.Henselian.Strict
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic

/-!
# Finite separable extensions of a henselian discrete valuation ring

Let `R` be a henselian discrete valuation ring with fraction field `K`, and let `R'` be the local
ring of a chosen place of a finite separable extension of `K` (`TauCeti.FiniteDVRExtension`). The
integral closure of `R` in the extension field is a discrete valuation ring, so the place is unique,
and `R'` is the integral closure itself. In particular `R'` is integral over `R`, and if the residue
field of `R` is separably closed, then the extension of residue fields is purely inseparable.

## Main results

* `TauCeti.FiniteDVRExtension.isIntegral_localRing`: `R'` is integral over `R`.
* `TauCeti.FiniteDVRExtension.isPurelyInseparable_residueField`: if `R` is strictly henselian, the
  extension of residue fields is purely inseparable.

## References

* J.-P. Serre, *Local Fields*, Chapter II, §2, Proposition 3, for the complete case.
-/

public section

open IsLocalRing

universe u

namespace TauCeti.FiniteDVRExtension

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The local ring of a place of a finite separable extension is integral over a henselian discrete
valuation ring `R`: it is the integral closure of `R` in the extension field. -/
theorem isIntegral_localRing [HenselianLocalRing R] (E : FiniteDVRExtension R K) :
    Algebra.IsIntegral R E.localRing := by
  have := TauCeti.integralClosure.isDiscreteValuationRing R K E.extensionField
  have hp : E.prime = maximalIdeal E.integralClosure := IsLocalRing.eq_maximalIdeal inferInstance
  have hle : E.prime.primeCompl ≤ IsUnit.submonoid E.integralClosure := fun x hx ↦
    IsLocalRing.notMem_maximalIdeal.mp fun h ↦ hx (hp ▸ h)
  exact .of_surjective (IsScalarTower.toAlgHom R E.integralClosure E.localRing)
    (IsLocalization.atUnits _ _ (S := E.localRing) hle).surjective

/-- A finite separable extension of a strictly henselian discrete valuation ring induces a purely
inseparable extension of residue fields. -/
theorem isPurelyInseparable_residueField [IsStrictlyHenselianLocalRing R]
    (E : FiniteDVRExtension R K) :
    IsPurelyInseparable (ResidueField R) (ResidueField E.localRing) := by
  have := IsStrictlyHenselianLocalRing.isSepClosed_residueField (S := R)
  have := E.isIntegral_localRing
  have : Algebra.IsIntegral R (ResidueField E.localRing) := .trans E.localRing
  have : Algebra.IsIntegral (ResidueField R) (ResidueField E.localRing) := .tower_top R
  infer_instance

end TauCeti.FiniteDVRExtension
