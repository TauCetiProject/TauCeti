/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Henselian
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic

/-!
# Finite separable extensions of a henselian discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K`, and let `R'` be the local ring of a
chosen place of a finite separable extension of `K` (`TauCeti.FiniteDVRExtension`). If `R` is
henselian, the integral closure of `R` in the extension field is a discrete valuation ring, so the
place is unique, and `R'` is the integral closure itself. In particular `R'` is integral over `R`.

The residue field of `R'` is a quotient of the integral closure, so it is algebraic over that of
`R`, whether or not `R` is henselian. If the residue field of `R` is separably closed, the extension
of residue fields is therefore purely inseparable. Both statements apply to a strictly henselian
`R`.

## Main results

* `TauCeti.FiniteDVRExtension.isIntegral_localRing`: if `R` is henselian, `R'` is integral over `R`.
* `TauCeti.FiniteDVRExtension.isPurelyInseparable_residueField`: if the residue field of `R` is
  separably closed, the extension of residue fields is purely inseparable.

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
instance isIntegral_localRing [HenselianLocalRing R] (E : FiniteDVRExtension R K) :
    Algebra.IsIntegral R E.localRing := by
  have := TauCeti.integralClosure.isDiscreteValuationRing R K E.extensionField
  have hp : E.prime = maximalIdeal E.integralClosure := IsLocalRing.eq_maximalIdeal inferInstance
  have hle : E.prime.primeCompl ≤ IsUnit.submonoid E.integralClosure := fun x hx ↦
    IsLocalRing.notMem_maximalIdeal.mp fun h ↦ hx (hp ▸ h)
  exact .of_surjective (IsScalarTower.toAlgHom R E.integralClosure E.localRing)
    (IsLocalization.atUnits _ _ (S := E.localRing) hle).surjective

/-- If the residue field of `R` is separably closed, the residue field at every place of a finite
separable extension is purely inseparable over it. -/
instance isPurelyInseparable_residueField [IsSepClosed (ResidueField R)]
    (E : FiniteDVRExtension R K) :
    IsPurelyInseparable (ResidueField R) (ResidueField E.localRing) := by
  -- `ResidueField E.localRing` is by definition the quotient by the maximal ideal, which is the
  -- quotient of the integral closure by `E.prime`.
  have hsurj : Function.Surjective (algebraMap E.integralClosure (ResidueField E.localRing)) := by
    intro x
    obtain ⟨y, hy⟩ :=
      (IsLocalization.AtPrime.equivQuotMaximalIdeal E.prime E.localRing).surjective x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨c, hy⟩
  have : Algebra.IsIntegral R (ResidueField E.localRing) :=
    .of_surjective (IsScalarTower.toAlgHom R E.integralClosure (ResidueField E.localRing)) hsurj
  have : Algebra.IsIntegral (ResidueField R) (ResidueField E.localRing) := .tower_top R
  infer_instance

end TauCeti.FiniteDVRExtension
