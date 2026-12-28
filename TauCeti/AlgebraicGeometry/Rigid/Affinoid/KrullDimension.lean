/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Stalk
public import Mathlib.RingTheory.Ideal.Height

import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Localization.Basic
import TauCeti.RingTheory.Affinoid.KrullDimension

/-!
# Dimension at classical points of an affinoid space

The analytic stalk at a classical point and the algebraic localization at its maximal ideal
have isomorphic completions. Their Krull dimensions therefore agree. For an affinoid integral
domain this gives the dimension of the algebra at every classical point. In particular,
on the closed unit polydisc every classical stalk has dimension the number of variables.

## References

* S. Bosch, *Lectures on Formal and Rigid Geometry*, §4.1 (comparison of completions).
* B. Conrad, *Irreducible components of rigid spaces*, Lemma 2.1.5 (heights of maximal ideals).
-/

public section

open IsLocalRing MvPowerSeries

namespace TauCeti.AffinoidSubdomain

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]

/-- At every classical point of an affinoid space the Krull dimension of the analytic stalk
equals the height of the corresponding maximal ideal. -/
@[simp]
theorem ringKrullDim_stalk (x : MaximalSpectrum A) :
    ringKrullDim (stalk K x) = x.asIdeal.height := by
  have := hA.out.isNoetherianRing
  let R := Localization.AtPrime x.asIdeal
  let e := (completionRingEquiv K x).symm.trans
    (_root_.AdicCompletion.equivMaximalIdealOfAtPrime x.asIdeal R).toRingEquiv
  calc
    ringKrullDim (stalk K x) =
        ringKrullDim (AdicCompletion (maximalIdeal (stalk K x)) (stalk K x)) :=
      (AdicCompletion.ringKrullDim_eq le_rfl).symm
    _ = ringKrullDim (AdicCompletion (maximalIdeal R) R) := ringKrullDim_eq_of_ringEquiv e
    _ = ringKrullDim R := AdicCompletion.ringKrullDim_eq le_rfl
    _ = x.asIdeal.height := IsLocalization.AtPrime.ringKrullDim_eq_height x.asIdeal R

/-- On an integral affinoid space every classical stalk has the dimension of the algebra. -/
theorem ringKrullDim_stalk_of_isDomain [IsDomain A] (x : MaximalSpectrum A) :
    ringKrullDim (stalk K x) = ringKrullDim A :=
  (ringKrullDim_stalk K x).trans (hA.out.height_eq_ringKrullDim_of_isDomain x.asIdeal)

/-- On a closed unit polydisc the analytic stalk at every classical point has dimension
the number of variables. -/
theorem ringKrullDim_stalk_isRestricted_subring {σ : Type*} [Finite σ]
    (x : MaximalSpectrum (IsRestricted.subring (R := K) (fun _ : σ ↦ 1))) :
    ringKrullDim (stalk K x) = Nat.card σ :=
  (ringKrullDim_stalk_of_isDomain K x).trans TauCeti.MvPowerSeries.ringKrullDim_isRestricted_subring

end TauCeti.AffinoidSubdomain
