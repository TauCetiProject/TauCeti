/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Ultrametric normed fields from algebra maps

A normed field is ultrametric as soon as the image of some algebra's scalars lies in its
closed unit ball, since the natural numbers then lie there too. This is the algebra-map form
of Mathlib's `IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one`.
-/

public section

namespace IsUltrametricDist

/-- A normed field is ultrametric if an algebra's scalars lie in its closed unit ball. -/
theorem isUltrametricDist_of_forall_norm_algebraMap_le_one {R C : Type*}
    [CommSemiring R] [NormedField C] [Algebra R C]
    (hR : ∀ r : R, ‖algebraMap R C r‖ ≤ 1) : IsUltrametricDist C :=
  isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ by
    simpa using hR (n : R)

end IsUltrametricDist

namespace TauCeti.NormedField

/-- An element of an ultrametric normed field lies in the valuation subring of
`NormedField.valuation` iff its norm is at most `1`. -/
theorem mem_valuationSubring_iff_norm_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x : K} : x ∈ (NormedField.valuation (K := K)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe, NormedField.valuation_apply,
    coe_nnNorm, NNReal.coe_one]

/-- An element of the valuation subring of `NormedField.valuation` lies in its maximal ideal iff
its norm in `K` is strictly less than `1`. -/
theorem mem_maximalIdeal_valuationSubring_iff_norm_lt_one {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x : (NormedField.valuation (K := K)).valuationSubring} :
    x ∈ IsLocalRing.maximalIdeal (NormedField.valuation (K := K)).valuationSubring ↔
      ‖(x : K)‖ < 1 := by
  rw [Valuation.mem_maximalIdeal_iff K (NormedField.valuation (K := K)), ← NNReal.coe_lt_coe,
    NormedField.valuation_apply, coe_nnNorm, NNReal.coe_one]

end TauCeti.NormedField
