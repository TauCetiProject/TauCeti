/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Cont.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Composite
public import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.Continuous.Valued

/-!
# Continuous valuations of an ultrametric normed field

Let `K` be a field with an ultrametric norm, `𝒪` its valuation ring and `κ` its residue field.
A valuation of `K` is continuous exactly when its valuation subring is contained in `𝒪`: the
elements of norm less than `1` are topologically nilpotent, so no element of norm greater than `1`
can have value at most `1`. Such valuations are the composites of the norm with the valuations of
`κ` (`TauCeti.ValuationSpectrum.composite`).

## Main results

* `TauCeti.ValuationSpectrum.isContinuous_iff_valuationSubring_le`: a valuation of `K` is
  continuous exactly when its valuation subring is contained in `𝒪`.
* `TauCeti.ValuationSpectrum.range_composite_eq_cont`: the continuous valuations of `K` are the
  composites of the norm with the valuations of `κ`.
* `TauCeti.ValuationSpectrum.isContinuous_composite`: such a composite is continuous.
-/

public section

open IsLocalRing

namespace TauCeti.ValuationSpectrum

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **Continuous valuations of an ultrametric normed field.** A point of `Spv K` is continuous
exactly when its valuation subring is contained in the valuation ring of the norm. -/
theorem isContinuous_iff_valuationSubring_le {w : Spv K} :
    w.IsContinuous ↔
      w.valuation.valuationSubring ≤ (NormedField.valuation (K := K)).valuationSubring := by
  refine ⟨fun hw x hx ↦ ?_, fun h ↦ ?_⟩
  · -- the inverse of an element of norm greater than `1` is topologically nilpotent
    rw [Valuation.mem_valuationSubring_iff] at hx ⊢
    by_contra! hx1
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
    have hnil : IsTopologicallyNilpotent x⁻¹ := tendsto_pow_atTop_nhds_zero_of_norm_lt_one <| by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ (by simpa [← NNReal.coe_lt_coe] using hx1)
    have hlt := ((isContinuous_def w).mp hw).lt_one_of_isTopologicallyNilpotent hnil
    have := mul_lt_one_of_lt_of_le hlt hx
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one] at this
    exact lt_irrefl _ this
  · -- otherwise `w` is a specialization of the continuous point of the norm
    let x : Spv K := ofValuation (NormedField.valuation (K := K))
    have hx : x.valuation.valuationSubring = (NormedField.valuation (K := K)).valuationSubring :=
      (Valuation.isEquiv_iff_valuationSubring _ _).mp (isEquiv_valuation_ofValuation _)
    exact IsContinuous.of_specializes_of_supp_eq (x := x)
      ((isContinuous_ofValuation_iff _).mpr isContinuous_normedField_valuation)
      (specializes_iff_valuationSubring_le.mpr (hx ▸ h))
      ((Ideal.eq_bot_of_prime w.supp).trans (Ideal.eq_bot_of_prime x.supp).symm)

/-- The continuous valuations of `K` are the composites of the norm with the valuations of the
residue field. -/
theorem range_composite_eq_cont :
    Set.range (composite (NormedField.valuation (K := K)).valuationSubring) = cont K := by
  ext w
  rw [range_composite, Set.mem_ofPred_eq, mem_cont_iff, isContinuous_iff_valuationSubring_le]

/-- The composite of the norm with a valuation of the residue field is continuous. Not `@[simp]`:
`isContinuous_def` rewrites the left side. -/
theorem isContinuous_composite
    (u : Spv (ResidueField (NormedField.valuation (K := K)).valuationSubring)) :
    (composite _ u).IsContinuous :=
  isContinuous_iff_valuationSubring_le.mpr <| by
    rw [valuationSubring_valuation_composite]
    exact ValuationSubring.comapResidue_le

end TauCeti.ValuationSpectrum
