/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.NumberTheory.GaloisRepresentation.GaugeChart.PowerSeries
public import TauCeti.RingTheory.MvPowerSeries.BaseChange
import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

/-!
# Dimension and geometric integrality of the gauge chart components

The power series gauge chart of `TauCeti.NumberTheory.GaloisRepresentation.GaugeChart.PowerSeries`
at one embedding is the quotient of the power series ring `O⟦Param⟧` in eight parameters by the
chart ideal `TauCeti.GaugeChart.seriesIdeal`, and it has the two components
`TauCeti.GaugeChart.seriesComponentIdeal21` and `TauCeti.GaugeChart.seriesComponentIdeal30` of
labelled Hodge–Tate weights `(2,1)` and `(3,0)`. To count the components of the completed tensor
product of the charts over all embeddings, each component must be known to have the right
dimension and to stay a domain after every finite extension of the coefficients. This file proves
both.

**Dimension.** Over a Noetherian local domain `O`, complete for its maximal ideal, with `p` in the
maximal ideal, the chart and each of its two components have Krull dimension `dim O + 3`: they
have relative dimension three over `O`. Indeed, eliminating the four solved coordinates
(`TauCeti.GaugeChart.nonempty_algEquiv_quotient_seriesIdeal`) makes each of them a hypersurface in
the power series ring in the four free parameters, cut out by a nonzero series with non-unit
constant coefficient. For the `(3,0)` component and the chart this uses `2 * p ≠ 0`: otherwise the
factor `factor30` of shape `t^(2,1)` with `a = 1` vanishes.

**Geometric integrality.** Let `O'` be a finite free `O`-algebra which is a complete regular local
ring in which `p = ϖ' ^ m * v'` for a prime `ϖ'`, a unit `v'` and `m > 0`; for instance the ring of
integers of a finite extension of the fraction field of a complete discrete valuation ring `O` of
mixed characteristic. Then `O' ⊗[O] (O⟦Param⟧ ⧸ P)` is the chart of the same shape over `O'`
(`MvPowerSeries.baseChangeQuotientEquiv`, `TauCeti.GaugeChart.map_seriesComponentIdeal21`), so it
is a domain for each component ideal `P`, and the scalar extension of the chart is reduced. No
condition on `O` itself is needed beyond those making the residual values `u₀`, `d₀` and the
constants `2`, `a`, `a - 1`, `a - 2`, `a + 1` units.

## Main results

* `TauCeti.GaugeChart.ringKrullDim_quotient_seriesIdeal`,
  `TauCeti.GaugeChart.ringKrullDim_quotient_seriesComponentIdeal21`,
  `TauCeti.GaugeChart.ringKrullDim_quotient_seriesComponentIdeal30`: the chart and its two
  components have dimension `dim O + 3`.
* `TauCeti.GaugeChart.isDomain_tensorProduct_quotient_seriesComponentIdeal21`,
  `TauCeti.GaugeChart.isDomain_tensorProduct_quotient_seriesComponentIdeal30`: the two components
  are geometrically integral, that is, they remain domains after a finite free extension of the
  coefficients as above.
* `TauCeti.GaugeChart.isReduced_tensorProduct_quotient_seriesIdeal`: the chart remains reduced
  after such an extension.

## References

* [BHHMS23] C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and
  mod `p` cohomology for `GL₂`*, Invent. Math. 234 (2023), 1–128; arXiv:2009.03127v7, Lemma 3.3.1
  and §4.2 (proof of Proposition 4.2.1, pp. 28–33).
-/

public section

open IsLocalRing MvPowerSeries
open scoped TensorProduct

namespace TauCeti.GaugeChart

variable {O : Type*} [CommRing O] {w : Shape} {a p u₀ d₀ : O}

/-! ### Dimension -/

section Dimension

/-- In the four free parameters, the factor `factor21` has constant coefficient in the maximal
ideal. -/
private theorem constantCoeff_toFreeMvPowerSeries_factor21_mem [IsLocalRing O]
    (hp : p ∈ maximalIdeal O) :
    constantCoeff (toFreeMvPowerSeries u₀ d₀ (factor21 w a p)) ∈ maximalIdeal O := by
  cases w <;> simp [hp, algebraMap_apply, -mem_maximalIdeal]

/-- In the four free parameters, the factor `factor30` has constant coefficient in the maximal
ideal. -/
private theorem constantCoeff_toFreeMvPowerSeries_factor30_mem [IsLocalRing O]
    (hp : p ∈ maximalIdeal O) :
    constantCoeff (toFreeMvPowerSeries u₀ d₀ (factor30 w a p)) ∈ maximalIdeal O := by
  cases w <;> simp [hp, algebraMap_apply, Ideal.mul_mem_left, -mem_maximalIdeal]

/-- A starred coordinate `C c + X i` is a nonzero series. -/
private theorem C_add_X_ne_zero [Nontrivial O] (c : O) (i : FreeParam) :
    (C c + X i : MvPowerSeries FreeParam O) ≠ 0 := fun h ↦ by
  classical
  simpa [coeff_C] using congrArg (coeff (Finsupp.single i 1)) h

/-- Over a domain, the factor `factor21` is nonzero in the four free parameters. -/
private theorem toFreeMvPowerSeries_factor21_ne_zero [IsDomain O] :
    toFreeMvPowerSeries u₀ d₀ (factor21 w a p) ≠ 0 := by
  cases w with
  | t21 => simpa using mul_ne_zero (C_add_X_ne_zero u₀ .u) (X_ne_zero (R := O) FreeParam.x)
  | t12 => simpa using mul_ne_zero (C_add_X_ne_zero d₀ .d) (X_ne_zero (R := O) FreeParam.y)
  | wt21 =>
    -- Either the constant coefficient `p` or the monomial `x * y` is nonzero.
    by_cases hp : p = 0
    · simp [hp]
    · exact fun h ↦ hp (by simpa [algebraMap_apply] using congrArg constantCoeff h)

/-- The factor `factor30` is nonzero in the four free parameters when `2 * p ≠ 0`: its constant
coefficient is `-(2 * p)` or `p`. -/
private theorem toFreeMvPowerSeries_factor30_ne_zero (h2p : 2 * p ≠ 0) :
    toFreeMvPowerSeries u₀ d₀ (factor30 w a p) ≠ 0 := fun h ↦ by
  have hc := congrArg constantCoeff h
  cases w with
  | wt21 => exact right_ne_zero_of_mul h2p (by simpa [algebraMap_apply] using hc)
  | _ => exact h2p (by simpa [algebraMap_apply] using hc)

variable [IsLocalRing O] [IsNoetherianRing O] [IsDomain O]

/-- A nonzero series in the four free parameters with constant coefficient in the maximal ideal
cuts out a quotient of dimension `dim O + 3`. -/
private theorem ringKrullDim_quotient_span_singleton {g : MvPowerSeries FreeParam O} (hg : g ≠ 0)
    (hm : constantCoeff g ∈ maximalIdeal O) :
    ringKrullDim (MvPowerSeries FreeParam O ⧸ Ideal.span {g}) = ringKrullDim O + 3 := by
  have h := TauCeti.MvPowerSeries.ringKrullDim_quotient_span_singleton_add_one
    (mem_nonZeroDivisors_of_ne_zero hg) hm
  rw [Nat.card_eq_fintype_card, show Fintype.card FreeParam = 3 + 1 by decide, Nat.cast_add,
    Nat.cast_one, ← add_assoc] at h
  exact ENat.WithBot.add_one_cancel.1 (by exact_mod_cast h)

variable [IsAdicComplete (maximalIdeal O) O]

/-- **The `(2,1)` component has relative dimension three.** Over a Noetherian local domain `O`,
complete for its maximal ideal, with `p` in the maximal ideal, the `(2,1)` component of the power
series chart has Krull dimension `dim O + 3`. -/
theorem ringKrullDim_quotient_seriesComponentIdeal21 (hp : p ∈ maximalIdeal O) :
    ringKrullDim (MvPowerSeries Param O ⧸ seriesComponentIdeal21 w a p u₀ d₀) =
      ringKrullDim O + 3 := by
  obtain ⟨-, ⟨e⟩, -⟩ := nonempty_algEquiv_quotient_seriesIdeal w a p u₀ d₀ hp
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
  exact ringKrullDim_quotient_span_singleton toFreeMvPowerSeries_factor21_ne_zero
    (constantCoeff_toFreeMvPowerSeries_factor21_mem hp)

/-- **The `(3,0)` component has relative dimension three.** Over a Noetherian local domain `O`,
complete for its maximal ideal, with `p` in the maximal ideal and `2 * p ≠ 0`, the `(3,0)`
component of the power series chart has Krull dimension `dim O + 3`. -/
theorem ringKrullDim_quotient_seriesComponentIdeal30 (hp : p ∈ maximalIdeal O) (h2p : 2 * p ≠ 0) :
    ringKrullDim (MvPowerSeries Param O ⧸ seriesComponentIdeal30 w a p u₀ d₀) =
      ringKrullDim O + 3 := by
  obtain ⟨-, -, ⟨e⟩⟩ := nonempty_algEquiv_quotient_seriesIdeal w a p u₀ d₀ hp
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
  exact ringKrullDim_quotient_span_singleton (toFreeMvPowerSeries_factor30_ne_zero h2p)
    (constantCoeff_toFreeMvPowerSeries_factor30_mem hp)

/-- **The chart has relative dimension three.** Over a Noetherian local domain `O`, complete for
its maximal ideal, with `p` in the maximal ideal and `2 * p ≠ 0`, the power series chart has Krull
dimension `dim O + 3`. -/
theorem ringKrullDim_quotient_seriesIdeal (hp : p ∈ maximalIdeal O) (h2p : 2 * p ≠ 0) :
    ringKrullDim (MvPowerSeries Param O ⧸ seriesIdeal w a p u₀ d₀) = ringKrullDim O + 3 := by
  obtain ⟨⟨e⟩, -, -⟩ := nonempty_algEquiv_quotient_seriesIdeal w a p u₀ d₀ hp
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, equations_four, map_mul]
  refine ringKrullDim_quotient_span_singleton
    (mul_ne_zero toFreeMvPowerSeries_factor21_ne_zero (toFreeMvPowerSeries_factor30_ne_zero h2p)) ?_
  rw [map_mul]
  exact Ideal.mul_mem_right _ _ (constantCoeff_toFreeMvPowerSeries_factor21_mem hp)

end Dimension

/-! ### Geometric integrality -/

section BaseChange

variable {O' : Type*} [CommRing O'] [Algebra O O']

/-- The unit hypotheses on the constant `a` pass to its image in `O'`. -/
private theorem isUnit_algebraMap_of_isUnit (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) :
    IsUnit (algebraMap O O' a * (algebraMap O O' a - 1) * (algebraMap O O' a - 2) *
      (algebraMap O O' a + 1)) := by
  simpa [map_ofNat] using ha.map (algebraMap O O')

variable [Module.Free O O'] [Module.Finite O O'] [IsRegularLocalRing O']
  [IsAdicComplete (maximalIdeal O') O'] {ϖ' v' : O'} {m : ℕ} (hϖ' : Prime ϖ') (hm : 0 < m)
  (hv' : IsUnit v') (hp' : algebraMap O O' p = ϖ' ^ m * v')
include hϖ' hm hv' hp'

/-- **The `(2,1)` component is geometrically integral.** Let `O'` be a finite free `O`-algebra
which is a complete regular local ring in which the image of `p` is `ϖ' ^ m * v'`, with `ϖ'`
prime, `v'` a unit and `m > 0`. If the residual values `u₀` and `d₀` are units, then the scalar
extension to `O'` of the `(2,1)` component of the power series chart is a domain. -/
theorem isDomain_tensorProduct_quotient_seriesComponentIdeal21 (hu₀ : IsUnit u₀)
    (hd₀ : IsUnit d₀) :
    IsDomain (O' ⊗[O] (MvPowerSeries Param O ⧸ seriesComponentIdeal21 w a p u₀ d₀)) := by
  have := isPrime_seriesComponentIdeal21 (w := w) (a := algebraMap O O' a) hϖ' hm hv' hp'
    (hu₀.map (algebraMap O O')) (hd₀.map (algebraMap O O'))
  rw [← map_seriesComponentIdeal21] at this
  exact MulEquiv.isDomain _ (MvPowerSeries.baseChangeQuotientEquiv Param O O' _).toMulEquiv

/-- **The `(3,0)` component is geometrically integral.** Let `O'` be a finite free `O`-algebra
which is a complete regular local ring in which the image of `p` is `ϖ' ^ m * v'`, with `ϖ'`
prime, `v'` a unit and `m > 0`. If `2`, `a`, `a - 1`, `a - 2` and `a + 1` are units, then the
scalar extension to `O'` of the `(3,0)` component of the power series chart is a domain. -/
theorem isDomain_tensorProduct_quotient_seriesComponentIdeal30 (h2 : IsUnit (2 : O))
    (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) :
    IsDomain (O' ⊗[O] (MvPowerSeries Param O ⧸ seriesComponentIdeal30 w a p u₀ d₀)) := by
  have := isPrime_seriesComponentIdeal30 (w := w) (u₀ := algebraMap O O' u₀)
    (d₀ := algebraMap O O' d₀) hϖ' hm hv' hp' (by simpa [map_ofNat] using h2.map (algebraMap O O'))
    (isUnit_algebraMap_of_isUnit ha)
  rw [← map_seriesComponentIdeal30] at this
  exact MulEquiv.isDomain _ (MvPowerSeries.baseChangeQuotientEquiv Param O O' _).toMulEquiv

/-- **The chart is geometrically reduced.** Under the hypotheses of
`TauCeti.GaugeChart.isDomain_tensorProduct_quotient_seriesComponentIdeal21` and
`TauCeti.GaugeChart.isDomain_tensorProduct_quotient_seriesComponentIdeal30`, the scalar extension
to `O'` of the power series chart is reduced. -/
theorem isReduced_tensorProduct_quotient_seriesIdeal (hu₀ : IsUnit u₀) (hd₀ : IsUnit d₀)
    (h2 : IsUnit (2 : O)) (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) :
    IsReduced (O' ⊗[O] (MvPowerSeries Param O ⧸ seriesIdeal w a p u₀ d₀)) := by
  have h := isRadical_seriesIdeal (w := w) hϖ' hm hv' hp' (hu₀.map (algebraMap O O'))
    (hd₀.map (algebraMap O O')) (by simpa [map_ofNat] using h2.map (algebraMap O O'))
    (isUnit_algebraMap_of_isUnit ha)
  rw [← map_seriesIdeal, Ideal.isRadical_iff_quotient_reduced] at h
  exact isReduced_of_injective _ (MvPowerSeries.baseChangeQuotientEquiv Param O O' _).injective

end BaseChange

end TauCeti.GaugeChart
