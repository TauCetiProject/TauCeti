/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.TotalMass

/-!
# The compact-dual measure on the unitary group of a hermitian form

For a matrix `A` of size `n`, the **compact-dual measure** `μ^c_A` on the unitary group
`U(A) = Matrix.unitaryGroupOf A` is the Cayley measure built from the Lebesgue measure
`TauCeti.skewHermitianLebesgue n` of the skew-Hermitian matrices, divided by
`vol U(n) = TauCeti.unitaryGroupVolume n`: the image under the Cayley chart
`S ↦ (1 + A⁻¹ S / 2)(1 - A⁻¹ S / 2)⁻¹` of `|det (1 - A⁻¹ S / 2)|^(-2 n) dS / vol U(n)`. Every
signature uses this formula and the same normalisation by `vol U(n)`. The density depends on `A`,
but at `S = 0`, which the chart sends to the identity, it is `1` for every `A`. So for an
invertible hermitian `A`, `μ^c_A` is the Haar measure of `U(A)` normalised compatibly with the
compact dual `U(n)`; for `A = 1` it is the Haar probability measure of `U(n)`.

## Main definitions

* `Matrix.unitaryGroupOf.compactDualMeasure A`: the compact-dual measure `μ^c_A` on `U(A)`.

## Main results

* `Matrix.unitaryGroupOf.isHaarMeasure_compactDualMeasure`: for an invertible hermitian `A`,
  `μ^c_A` is a Haar measure.
* `Matrix.unitaryGroupOf.isProbabilityMeasure_compactDualMeasure_one`: `μ^c_1` is a probability
  measure on `U(n)`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the definition follows `New.haarU` in
  `src/Lib/DiscreteSeries/Haar/CayleyChart.lean`.
-/

public section

noncomputable section

open MeasureTheory TauCeti

namespace Matrix

namespace unitaryGroupOf

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) [MeasurableSpace (unitaryGroupOf A)]

/-- The **compact-dual measure** `μ^c_A` on the unitary group of `A`: the Cayley measure built from
the Lebesgue measure of the skew-Hermitian matrices, divided by
`vol U(n) = TauCeti.unitaryGroupVolume n`. -/
def compactDualMeasure : Measure (unitaryGroupOf A) :=
  (ENNReal.ofReal (unitaryGroupVolume n))⁻¹ • cayleyMeasure A (skewHermitianLebesgue n)

/-- The defining formula of the compact-dual measure. -/
theorem compactDualMeasure_def :
    compactDualMeasure A =
      (ENNReal.ofReal (unitaryGroupVolume n))⁻¹ • cayleyMeasure A (skewHermitianLebesgue n) :=
  (rfl)

variable {A} [BorelSpace (unitaryGroupOf A)]

/-- For an invertible hermitian `A`, the compact-dual measure is a Haar measure on `U(A)`. -/
theorem isHaarMeasure_compactDualMeasure (hA : A.IsHermitian) (hA' : IsUnit A) :
    (compactDualMeasure A).IsHaarMeasure :=
  have := isHaarMeasure_cayleyMeasure (skewHermitianLebesgue n) hA hA'
  Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (unitaryGroupVolume_pos n)).ne')

/-- The compact-dual measure of `U(n)`, the unitary group of the identity form, is a probability
measure. -/
theorem isProbabilityMeasure_compactDualMeasure_one
    [MeasurableSpace (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ))]
    [BorelSpace (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ))] :
    IsProbabilityMeasure (compactDualMeasure (1 : Matrix (Fin n) (Fin n) ℂ)) :=
  isProbabilityMeasure_inv_smul_cayleyMeasure_one

end unitaryGroupOf

end Matrix
