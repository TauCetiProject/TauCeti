/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Meromorphic.TaylorRadius
import TauCeti.RingTheory.PowerSeries.Nonneg

/-!
# Poles of the factors of a product of positive power series

Let `F = ∏ i, f i` be an infinite product of real power series with nonnegative coefficients and
constant coefficients at least `1`. If `F` and a factor `f i` are the Taylor series at `0` of
meromorphic functions, then the poles of the factor are no closer to `0` than those of the product.

This is how a bound for the poles of a global `L`-series with positive coefficients gives bounds for
the poles of its local factors. At a closed point of degree `d`, these are the solutions `t` of
`t ^ d = α⁻¹` for the Frobenius eigenvalues `α`. Nonnegativity is essential: `(1 - z)⁻¹` has a pole
at `1`, but `(1 - z)⁻¹ * (1 - z)` continues to the constant `1`.

## Main results

* `HasProd.meromorphicOrderAt_nonneg`: if the product has no poles in a disc about `0`, neither does
  the factor.
* `HasProd.infEDist_poles_le`: comparison of the distances from `0` to the nearest pole.

## References

* P. Deligne, *La conjecture de Weil. I*, Publications Mathématiques de l'IHÉS 43 (1974),
  Lemme (3.6), p. 284.
-/

public section

open Metric FormalMultilinearSeries PowerSeries
open scoped ENNReal PowerSeries.WithPiTopology

namespace HasProd

variable {ι : Type*} {L : SummationFilter ι} [L.NeBot] [L.LeAtTop]
  {f : ι → ℝ⟦X⟧} {F : ℝ⟦X⟧} {i : ι} {G g : ℂ → ℂ}

/-- **Pole-free discs of a positive product.** Let `F = ∏ i, f i` be a product of real power series
with nonnegative coefficients, the factors other than `f i` having constant coefficient at least
`1`. Let `G` and `g` be meromorphic on a disc about `0`, with Taylor series `F` and `f i` at `0`.
If `G` has no poles in the disc, neither does `g`. -/
theorem meromorphicOrderAt_nonneg (h : HasProd f F L)
    (hf : ∀ i n, 0 ≤ coeff n (f i)) (hf0 : ∀ j ≠ i, 1 ≤ constantCoeff (f j))
    (hG : HasFPowerSeriesAt G (ofScalars ℂ fun n ↦ ((coeff n F : ℝ) : ℂ)) 0)
    (hg : HasFPowerSeriesAt g (ofScalars ℂ fun n ↦ ((coeff n (f i) : ℝ) : ℂ)) 0) {r : ℝ≥0∞}
    (hGm : MeromorphicOn G (eball 0 r)) (hgm : MeromorphicOn g (eball 0 r))
    (hGr : ∀ z ∈ eball 0 r, 0 ≤ meromorphicOrderAt G z) {z : ℂ} (hz : z ∈ eball 0 r) :
    0 ≤ meromorphicOrderAt g z :=
  hg.meromorphicOrderAt_nonneg_of_le_radius hgm
    ((hG.le_radius_of_forall_meromorphicOrderAt_nonneg hGm hGr).trans
      (h.radius_ofScalars_le_radius_ofScalars hf hf0)) hz

/-- **Poles of the factors of a positive product.** Let `F = ∏ i, f i` be a product of real power
series with nonnegative coefficients, the factors other than `f i` having constant coefficient at
least `1`. Let `G` and `g` be meromorphic on `ℂ`, with Taylor series `F` and `f i` at `0`. Then the
distance from `0` to the nearest pole of `g` is at least that to the nearest pole of `G`. Both
distances are infinite when there are no poles. -/
theorem infEDist_poles_le (h : HasProd f F L)
    (hf : ∀ i n, 0 ≤ coeff n (f i)) (hf0 : ∀ j ≠ i, 1 ≤ constantCoeff (f j))
    (hG : HasFPowerSeriesAt G (ofScalars ℂ fun n ↦ ((coeff n F : ℝ) : ℂ)) 0)
    (hg : HasFPowerSeriesAt g (ofScalars ℂ fun n ↦ ((coeff n (f i) : ℝ) : ℂ)) 0)
    (hGm : Meromorphic G) (hgm : Meromorphic g) :
    infEDist 0 {z | meromorphicOrderAt G z < 0} ≤ infEDist 0 {z | meromorphicOrderAt g z < 0} := by
  rw [← hG.radius_eq_infEDist_poles hGm,
    ← hg.radius_eq_infEDist_poles hgm]
  exact h.radius_ofScalars_le_radius_ofScalars hf hf0

end HasProd
