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
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Meromorphic.TaylorRadius
import TauCeti.RingTheory.PowerSeries.Nonneg

/-!
# Poles of the factors of a product of positive power series

Let `F = ∏ i, f i` be an infinite product of real power series with nonnegative coefficients and
constant coefficients at least `1`. If `F` and a factor `f i` are the Taylor series at `0` of
meromorphic functions, then the poles of the factor are no closer to `0` than those of the product.

This is how a bound for the poles of a global `L`-series with positive coefficients gives bounds for
the poles of its local factors, which are the inverses of Frobenius eigenvalues. Nonnegativity is
essential: `(1 - z)⁻¹` has a pole at `1`, but `(1 - z)⁻¹ * (1 - z)` continues to the constant `1`.

## Main results

* `PowerSeries.WithPiTopology.meromorphicOrderAt_nonneg_of_hasProd`: if the product has no poles in
  a disc about `0`, neither does the factor.
* `PowerSeries.WithPiTopology.infEDist_poles_le_of_hasProd`: comparison of the distances from `0` to
  the nearest pole.

## References

* P. Deligne, *La conjecture de Weil. I*, Publications Mathématiques de l'IHÉS 43 (1974),
  Lemme (3.6), p. 284.
-/

public section

open Metric FormalMultilinearSeries
open scoped ENNReal PowerSeries.WithPiTopology

namespace PowerSeries.WithPiTopology

variable {ι : Type*} {f : ι → ℝ⟦X⟧} {F : ℝ⟦X⟧} {i : ι} {G g : ℂ → ℂ}

/-- The comparison of radii of convergence for the complex series with the coefficients of a
positive product and of one of its factors. -/
private theorem radius_ofScalars_le_of_hasProd (h : HasProd f F)
    (hf : ∀ i n, 0 ≤ coeff n (f i)) (hf0 : ∀ j ≠ i, 1 ≤ constantCoeff (f j)) :
    (ofScalars ℂ fun n ↦ ((coeff n F : ℝ) : ℂ)).radius ≤
      (ofScalars ℂ fun n ↦ ((coeff n (f i) : ℝ) : ℂ)).radius := by
  rw [← radius_eq_radius_of_norm_eq (f := F) _ fun n ↦ by simp,
    ← radius_eq_radius_of_norm_eq (f := f i) _ fun n ↦ by simp]
  exact radius_le_radius_of_hasProd h hf hf0

/-- **Pole-free discs of a positive product.** Let `F = ∏ i, f i` be a product of real power series
with nonnegative coefficients, the factors other than `f i` having constant coefficient at least
`1`. Let `G` and `g` be meromorphic on a disc about `0`, with Taylor series `F` and `f i` at `0`.
If `G` has no poles in the disc, neither does `g`. -/
theorem meromorphicOrderAt_nonneg_of_hasProd (h : HasProd f F)
    (hf : ∀ i n, 0 ≤ coeff n (f i)) (hf0 : ∀ j ≠ i, 1 ≤ constantCoeff (f j))
    (hG : HasFPowerSeriesAt G (ofScalars ℂ fun n ↦ ((coeff n F : ℝ) : ℂ)) 0)
    (hg : HasFPowerSeriesAt g (ofScalars ℂ fun n ↦ ((coeff n (f i) : ℝ) : ℂ)) 0) {r : ℝ≥0∞}
    (hGm : MeromorphicOn G (eball 0 r)) (hgm : MeromorphicOn g (eball 0 r))
    (hGr : ∀ z ∈ eball 0 r, 0 ≤ meromorphicOrderAt G z) {z : ℂ} (hz : z ∈ eball 0 r) :
    0 ≤ meromorphicOrderAt g z :=
  hg.meromorphicOrderAt_nonneg_of_le_radius hgm
    ((hG.le_radius_of_forall_meromorphicOrderAt_nonneg hGm hGr).trans
      (radius_ofScalars_le_of_hasProd h hf hf0)) hz

/-- **Poles of the factors of a positive product.** Let `F = ∏ i, f i` be a product of real power
series with nonnegative coefficients, the factors other than `f i` having constant coefficient at
least `1`. Let `G` and `g` be meromorphic on `ℂ`, with Taylor series `F` and `f i` at `0`. Then the
distance from `0` to the nearest pole of `g` is at least that to the nearest pole of `G`. Both
distances are infinite when there are no poles. -/
theorem infEDist_poles_le_of_hasProd (h : HasProd f F)
    (hf : ∀ i n, 0 ≤ coeff n (f i)) (hf0 : ∀ j ≠ i, 1 ≤ constantCoeff (f j))
    (hG : HasFPowerSeriesAt G (ofScalars ℂ fun n ↦ ((coeff n F : ℝ) : ℂ)) 0)
    (hg : HasFPowerSeriesAt g (ofScalars ℂ fun n ↦ ((coeff n (f i) : ℝ) : ℂ)) 0)
    (hGm : Meromorphic G) (hgm : Meromorphic g) :
    infEDist 0 {z | meromorphicOrderAt G z < 0} ≤ infEDist 0 {z | meromorphicOrderAt g z < 0} := by
  rw [← hG.radius_eq_infEDist_poles hGm,
    ← hg.radius_eq_infEDist_poles hgm]
  exact radius_ofScalars_le_of_hasProd h hf hf0

end PowerSeries.WithPiTopology
