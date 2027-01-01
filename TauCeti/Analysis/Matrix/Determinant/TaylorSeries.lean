/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.TaylorSeries
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.RingTheory.PowerSeries.Matrix.Determinant

/-!
# Taylor expansion of a determinant

Taking the Taylor expansion entrywise commutes with the determinant (`TauCeti.taylorSeries_det`).
This lets one study the order of vanishing of a determinant by linear algebra over formal power
series. For instance, if every matrix `taylorCoeff F a k` of Taylor coefficients of order `k` has
rank at most `h`, then `det (F z)` vanishes at `a` to order at least `∑ i ∈ range L, i / h`, where
`L` is the size of `F` (`TauCeti.le_analyticOrderAt_det_of_rank_taylorCoeff_le`). This is the
order estimate behind the interpolation determinants of M. Laurent.

## Main results

* `TauCeti.taylorSeries_det`: the Taylor series of a determinant is the determinant of the
  Taylor matrix.
* `TauCeti.le_analyticOrderAt_det_of_rank_taylorCoeff_le`: Taylor coefficient matrices of rank at
  most `h` force a zero of order at least `∑ i ∈ range L, i / h`.
-/

public section

namespace TauCeti

open Matrix

/-- The Taylor series of the determinant of an analytic matrix is the determinant
of the matrix of Taylor series at the same point. -/
theorem taylorSeries_det {𝕜 R n : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing R] [NormedAlgebra 𝕜 R] [Fintype n] [DecidableEq n]
    {F : 𝕜 → Matrix n n R} {a : 𝕜} (hF : ∀ i j, AnalyticAt 𝕜 (fun z ↦ F z i j) a) :
    taylorSeries (fun z ↦ (F z).det) a = (taylorMatrix F a).det := by
  let p := fun (σ : Equiv.Perm n) (i : n) (z : 𝕜) ↦ F z (σ i) i
  let s := fun σ : Equiv.Perm n ↦ ((Equiv.Perm.sign σ : ℤ) : R)
  have hp (σ : Equiv.Perm n) : AnalyticAt 𝕜 (∏ i, p σ i) a :=
    Finset.analyticAt_prod _ fun i _ ↦ hF _ _
  have he : (fun z ↦ (F z).det) = ∑ σ, (fun _ : 𝕜 ↦ s σ) * (∏ i, p σ i) := by
    funext z
    simp [det_apply', Finset.sum_apply, Finset.prod_apply, p, s]
  rw [he, taylorSeries_sum _ (fun σ _ ↦ analyticAt_const.mul (hp σ)), det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [taylorSeries_mul analyticAt_const (hp σ), taylorSeries_const,
    taylorSeries_prod _ (fun i _ ↦ hF (σ i) i)]
  simp [s]

/-- **Order of vanishing of a determinant with Taylor coefficients of low rank.** If the entries of
`F` are analytic at `a` with values in a normed integral domain and, for every `k`, the matrix
`taylorCoeff F a k` of their Taylor coefficients of order `k` has rank at most `h`, then
`det (F z)` vanishes at `a` to order at least `∑ i ∈ range L, i / h`, where `L` is the size of
`F`. This order is at least `L (L - h) / (2 h)` by `Finset.mul_sub_le_two_mul_mul_sum_range_div`. -/
theorem le_analyticOrderAt_det_of_rank_taylorCoeff_le {𝕜 K n : Type*}
    [NontriviallyNormedField 𝕜] [NormedCommRing K] [IsDomain K] [NormedAlgebra 𝕜 K] [Fintype n]
    [DecidableEq n]
    {F : 𝕜 → Matrix n n K} {a : 𝕜} (hF : ∀ i j, AnalyticAt 𝕜 (fun z ↦ F z i j) a) {h : ℕ}
    (hrank : ∀ k, (taylorCoeff F a k).rank ≤ h) :
    ((∑ i ∈ Finset.range (Fintype.card n), i / h : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z ↦ (F z).det) a := by
  rw [← (AnalyticAt.matrix_det hF).X_pow_dvd_taylorSeries_iff, taylorSeries_det hF]
  exact PowerSeries.X_pow_dvd_det_of_rank_map_coeff_le _ fun k ↦ taylorCoeff_def F a k ▸ hrank k

end TauCeti
