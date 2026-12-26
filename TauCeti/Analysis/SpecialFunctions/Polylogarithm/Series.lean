/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import TauCeti.NumberTheory.Padics.LogarithmBranch
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Polylog
public import TauCeti.RingTheory.PowerSeries.Radius
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Field.NatCast
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.HasFPowerSeriesOnBall
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.OpenDisc.Radius

/-!
# The polylogarithm series on the open unit disc of a normed field

Let `K` be a field of characteristic zero with a topology, for instance `ℂ_[p]` or a finite
extension of `ℚ_[p]`. For an integer `k`, `TauCeti.polylogSer k : K → K` is the value of the
rational polylogarithm series `q_k = ∑_{n ≥ 1} Xⁿ / nᵏ` (`TauCeti.rationalPolylogSeries`),

`Li_k(z) = ∑_{n ≥ 1} zⁿ / nᵏ`,

with the junk value `0` where the series does not converge. Over a `p`-adic field this is the
germ at `0` of Coleman's `p`-adic polylogarithm, which continues it beyond the open unit disc by
Coleman integration; the function here is defined by the series alone.

Over every normed field of characteristic zero the series has radius of convergence exactly `1`:
the coefficients `n ^ (-k)` have norm between `n ^ (-N)` and `n ^ N` for some `N`, whatever the
norm. Over a complete nontrivially normed field it is therefore the power series of `Li_k` on the
open unit disc, where it satisfies the differential recursion `z Li_{k+1}' = Li_k`. In weight `0`
it is the rational function `z / (1 - z)`, and in weight `1` it is Mathlib's `-log (1 - z)` (this
holds at every point, junk values included). Its values at points of a closed subfield lie in that
subfield, and continuous ring homomorphisms commute with it. Over an ultrametric field the series
diverges at every point of norm at least `1`, where `Li_k` takes the junk value `0`; over `ℂ` it
converges on the unit circle for `k ≥ 2`.

## Main definitions

* `TauCeti.polylogSer k`: the function `z ↦ ∑_{n ≥ 1} zⁿ / nᵏ`.

## Main results

* `TauCeti.radius_map_rationalPolylogSeries`: the radius of convergence of `∑_{n ≥ 1} Xⁿ / nᵏ` is
  `1` over every normed field of characteristic zero.
* `TauCeti.hasSum_polylogSer`: `Li_k(z) = ∑_{n ≥ 0} z ^ (n + 1) / (n + 1) ^ k` for `‖z‖ < 1`.
* `TauCeti.hasFPowerSeriesOnBall_polylogSer`: `Li_k` has the power series `q_k` on the open unit
  disc.
* `TauCeti.hasDerivAt_polylogSer_add_one`, `TauCeti.mul_deriv_polylogSer_add_one` and
  `TauCeti.hasDerivAt_polylogSer_zero`: `Li_{k+1}' = Li_k / z` on the punctured disc,
  `z Li_{k+1}' = Li_k` on the disc, and `Li_k'(0) = 1`.
* `TauCeti.polylogSer_weight_zero`, `TauCeti.polylogSer_weight_one`: `Li_0(z) = z / (1 - z)` and
  `Li_1(z) = -log (1 - z)`; `TauCeti.IsLogBranch.polylogSer_weight_one`: `Li_1(z) = -L (1 - z)`
  for every branch `L` of the logarithm, such as the branches `log_a` of the `p`-adic logarithm.
* `TauCeti.polylogSer_mem`, `TauCeti.map_polylogSer`: values at points of a closed subfield lie in
  it, and continuous ring homomorphisms commute with `Li_k` on the disc.
* `TauCeti.not_summable_pow_div_zpow_of_one_le_norm`, `TauCeti.polylogSer_of_one_le_norm`: over an
  ultrametric field the series diverges where `1 ≤ ‖z‖`, and `Li_k` is the junk value `0` there.

## References

* Hidekazu Furusho, *p-adic multiple zeta values I: p-adic multiple polylogarithms and the p-adic
  KZ equation*, Invent. Math. 155 (2004), §2.2, (2.1), Lemmas 2.7 and 2.8.
* Amnon Besser and Rob de Jeu, *The syntomic regulator for the K-theory of fields*, Ann. Sci. ENS
  36 (2003), §1.
* Robert Coleman, *Dilogarithms, regulators and p-adic L-functions*, Invent. Math. 69 (1982),
  §I.
-/

public section

open PowerSeries Filter Metric Topology
open scoped ENNReal NNReal

namespace TauCeti

section Field

variable {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]

/-- The polylogarithm series `Li_k(z) = ∑_{n ≥ 1} zⁿ / nᵏ` of integer weight `k`, as a function
on `K`: the value at `z` of the rational series `TauCeti.rationalPolylogSeries k`. Where the
series does not converge the value is the junk value `0`. Over a complete normed field it
converges exactly on the open unit disc when the norm is ultrametric. -/
noncomputable def polylogSer (k : ℤ) (z : K) : K :=
  (rationalPolylogSeries k).evalAt z

theorem polylogSer_def (k : ℤ) (z : K) : polylogSer k z = (rationalPolylogSeries k).evalAt z :=
  (rfl)

/-- `Li_k` is the value of the image of `q_k` in `K⟦X⟧`. -/
theorem polylogSer_eq_evalAt_map (k : ℤ) (z : K) :
    polylogSer k z = ((rationalPolylogSeries k).map (algebraMap ℚ K)).evalAt z := by
  rw [polylogSer_def, evalAt_map_algebraMap]

/-- Every polylogarithm vanishes at `0`. -/
@[simp]
theorem polylogSer_zero (k : ℤ) : polylogSer k (0 : K) = 0 := by
  simp [polylogSer_def]

omit [TopologicalSpace K] in
/-- The term of index `n + 1` of the series `q_k` at `z` is `z ^ (n + 1) / (n + 1) ^ k`. -/
private theorem coeff_succ_smul_pow (k : ℤ) (z : K) (n : ℕ) :
    coeff (n + 1) (rationalPolylogSeries k) • z ^ (n + 1) =
      z ^ (n + 1) / ((n + 1 : ℕ) : K) ^ k := by
  simp only [coeff_rationalPolylogSeries, Nat.add_one_ne_zero, ↓reduceIte, Rat.smul_def]
  push_cast
  rw [zpow_neg, div_eq_mul_inv, mul_comm]

/-- A sum of the series `∑_{n ≥ 0} z ^ (n + 1) / (n + 1) ^ k` is the value `Li_k(z)`. -/
theorem polylogSer_eq_of_hasSum [T2Space K] {k : ℤ} {z a : K}
    (h : HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℕ) : K) ^ k) a) : polylogSer k z = a := by
  rw [polylogSer_def, evalAt_def]
  refine HasSum.tsum_eq ((Nat.succ_injective.hasSum_iff fun n hn ↦ ?_).mp ?_)
  · obtain rfl : n = 0 := by simpa [Nat.range_succ] using hn
    simp
  · simpa only [Function.comp_def, Nat.succ_eq_add_one, coeff_succ_smul_pow] using h

end Field

/-- **Weight one**: `Li_1(z) = -log (1 - z)`, with Mathlib's logarithm `NormedSpace.log`: the
value of the formal identity `q_1 = -log (1 - X)`. Both sides are sums of the same series
`∑_{n ≥ 1} zⁿ / n`, so the identity needs no convergence hypothesis: where the series diverges
both sides are the junk value `0`. -/
@[simp]
theorem polylogSer_weight_one {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] (z : K) : polylogSer 1 z = -NormedSpace.log (1 - z) := by
  have h : (1 - X : ℚ⟦X⟧) = rescale (-1) (1 + X) := by simp [sub_eq_add_neg]
  rw [polylogSer_def, rationalPolylogSeries_one, evalAt_neg, h, logOf_rescale _ (by simp),
    logOf_one_add_X, evalAt_rescale, ← evalAt_map_algebraMap (S := K), map_log, evalAt_log,
    sub_eq_add_neg, neg_one_smul]

/-- **Weight one, with a branch of the logarithm**: on the open unit disc,
`Li_1(z) = -L (1 - z)` for every branch `L` of the logarithm, whatever its parameter. In
particular `Li_1(z) = -log_a (1 - z)` for every branch `log_a = TauCeti.padicLogBranch p a` of the
`p`-adic logarithm on `ℂ_[p]`. -/
theorem IsLogBranch.polylogSer_weight_one {K : Type*} [NormedField K] [CharZero K] {p : ℕ}
    {a : K} {L : K → K} (hL : IsLogBranch p a L) {z : K} (hz : ‖z‖ < 1) :
    polylogSer 1 z = -L (1 - z) := by
  rw [TauCeti.polylogSer_weight_one, hL.map_of_norm_sub_one_lt_one (by simpa using hz)]

/-- A topologically closed subfield of `K` contains the values of `Li_k` at its points: the
coefficients of the series are rational. For instance a closed subfield of `ℂ_[p]` contains
`Li_k(z)` whenever it contains `z`. -/
theorem polylogSer_mem {K S : Type*} [Field K] [CharZero K] [TopologicalSpace K] [SetLike S K]
    [SubfieldClass S K] {s : S} (hs : IsClosed (s : Set K)) (k : ℤ) {z : K} (hz : z ∈ s) :
    polylogSer k z ∈ s := by
  rw [polylogSer_def, evalAt_def]
  exact tsum_mem hs fun n ↦ by
    rw [Rat.smul_def]
    exact mul_mem (SubfieldClass.ratCast_mem s _) (pow_mem hz n)

section NormedField

variable {K : Type*} [NormedField K] [CharZero K]

variable (K) in
/-- **The radius of the polylogarithm series.** Over every normed field of characteristic zero
the series `∑_{n ≥ 1} Xⁿ / nᵏ` has radius of convergence exactly `1`. -/
@[simp]
theorem radius_map_rationalPolylogSeries (k : ℤ) :
    ((rationalPolylogSeries k).map (algebraMap ℚ K)).radius = 1 := by
  set f := (rationalPolylogSeries k).map (algebraMap ℚ K)
  obtain ⟨N, hN⟩ := NormedField.exists_norm_natCast_zpow_mem_Icc K (-k)
  have hcoeff (n : ℕ) (hn : 0 < n) : ‖coeff n f‖ = ‖(n : K) ^ (-k)‖ := by
    simp [f, hn.ne']
  refine le_antisymm ?_ (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_)
  · -- Beyond radius `1` the weighted coefficients `‖aₙ‖ rⁿ ≥ rⁿ / n ^ N` do not tend to zero.
    by_contra! h
    obtain ⟨r, hr0, h1r, hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    have hr1 : 1 < r := by simpa using h1r
    have hres := (isRestricted_iff' r f).mp (isRestricted_of_lt_radius (f := f) (r := r)
      (by rwa [Real.eNorm_of_nonneg hr0]))
    obtain ⟨n, hn, hsmall, hbig⟩ := ((eventually_gt_atTop 0).and
      ((hres.eventually_lt_const zero_lt_one).and
        ((tendsto_pow_const_div_const_pow_of_one_lt N hr1).eventually_lt_const
          zero_lt_one))).exists
    have hrn : 0 < r ^ n := pow_pos (zero_lt_one.trans hr1) n
    have hnN : 0 < (n : ℝ) ^ N := pow_pos (by exact_mod_cast hn) N
    rw [div_lt_one hrn] at hbig
    have := (hN n hn).1
    rw [← hcoeff n hn] at this
    have : r ^ n / (n : ℝ) ^ N ≤ ‖coeff n f‖ * r ^ n := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right this hrn.le
    rw [← one_lt_div hnN] at hbig
    linarith
  · -- Below radius `1` the weighted coefficients are bounded by `n ^ N rⁿ`.
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast ENNReal.coe_lt_one_iff.mp hr
    obtain ⟨B, hB⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one N
      (by rwa [abs_of_nonneg r.coe_nonneg])).bddAbove_range
    refine le_radius_of_bound (max B 0) fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f]
    · rw [hcoeff n hn]
      exact (mul_le_mul_of_nonneg_right (hN n hn).2 (by positivity)).trans
        ((hB ⟨n, rfl⟩).trans (le_max_left _ _))

/-- The image of `q_k` in `K⟦X⟧` converges on the open unit disc. -/
private theorem onOpenDisc_map_rationalPolylogSeries (k : ℤ) :
    ((rationalPolylogSeries k).map (algebraMap ℚ K)).OnOpenDisc 1 :=
  onOpenDisc_iff_ofReal_le_radius.mpr (by simp [radius_map_rationalPolylogSeries])

/-- The points of the open unit disc lie inside the radius of `q_k`. -/
private theorem eNorm_lt_radius_map_rationalPolylogSeries (k : ℤ) {z : K} (hz : ‖z‖ < 1) :
    ‖z‖ₑ < ((rationalPolylogSeries k).map (algebraMap ℚ K)).radius := by
  rwa [radius_map_rationalPolylogSeries, ← ofReal_norm, ENNReal.ofReal_lt_one]

/-- **Weight zero**: `Li_0(z) = z / (1 - z)` on the open unit disc. No completeness is needed: the
geometric series converges in every normed field. -/
@[simp]
theorem polylogSer_weight_zero {z : K} (hz : ‖z‖ < 1) : polylogSer 0 z = z / (1 - z) := by
  refine polylogSer_eq_of_hasSum ?_
  simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hz).mul_left z

section Ultrametric

variable [IsUltrametricDist K]

omit [CharZero K] in
/-- **Divergence off the open unit disc.** Over an ultrametric normed field the series
`∑ z ^ (n + 1) / (n + 1) ^ k` diverges at every `z` with `1 ≤ ‖z‖`: infinitely many of its terms
have norm at least `1`. Over `ℂ` this fails for `k ≥ 2` on the unit circle. -/
theorem not_summable_pow_div_zpow_of_one_le_norm (k : ℤ) {z : K} (hz : 1 ≤ ‖z‖) :
    ¬Summable fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℕ) : K) ^ k := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_norm_zero.comp h.tendsto_atTop_zero).eventually_lt_const zero_lt_one)
  -- A term whose denominator `(n + 1) ^ k` has norm `1` has norm at least `1`.
  have hterm (n : ℕ) (hn : ‖((n + 1 : ℕ) : K)‖ = 1) :
      1 ≤ ‖z ^ (n + 1) / ((n + 1 : ℕ) : K) ^ k‖ := by
    rw [norm_div, norm_zpow, hn, one_zpow, div_one, norm_pow]
    exact one_le_pow₀ hz
  obtain ⟨m, hNm, hm⟩ := IsUltrametricDist.exists_lt_norm_natCast_eq_one K N
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact (hterm n hm).not_gt (hN n (by omega))

/-- Over an ultrametric normed field `Li_k` takes the junk value `0` off the open unit disc. -/
@[simp]
theorem polylogSer_of_one_le_norm (k : ℤ) {z : K} (hz : 1 ≤ ‖z‖) : polylogSer k z = 0 := by
  rw [polylogSer_def, evalAt_def]
  refine tsum_eq_zero_of_not_summable fun h ↦ not_summable_pow_div_zpow_of_one_le_norm k hz ?_
  simpa only [coeff_succ_smul_pow] using (summable_nat_add_iff 1).mpr h

end Ultrametric

variable [CompleteSpace K]

/-- **The polylogarithm series on the open unit disc.** For `‖z‖ < 1`,
`Li_k(z) = ∑_{n ≥ 0} z ^ (n + 1) / (n + 1) ^ k`. -/
theorem hasSum_polylogSer (k : ℤ) {z : K} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℕ) : K) ^ k) (polylogSer k z) := by
  have h := (onOpenDisc_map_rationalPolylogSeries (K := K) k).hasSum_evalAt hz
  rw [← polylogSer_eq_evalAt_map] at h
  convert (hasSum_nat_add_iff' 1).mpr h using 1
  · ext n
    rw [← coeff_succ_smul_pow, coeff_map, smul_eq_mul, Algebra.smul_def]
  · simp

/-- On the open unit disc, `Li_k(z)` is the sum `∑' n, z ^ (n + 1) / (n + 1) ^ k`. -/
theorem polylogSer_eq_tsum (k : ℤ) {z : K} (hz : ‖z‖ < 1) :
    polylogSer k z = ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℕ) : K) ^ k :=
  (hasSum_polylogSer k hz).tsum_eq.symm

/-- Continuous ring homomorphisms commute with `Li_k` on the open unit disc. In particular every
continuous automorphism `σ` of `ℂ_[p]` satisfies `σ (Li_k(z)) = Li_k(σ z)` for `‖z‖ < 1`. -/
theorem map_polylogSer {L : Type*} [Field L] [CharZero L] [TopologicalSpace L] [T2Space L]
    (σ : K →+* L) (hσ : Continuous σ) (k : ℤ) {z : K} (hz : ‖z‖ < 1) :
    σ (polylogSer k z) = polylogSer k (σ z) := by
  rw [polylogSer_eq_evalAt_map, polylogSer_eq_evalAt_map,
    ← (onOpenDisc_map_rationalPolylogSeries k).evalAt_map σ hσ hz, map_map_rationalPolylogSeries]

end NormedField

section NontriviallyNormedField

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]

/-- On the open unit disc, `Li_k` has derivative the value of the formal derivative of `q_k`. -/
private theorem hasDerivAt_polylogSer_evalAt (k : ℤ) {z : K} (hz : ‖z‖ < 1) :
    HasDerivAt (polylogSer k)
      ((d⁄dX ((rationalPolylogSeries k).map (algebraMap ℚ K))).evalAt z) z := by
  simpa only [← polylogSer_eq_evalAt_map] using
    hasDerivAt_evalAt (eNorm_lt_radius_map_rationalPolylogSeries k hz)

/-- **The differential recursion** `z Li_{k+1}'(z) = Li_k(z)` on the open unit disc, in every
integer weight `k`: the value of the formal recursion `X q_{k+1}' = q_k`. -/
theorem mul_deriv_polylogSer_add_one (k : ℤ) {z : K} (hz : ‖z‖ < 1) :
    z * deriv (polylogSer (k + 1)) z = polylogSer k z := by
  rw [(hasDerivAt_polylogSer_evalAt (k + 1) hz).deriv]
  set f := (rationalPolylogSeries (k + 1)).map (algebraMap ℚ K) with hf
  have hX : f.radius ≤ (X : K⟦X⟧).radius := by
    rw [← Polynomial.coe_X, radius_coe]
    exact le_top
  have hmul : (X * d⁄dX f).evalAt z = z * (d⁄dX f).evalAt z := by
    rw [evalAt_mul_of_le_radius hX (radius_le_radius_derivative f)
      (eNorm_lt_radius_map_rationalPolylogSeries (k + 1) hz), evalAt_X]
  rw [← hmul, polylogSer_eq_evalAt_map, hf, derivative_map, ← map_X (algebraMap ℚ K), ← map_mul,
    X_mul_derivative_rationalPolylogSeries, add_sub_cancel_right]

/-- On the punctured open unit disc, `Li_{k+1}` has derivative `Li_k(z) / z`. -/
theorem hasDerivAt_polylogSer_add_one (k : ℤ) {z : K} (hz : ‖z‖ < 1) (hz₀ : z ≠ 0) :
    HasDerivAt (polylogSer (k + 1)) (polylogSer k z / z) z := by
  rw [← mul_deriv_polylogSer_add_one k hz, mul_div_cancel_left₀ _ hz₀]
  exact (hasDerivAt_polylogSer_evalAt (k + 1) hz).differentiableAt.hasDerivAt

/-- Every polylogarithm has derivative `1` at `0`. -/
theorem hasDerivAt_polylogSer_zero (k : ℤ) : HasDerivAt (polylogSer k) 1 (0 : K) := by
  convert hasDerivAt_polylogSer_evalAt k (z := (0 : K)) (by simp) using 1
  rw [evalAt_at_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
  simp

/-- **The power series of `Li_k`.** Over a complete nontrivially normed field of characteristic
zero, `Li_k` is given on the open unit disc about `0` by its series `∑_{n ≥ 1} zⁿ / nᵏ`. -/
theorem hasFPowerSeriesOnBall_polylogSer (k : ℤ) :
    HasFPowerSeriesOnBall (polylogSer k : K → K)
      (FormalMultilinearSeries.ofScalars K fun n ↦
        algebraMap ℚ K (coeff n (rationalPolylogSeries k))) 0 1 := by
  have h := hasFPowerSeriesOnBall_evalAt_sub ((rationalPolylogSeries k).map (algebraMap ℚ K))
    (by simp [radius_map_rationalPolylogSeries]) 0
  simp only [radius_map_rationalPolylogSeries, sub_zero, ← polylogSer_eq_evalAt_map,
    coeff_map] at h
  exact h

/-- `Li_k` is analytic on the open unit disc. -/
theorem analyticOnNhd_polylogSer (k : ℤ) : AnalyticOnNhd K (polylogSer k : K → K) (ball 0 1) := by
  simpa [← ENNReal.ofReal_one, Metric.eball_ofReal] using
    (hasFPowerSeriesOnBall_polylogSer (K := K) k).analyticOnNhd

end NontriviallyNormedField

end TauCeti
