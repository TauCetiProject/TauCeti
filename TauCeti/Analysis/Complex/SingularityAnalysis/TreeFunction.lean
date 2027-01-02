/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.OfScalars.Nonneg
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.Lagrange.Solution
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Tree functions

Let `φ(u) = ∑ cₙ uⁿ` be a power series with nonnegative real coefficients, `c₀ ≠ 0`, converging on
`[0, R_φ)`, and let `τ ∈ (0, R_φ)` solve the characteristic equation `φ(τ) = τ φ′(τ)`. This file
proves that the equation `y = z φ(y)` has an analytic solution `y(z) = ∑ aₙ zⁿ` with `aₙ ≥ 0`,
`a₀ = 0` and radius of convergence exactly `ρ = τ / φ(τ)`, that `|y(z)| < R_φ` and
`y(z) = z φ(y(z))` on the disc `|z| < ρ`, and that no other coefficient sequence with vanishing
constant term solves the equation near `0`. This is the tree function of a simple variety of trees
with degree function `φ`, the input of the square-root singularity analysis of such trees.

## Main definitions

* `TauCeti.treeKernel c`: the function `u ↦ ∑ cₙ uⁿ` on `ℂ`.

## Main results

* `TauCeti.hasSum_treeKernel`, `TauCeti.hasFPowerSeriesOnBall_treeKernel`,
  `TauCeti.treeKernel_ofReal`, `TauCeti.analyticOnNhd_treeKernel`: the series of `φ` converges on
  the disc of radius `R_φ`, where `φ` is analytic with power series `∑ cₙ uⁿ` at `0`, and `φ` is
  real on the real axis.
* `TauCeti.hasDerivAt_treeKernel`, `TauCeti.re_treeKernel_ofReal_pos`,
  `TauCeti.tsum_mul_pow_eq_of_treeKernel_eq_mul_deriv`: the derivative of `φ`, positivity of `φ`
  on `[0, R_φ)`, and the characteristic equation `φ(τ) = τ φ′(τ)` as an identity of real series.
* `TauCeti.treeFunction_exists`: existence, nonnegativity, radius of convergence and uniqueness of
  the tree function.

## Implementation notes

The coefficients are those of the formal solution `PowerSeries.lagrangeSolution` of `y = X φ(y)`;
they are nonnegative by `PowerSeries.coeff_lagrangeSolution_nonneg`, since the iterates of
`f ↦ X φ(f)` from `0` have nonnegative coefficients. Write `S_N` for the partial sum of degree `N`.
The coefficients of degree at most `N + 1` of `X φ(S_N)` are those of `y`, and all of its
coefficients are nonnegative, so `S_{N+1}(r) ≤ r φ(S_N(r))` for `r ≥ 0`. Since `ρ φ(τ) = τ` and
`φ` increases on `[0, R_φ)`, induction gives `S_N(ρ) ≤ τ`, hence convergence on the closed disc of
radius `ρ`. If the partial sums are bounded by `T < R_φ` at some `r' > |z|`, the series of `y`
converges absolutely at `z` with sum of norms at most `T`, so evaluating the formal identity
`y = X φ(y)` at `z` (`PowerSeries.hasSum_coeff_subst_smul_pow`) gives `y(z) = z φ(y(z))`.

The radius is not larger than `ρ`: by convexity of `φ` and the characteristic equation the tangent
line `u ↦ u / ρ` of `φ` at `τ` lies below `φ`, so `u ≤ ρ φ(u)` on `[0, R_φ)`, while a convergent
series at some `r > ρ` would give `y(r) = r φ(y(r)) > ρ φ(y(r))`. For uniqueness, the Taylor
series at `0` of a solution `w` of `w = z φ(w)` solves `w = X φ(w)` formally
(`TauCeti.taylorSeries_comp`), so it is `PowerSeries.lagrangeSolution` by
`PowerSeries.eq_lagrangeSolution`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Proposition IV.5, p. 278, and conditions (H1)–(H2), (35)–(36), pp. 402–403.
-/

public section

open Filter Topology Finset
open scoped ENNReal Polynomial PowerSeries

namespace TauCeti

/-- The function `φ(u) = ∑ cₙ uⁿ` with real coefficients `c`, the degree function of a simple
variety of trees. Where the series does not converge (in particular outside the closed disc of
convergence) it takes the junk value `0`. -/
noncomputable def treeKernel (c : ℕ → ℝ) (u : ℂ) : ℂ :=
  ∑' n, (c n : ℂ) * u ^ n

/-- `φ` is the sum of its series, or `0` where the series does not converge. -/
theorem treeKernel_apply (c : ℕ → ℝ) (u : ℂ) : treeKernel c u = ∑' n, (c n : ℂ) * u ^ n := (rfl)

/-- `φ` as a function is the sum of its series. -/
private theorem treeKernel_eq_tsum (c : ℕ → ℝ) : treeKernel c = fun u ↦ ∑' n, (c n : ℂ) * u ^ n :=
  funext (treeKernel_apply c)

/-- On the real axis `φ` is the real series `∑ cₙ xⁿ`. -/
theorem treeKernel_ofReal (c : ℕ → ℝ) (x : ℝ) :
    treeKernel c x = ((∑' n, c n * x ^ n : ℝ) : ℂ) := by
  simp only [treeKernel_apply, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow]

/-- On the real axis the real part of `φ` is the real series `∑ cₙ xⁿ`. -/
@[simp]
theorem re_treeKernel_ofReal (c : ℕ → ℝ) (x : ℝ) : (treeKernel c x).re = ∑' n, c n * x ^ n := by
  rw [treeKernel_ofReal, Complex.ofReal_re]

/-- `φ` is real on the real axis. -/
@[simp]
theorem im_treeKernel_ofReal (c : ℕ → ℝ) (x : ℝ) : (treeKernel c x).im = 0 := by
  rw [treeKernel_ofReal, Complex.ofReal_im]

section Kernel

variable {c : ℕ → ℝ} {Rφ : ℝ}

/-- The series of `φ` converges absolutely on the disc of radius `R_φ` as soon as it converges on
`[0, R_φ)`. -/
theorem summable_norm_treeKernel
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {u : ℂ} (hu : ‖u‖ < Rφ) :
    Summable fun n ↦ ‖(c n : ℂ) * u ^ n‖ :=
  (hsum ‖u‖ (norm_nonneg u) hu).abs.congr fun n ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]

/-- The series of `φ` sums to `φ` on the disc of radius `R_φ`. -/
theorem hasSum_treeKernel
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {u : ℂ} (hu : ‖u‖ < Rφ) :
    HasSum (fun n ↦ (c n : ℂ) * u ^ n) (treeKernel c u) := by
  rw [treeKernel_apply]
  exact (summable_norm_treeKernel hsum hu).of_norm.hasSum

/-- The series of `φ` has radius of convergence at least `R_φ`. -/
theorem ofReal_le_radius_treeKernel
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) :
    ENNReal.ofReal Rφ ≤ (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (c n : ℂ)).radius :=
  FormalMultilinearSeries.le_radius_ofScalars_of_summable _ fun _ _ hz ↦
    (summable_norm_treeKernel hsum (eNorm_lt_ofReal_iff.1 hz)).of_norm

/-- On the disc of radius `R_φ > 0`, `φ` is the sum of its power series `∑ cₙ uⁿ` at `0`. -/
theorem hasFPowerSeriesOnBall_treeKernel
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) (hR : 0 < Rφ) :
    HasFPowerSeriesOnBall (treeKernel c) (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (c n : ℂ))
      0 (ENNReal.ofReal Rφ) := by
  rw [treeKernel_eq_tsum]
  exact hasFPowerSeriesOnBall_tsum_mul_pow _ (ENNReal.ofReal_pos.2 hR)
    (ofReal_le_radius_treeKernel hsum)

/-- `φ` is analytic on the disc of radius `R_φ`. -/
theorem analyticOnNhd_treeKernel
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) :
    AnalyticOnNhd ℂ (treeKernel c) (Metric.ball 0 Rφ) := by
  intro u hu
  rw [mem_ball_zero_iff] at hu
  exact (hasFPowerSeriesOnBall_treeKernel hsum ((norm_nonneg u).trans_lt hu)).analyticAt_of_mem
    (mem_eball_zero_iff.2 (eNorm_lt_ofReal_iff.2 hu))

/-- The derivative of `φ` on the disc of radius `R_φ` is the termwise derivative
`∑ n cₙ uⁿ⁻¹`. -/
theorem hasDerivAt_treeKernel
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {u : ℂ} (hu : ‖u‖ < Rφ) :
    HasDerivAt (treeKernel c) (∑' n : ℕ, (n : ℂ) * c n * u ^ (n - 1)) u := by
  have h := hasDerivAt_tsum_mul_pow (fun n ↦ (c n : ℂ))
    ((eNorm_lt_ofReal_iff.2 hu).trans_le (ofReal_le_radius_treeKernel hsum))
  rw [treeKernel_eq_tsum]
  convert h using 1
  exact tsum_congr fun n ↦ by ring

/-- The derivative of `φ` on the disc of radius `R_φ`. -/
theorem deriv_treeKernel
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {u : ℂ} (hu : ‖u‖ < Rφ) :
    deriv (treeKernel c) u = ∑' n : ℕ, (n : ℂ) * c n * u ^ (n - 1) :=
  (hasDerivAt_treeKernel hsum hu).deriv

/-- If the coefficients are nonnegative and `c₀ ≠ 0`, then `φ` is positive on `[0, R_φ)`. -/
theorem re_treeKernel_ofReal_pos (hc : ∀ n, 0 ≤ c n) (hc0 : c 0 ≠ 0)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {x : ℝ} (hx : 0 ≤ x)
    (hxR : x < Rφ) : 0 < (treeKernel c x).re := by
  rw [re_treeKernel_ofReal]
  exact ((hc 0).lt_of_ne (Ne.symm hc0)).trans_le
    (le_tsum_mul_pow_of_nonneg hc hx (hsum x hx hxR))

/-- **The characteristic equation as real series.** If a real `τ` with `|τ| < R_φ` solves
`φ(τ) = τ φ′(τ)`, then `∑ cₙ τⁿ = ∑ n cₙ τⁿ`. -/
theorem tsum_mul_pow_eq_of_treeKernel_eq_mul_deriv
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {τ : ℝ} (hτR : |τ| < Rφ)
    (hchar : treeKernel c τ = τ * deriv (treeKernel c) τ) :
    ∑' n, c n * τ ^ n = ∑' n : ℕ, (n : ℝ) * c n * τ ^ n := by
  have hτball : ((τ : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal Rφ) := by
    rwa [mem_eball_zero_iff, eNorm_lt_ofReal_iff, Complex.norm_real, Real.norm_eq_abs]
  have h := ofReal_mul_deriv_eq_tsum (fun z hz ↦ hasSum_treeKernel hsum
    (eNorm_lt_ofReal_iff.1 (mem_eball_zero_iff.1 hz))) hτball
  rw [← hchar, treeKernel_ofReal] at h
  exact_mod_cast h

end Kernel

/-! ### The formal solution and its truncations -/

section Formal

open _root_.PowerSeries

/-- The formal solution of `y = X φ(y)`. -/
private noncomputable def treeSeries (c : ℕ → ℝ) : ℝ⟦X⟧ :=
  lagrangeSolution (PowerSeries.mk c)

/-- The truncation of `treeSeries c` of degree `N`. -/
private noncomputable def treeTrunc (c : ℕ → ℝ) (N : ℕ) : ℝ[X] :=
  trunc (N + 1) (treeSeries c)

variable {c : ℕ → ℝ}

private theorem coeff_zero_treeSeries (c : ℕ → ℝ) : coeff 0 (treeSeries c) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, treeSeries, constantCoeff_lagrangeSolution]

/-- The coefficients of the formal solution are nonnegative. -/
private theorem coeff_treeSeries_nonneg (hc : ∀ n, 0 ≤ c n) (n : ℕ) :
    0 ≤ coeff n (treeSeries c) := by
  rw [treeSeries]
  exact coeff_lagrangeSolution_nonneg n fun i _ ↦ by rw [coeff_mk]; exact hc i

private theorem coeff_treeTrunc (c : ℕ → ℝ) (N n : ℕ) :
    (treeTrunc c N).coeff n = if n < N + 1 then coeff n (treeSeries c) else 0 :=
  coeff_trunc _ _ _

private theorem coeff_treeTrunc_nonneg (hc : ∀ n, 0 ≤ c n) (N n : ℕ) :
    0 ≤ (treeTrunc c N).coeff n := by
  rw [coeff_treeTrunc]
  split_ifs
  exacts [coeff_treeSeries_nonneg hc n, le_rfl]

private theorem coeff_treeTrunc_pow_nonneg (hc : ∀ n, 0 ≤ c n) (N k m : ℕ) :
    0 ≤ ((treeTrunc c N) ^ k).coeff m := by
  have h := coeff_pow_nonneg (f := (treeTrunc c N : ℝ⟦X⟧)) k m fun i _ ↦ by
    rw [Polynomial.coeff_coe]
    exact coeff_treeTrunc_nonneg hc N i
  rwa [← Polynomial.coe_pow, Polynomial.coeff_coe] at h

/-- **The recursion for the coefficients.** For `m ≤ N`, the coefficient of `X^(m + 1)` in `y` is
that of `Xᵐ` in `φ(S_N)`, where `S_N` is the truncation of `y` of degree `N`. -/
private theorem coeff_succ_treeSeries (c : ℕ → ℝ) {N m : ℕ} (hm : m ≤ N) :
    coeff (m + 1) (treeSeries c) =
      ∑ k ∈ range (N + 1), c k * ((treeTrunc c N) ^ k).coeff m := by
  rw [treeSeries, lagrangeSolution_eq, coeff_succ_X_mul,
    coeff_subst_eq_sum_range_of_lt _ (constantCoeff_lagrangeSolution _) (Nat.lt_succ_of_le hm),
    ← treeSeries]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coeff_mk, smul_eq_mul]
  congr 1
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff m) (trunc_trunc_pow (treeSeries c) (N + 1) k)
  simp only [coeff_trunc, Nat.lt_succ_of_le hm, ite_true] at h
  rw [← h, treeTrunc, ← Polynomial.coe_pow, Polynomial.coeff_coe]

private theorem aeval_treeTrunc (c : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    Polynomial.aeval r (treeTrunc c N) = ∑ n ∈ range (N + 1), coeff n (treeSeries c) * r ^ n := by
  rw [Polynomial.aeval_eq_sum_range' (p := treeTrunc c N) (natDegree_trunc_lt _ _)]
  refine sum_congr rfl fun n hn ↦ ?_
  simp [coeff_treeTrunc, mem_range.1 hn]

/-- For `k ≤ N`, `S_N(r)ᵏ = ∑_{m < (N + 1)²} [Xᵐ] S_Nᵏ rᵐ`. -/
private theorem aeval_treeTrunc_pow (c : ℕ → ℝ) {N k : ℕ} (hk : k ≤ N) (r : ℝ) :
    Polynomial.aeval r (treeTrunc c N) ^ k =
      ∑ m ∈ range ((N + 1) ^ 2), ((treeTrunc c N) ^ k).coeff m * r ^ m := by
  have hdeg := Nat.lt_succ_iff.1 (natDegree_trunc_lt (treeSeries c) N)
  have hlt : ((treeTrunc c N) ^ k).natDegree < (N + 1) ^ 2 :=
    calc ((treeTrunc c N) ^ k).natDegree ≤ k * (treeTrunc c N).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ N * N := Nat.mul_le_mul hk hdeg
      _ < (N + 1) ^ 2 := by nlinarith
  rw [← map_pow, Polynomial.aeval_eq_sum_range' hlt]
  simp only [smul_eq_mul]

/-- `S_{N+1}(r) = r ∑_{k ≤ N} cₖ ∑_{m ≤ N} [Xᵐ] S_Nᵏ rᵐ`, by the recursion for the coefficients. -/
private theorem aeval_treeTrunc_succ (c : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    Polynomial.aeval r (treeTrunc c (N + 1)) =
      r * ∑ k ∈ range (N + 1),
        c k * ∑ m ∈ range (N + 1), ((treeTrunc c N) ^ k).coeff m * r ^ m := by
  rw [aeval_treeTrunc, sum_range_succ', coeff_zero_treeSeries, zero_mul, add_zero, mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [coeff_succ_treeSeries c (Nat.lt_succ_iff.1 (mem_range.1 hm)), sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

end Formal

/-! ### Convergence of the partial sums -/

section Analytic

open _root_.PowerSeries Polynomial

variable {c : ℕ → ℝ} {Rφ : ℝ}

private theorem aeval_treeTrunc_nonneg (hc : ∀ n, 0 ≤ c n) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ aeval r (treeTrunc c N) := by
  rw [aeval_treeTrunc]
  exact sum_nonneg fun n _ ↦ mul_nonneg (coeff_treeSeries_nonneg hc n) (pow_nonneg hr n)

private theorem aeval_treeTrunc_mono (hc : ∀ n, 0 ≤ c n) (N : ℕ) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) : aeval r (treeTrunc c N) ≤ aeval s (treeTrunc c N) := by
  rw [aeval_treeTrunc, aeval_treeTrunc]
  exact sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs n) (coeff_treeSeries_nonneg hc n)

/-- `S_{N+1}(r) ≤ r φ(S_N(r))` for `r ≥ 0` with `S_N(r) < R_φ`: the series `X φ(S_N)` has
nonnegative coefficients, and those of degree at most `N + 1` are the coefficients of
`S_{N+1}`. -/
private theorem aeval_treeTrunc_succ_le (hc : ∀ n, 0 ≤ c n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) (N : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hS : aeval r (treeTrunc c N) < Rφ) :
    aeval r (treeTrunc c (N + 1)) ≤ r * ∑' k, c k * aeval r (treeTrunc c N) ^ k := by
  have hu := aeval_treeTrunc_nonneg hc N hr
  rw [aeval_treeTrunc_succ]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ ((hsum _ hu hS).sum_le_tsum (range (N + 1))
    fun k _ ↦ mul_nonneg (hc k) (pow_nonneg hu k))) hr
  refine sum_le_sum fun k hk ↦ ?_
  rw [aeval_treeTrunc_pow c (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_subset_range.2 (by nlinarith)) fun m _ _ ↦ ?_) (hc k)
  exact mul_nonneg (coeff_treeTrunc_pow_nonneg hc N k m) (pow_nonneg hr m)

/-- Bounds on the partial sums `S_N(r)` bound the partial sums over `range N`. -/
private theorem sum_range_le_of_forall_aeval_le (hc : ∀ n, 0 ≤ c n) {r T : ℝ} (hr : 0 ≤ r)
    (hT : ∀ N, aeval r (treeTrunc c N) ≤ T) (N : ℕ) :
    ∑ n ∈ range N, PowerSeries.coeff n (treeSeries c) * r ^ n ≤ T := by
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 N.le_succ) fun n _ _ ↦
    mul_nonneg (coeff_treeSeries_nonneg hc n) (pow_nonneg hr n)).trans ?_
  rw [← aeval_treeTrunc]
  exact hT N

/-- **The functional equation from bounded partial sums.** If `S_N(r') ≤ T < R_φ` for every `N`,
then for `|z| < r'` the series `y(z) = ∑ aₙ zⁿ` converges, `|y(z)| ≤ T`, and its sum is
`z φ(y(z))`: the series converges absolutely with sum of norms at most `T`, so the formal identity
`y = X φ(y)` can be evaluated at `z`. -/
private theorem hasSum_treeSeries (hc : ∀ n, 0 ≤ c n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {r' T : ℝ}
    (hT : ∀ N, aeval r' (treeTrunc c N) ≤ T) (hTR : T < Rφ) {z : ℂ} (hz : ‖z‖ < r') :
    ‖∑' n, ((PowerSeries.coeff n (treeSeries c) : ℝ) : ℂ) * z ^ n‖ ≤ T ∧
      HasSum (fun n ↦ ((PowerSeries.coeff n (treeSeries c) : ℝ) : ℂ) * z ^ n)
        (z * treeKernel c (∑' n, ((PowerSeries.coeff n (treeSeries c) : ℝ) : ℂ) * z ^ n)) := by
  have ha := coeff_treeSeries_nonneg hc
  have hnn : ∀ n, 0 ≤ PowerSeries.coeff n (treeSeries c) * ‖z‖ ^ n := fun n ↦
    mul_nonneg (ha n) (pow_nonneg (norm_nonneg z) n)
  have hpart := sum_range_le_of_forall_aeval_le hc (norm_nonneg z)
    fun N ↦ (aeval_treeTrunc_mono hc N (norm_nonneg z) hz.le).trans (hT N)
  have hnorm : ∀ n, ‖PowerSeries.coeff n (treeSeries c) • z ^ n‖ =
      PowerSeries.coeff n (treeSeries c) * ‖z‖ ^ n := fun n ↦ by
    rw [norm_smul, norm_pow, Real.norm_of_nonneg (ha n)]
  have hg : Summable fun n ↦ ‖PowerSeries.coeff n (treeSeries c) • z ^ n‖ :=
    (summable_of_sum_range_le hnn hpart).congr fun n ↦ (hnorm n).symm
  have hsT : ∑' n, ‖PowerSeries.coeff n (treeSeries c) • z ^ n‖ ≤ T :=
    (tsum_congr hnorm).le.trans (Real.tsum_le_of_sum_range_le hnn hpart)
  refine ⟨?_, ?_⟩
  · simpa only [← Complex.real_smul] using (norm_tsum_le_tsum_norm hg).trans hsT
  -- evaluate `y = X φ(y)` at `z`
  have hS : PowerSeries.HasSubst (treeSeries c) := by
    rw [treeSeries]
    exact .lagrangeSolution _
  have hfix : PowerSeries.X * (PowerSeries.mk c).subst (treeSeries c) = treeSeries c := by
    rw [treeSeries, ← lagrangeSolution_eq]
  have hf : Summable fun k ↦ ‖PowerSeries.coeff k (PowerSeries.mk c)‖ *
      (∑' n, ‖PowerSeries.coeff n (treeSeries c) • z ^ n‖) ^ k :=
    (hsum _ (tsum_nonneg fun _ ↦ norm_nonneg _) (hsT.trans_lt hTR)).congr fun k ↦ by
      rw [PowerSeries.coeff_mk, Real.norm_of_nonneg (hc k)]
  have h := hasSum_coeff_X_mul_smul_pow (hasSum_coeff_subst_smul_pow hS hg hf).summable
  rw [evalAt_subst hS hg hf, hfix] at h
  simp only [PowerSeries.evalAt_def, PowerSeries.coeff_mk, Complex.real_smul] at h
  rwa [treeKernel_apply]

/-- **Uniqueness.** If the series `w(z) = ∑ bₙ zⁿ` converges near `0` to a solution of
`w = z φ(w)`, then the `bₙ` are the coefficients of the formal solution: the Taylor series of `w`
at `0` solves `w = X φ(w)` formally, and `PowerSeries.lagrangeSolution` is its only solution. -/
private theorem eq_coeff_treeSeries_of_eventually_hasSum
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) (hR : 0 < Rφ) {b : ℕ → ℂ}
    (hb : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ b n * z ^ n) (z * treeKernel c (∑' n, b n * z ^ n)))
    (n : ℕ) : b n = PowerSeries.coeff n (treeSeries c) := by
  set w : ℂ → ℂ := fun z ↦ ∑' n, b n * z ^ n
  have hw := hasFPowerSeriesAt_tsum_mul_pow (nhdsWithin_le_nhds (hb.mono fun _ h ↦ h.summable))
  have hTw : taylorSeries w 0 = PowerSeries.mk b := by
    ext m
    rw [hw.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]
  have hTφ : taylorSeries (treeKernel c) 0 = PowerSeries.mk fun m ↦ (c m : ℂ) := by
    ext m
    rw [(hasFPowerSeriesOnBall_treeKernel hsum hR).hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]
  have hw0 : w 0 = 0 := hb.self_of_nhds.tsum_eq.trans (zero_mul _)
  have hφ : AnalyticAt ℂ (treeKernel c) (w 0) := by
    rw [hw0]
    exact analyticOnNhd_treeKernel hsum 0 (Metric.mem_ball_self hR)
  have heq : w =ᶠ[𝓝 0] (fun z ↦ z) * (treeKernel c ∘ w) :=
    hb.mono fun z h ↦ by
      rw [Pi.mul_apply, Function.comp_apply]
      exact h.tsum_eq
  -- the Taylor series at `0` of both sides of `w = z φ(w)`
  have hformal := taylorSeries_congr heq
  rw [taylorSeries_mul (f := fun z : ℂ ↦ z) analyticAt_id (hφ.comp hw.analyticAt),
    taylorSeries_id, taylorSeries_comp hφ hw.analyticAt, hw0, map_zero, sub_zero, hTw, hTφ]
    at hformal
  have hmk : (PowerSeries.mk fun m ↦ (c m : ℂ)) =
      PowerSeries.map Complex.ofRealHom (PowerSeries.mk c) := by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      Complex.ofRealHom_eq_coe]
  have h := eq_lagrangeSolution hformal
  rw [hmk, ← map_lagrangeSolution, ← treeSeries] at h
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe] using
    congrArg (PowerSeries.coeff n) h

/-- For `r > ρ = τ / φ(τ)` the equation `v = r φ(v)` has no solution `v ∈ [0, R_φ)`: the tangent
line inequality gives `v ≤ ρ φ(v) < r φ(v)`. -/
private theorem lt_mul_tsum_of_char (hc : ∀ n, 0 ≤ c n) (hc0 : c 0 ≠ 0)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {τ : ℝ} (hτ : 0 < τ)
    (hτR : τ < Rφ) (hchar : ∑' n, c n * τ ^ n = ∑' n : ℕ, (n : ℝ) * c n * τ ^ n) {r : ℝ}
    (hr : τ / ∑' n, c n * τ ^ n < r) {v : ℝ} (hv : 0 ≤ v) (hvR : v < Rφ) :
    v < r * ∑' n, c n * v ^ n := by
  have hc0' : 0 < c 0 := (hc 0).lt_of_ne (Ne.symm hc0)
  have hφτ : 0 < ∑' n, c n * τ ^ n :=
    hc0'.trans_le (le_tsum_mul_pow_of_nonneg hc hτ.le (hsum τ hτ.le hτR))
  have htan := tangent_le_mul_tsum_mul_pow_of_nonneg hc hτ hv
    (summable_nat_mul_of_forall_lt hsum hτ.le hτR) (hsum v hv hvR)
  rw [← hchar] at htan
  have hφv : 0 < ∑' n, c n * v ^ n :=
    hc0'.trans_le (le_tsum_mul_pow_of_nonneg hc hv (hsum v hv hvR))
  have hle : v ≤ τ / (∑' n, c n * τ ^ n) * ∑' n, c n * v ^ n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hφτ]
    linarith
  exact hle.trans_lt (mul_lt_mul_of_pos_right hr hφv)

/-- **The radius is at most `ρ`.** A convergent series at some `r > ρ` would solve
`y(r) = r φ(y(r))`, which the tangent line inequality excludes. -/
private theorem radius_treeSeries_le (hc : ∀ n, 0 ≤ c n) (hc0 : c 0 ≠ 0)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {τ : ℝ} (hτ : 0 < τ)
    (hτR : τ < Rφ) (hchar : ∑' n, c n * τ ^ n = ∑' n : ℕ, (n : ℝ) * c n * τ ^ n)
    (hbound : ∀ N, aeval (τ / ∑' n, c n * τ ^ n) (treeTrunc c N) ≤ τ) :
    (FormalMultilinearSeries.ofScalars ℂ
        fun n ↦ ((PowerSeries.coeff n (treeSeries c) : ℝ) : ℂ)).radius ≤
      ENNReal.ofReal (τ / ∑' n, c n * τ ^ n) := by
  set a := fun n ↦ PowerSeries.coeff n (treeSeries c)
  set ρ := τ / ∑' n, c n * τ ^ n
  have ha := coeff_treeSeries_nonneg hc
  have hρ : 0 < ρ := div_pos hτ (by
    simpa using re_treeKernel_ofReal_pos hc hc0 hsum hτ.le hτR)
  have hnn : ∀ {x : ℝ}, 0 ≤ x → ∀ n, 0 ≤ a n * x ^ n := fun hx n ↦
    mul_nonneg (ha n) (pow_nonneg hx n)
  by_contra hlt
  obtain ⟨r₁, -, hρr₁, hr₁⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  have hρr₁' : ρ < r₁ := (ENNReal.ofReal_lt_ofReal_iff'.1 hρr₁).1
  -- the real series converges at `r₁`, and at some `r' ∈ (ρ, r₁)` its sum is below `R_φ`
  have hs₁ : Summable fun n ↦ a n * r₁ ^ n := by
    refine (FormalMultilinearSeries.summable_norm_mul_pow _ (r := r₁.toNNReal) hr₁).congr
      fun n ↦ ?_
    rw [norm_ofScalars_ofReal, abs_of_nonneg (ha n), Real.coe_toNNReal _ (hρ.trans hρr₁').le]
  obtain ⟨r', hρr', hs', hr'R⟩ := exists_gt_tsum_mul_pow_lt_of_summable (by rwa [abs_of_pos hρ]) hs₁
    ((Real.tsum_le_of_sum_range_le (hnn hρ.le)
      (sum_range_le_of_forall_aeval_le hc hρ.le hbound)).trans_lt hτR)
  have hT : ∀ N, aeval r' (treeTrunc c N) ≤ ∑' n, a n * r' ^ n := fun N ↦ by
    rw [aeval_treeTrunc]
    exact hs'.sum_le_tsum _ fun n _ ↦ hnn (hρ.le.trans hρr'.le) n
  -- at `r = (ρ + r') / 2` the sum `v = y(r)` would solve `v = r φ(v)`
  have hr0 : 0 ≤ (ρ + r') / 2 := by linarith
  obtain ⟨hYT, hY⟩ := hasSum_treeSeries hc hsum hT hr'R (z := (((ρ + r') / 2 : ℝ) : ℂ))
    (by rw [Complex.norm_real, Real.norm_of_nonneg hr0]; linarith)
  set v := ∑' n, a n * ((ρ + r') / 2) ^ n
  have hv_eq : ∑' n, ((a n : ℝ) : ℂ) * (((ρ + r') / 2 : ℝ) : ℂ) ^ n = (v : ℂ) := by
    simp only [v, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hv_eq, treeKernel_ofReal] at hY
  rw [hv_eq, Complex.norm_real] at hYT
  have hv : v = (ρ + r') / 2 * ∑' n, c n * v ^ n := by
    exact_mod_cast hY.tsum_eq.symm.trans hv_eq |>.symm
  have hv0 : 0 ≤ v := tsum_nonneg (hnn hr0)
  rw [Real.norm_of_nonneg hv0] at hYT
  exact (lt_mul_tsum_of_char hc hc0 hsum hτ hτR hchar (by linarith : ρ < (ρ + r') / 2) hv0
    (hYT.trans_lt hr'R)).ne hv

end Analytic

/-- **The tree function** (Flajolet–Sedgewick, Proposition IV.5). Let `φ(u) = ∑ cₙ uⁿ` have
nonnegative coefficients with `c₀ ≠ 0`, converge on `[0, R_φ)`, and let `τ ∈ (0, R_φ)` solve
`φ(τ) = τ φ′(τ)`. Then `y = z φ(y)` has a solution `y(z) = ∑ aₙ zⁿ` with `aₙ ≥ 0`, `a₀ = 0` and
radius of convergence exactly `ρ = τ / φ(τ)`; on the disc `|z| < ρ` it satisfies `|y(z)| < R_φ`
and `y(z) = z φ(y(z))`; and every coefficient sequence `b` with `b₀ = 0` whose series converges
near `0` to a solution of the equation is `a`. -/
theorem treeFunction_exists {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hc0 : c 0 ≠ 0) {Rφ : ℝ}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n)
    {τ : ℝ} (hτ : 0 < τ) (hτR : τ < Rφ)
    (hchar : treeKernel c τ = τ * deriv (treeKernel c) τ) :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ a 0 = 0 ∧
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (a n : ℂ)).radius =
        ENNReal.ofReal (τ / (treeKernel c τ).re) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (τ / (treeKernel c τ).re),
        ‖∑' n, (a n : ℂ) * z ^ n‖ < Rφ ∧
          ∑' n, (a n : ℂ) * z ^ n = z * treeKernel c (∑' n, (a n : ℂ) * z ^ n)) ∧
      ∀ b : ℕ → ℂ, b 0 = 0 → (∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ b n * z ^ n)
          (z * treeKernel c (∑' n, b n * z ^ n))) → ∀ n, b n = a n := by
  set a : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (treeSeries c)
  have ha := coeff_treeSeries_nonneg hc
  set φτ := ∑' n, c n * τ ^ n
  have hre : (treeKernel c τ).re = φτ := re_treeKernel_ofReal c τ
  have hφτ : 0 < φτ := hre ▸ re_treeKernel_ofReal_pos hc hc0 hsum hτ.le hτR
  rw [hre]
  have hρ : 0 < τ / φτ := div_pos hτ hφτ
  have hchar' := tsum_mul_pow_eq_of_treeKernel_eq_mul_deriv hsum (by rwa [abs_of_pos hτ]) hchar
  -- the partial sums at `ρ` stay below `τ`
  have hbound : ∀ N, Polynomial.aeval (τ / φτ) (treeTrunc c N) ≤ τ := by
    intro N
    induction N with
    | zero => simp [aeval_treeTrunc, coeff_zero_treeSeries, hτ.le]
    | succ N ih =>
      calc _ ≤ τ / φτ * ∑' k, c k * Polynomial.aeval (τ / φτ) (treeTrunc c N) ^ k :=
            aeval_treeTrunc_succ_le hc hsum N hρ.le (ih.trans_lt hτR)
        _ ≤ τ / φτ * φτ := mul_le_mul_of_nonneg_left (tsum_mul_pow_le_tsum_mul_pow_of_nonneg hc
            (aeval_treeTrunc_nonneg hc N hρ.le) ih (hsum τ hτ.le hτR)) hρ.le
        _ = τ := div_mul_cancel₀ _ hφτ.ne'
  refine ⟨a, ha, coeff_zero_treeSeries c,
    le_antisymm (radius_treeSeries_le hc hc0 hsum hτ hτR hchar' hbound) ?_, fun z hz ↦ ?_,
    fun b _ hb n ↦ ?_⟩
  · exact ofReal_le_radius_ofScalars_of_summable (summable_of_sum_range_le
      (fun n ↦ mul_nonneg (ha n) (pow_nonneg hρ.le n))
      (sum_range_le_of_forall_aeval_le hc hρ.le hbound))
  · obtain ⟨h1, h2⟩ := hasSum_treeSeries hc hsum hbound hτR (mem_ball_zero_iff.1 hz)
    exact ⟨h1.trans_lt hτR, h2.tsum_eq⟩
  · exact eq_coeff_treeSeries_of_eventually_hasSum hsum (hτ.trans hτR) hb n

end TauCeti
