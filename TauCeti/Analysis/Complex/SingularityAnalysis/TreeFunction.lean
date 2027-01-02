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
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Lagrange.Solution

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

* `TauCeti.hasSum_treeKernel`, `TauCeti.treeKernel_ofReal`, `TauCeti.analyticOnNhd_treeKernel`:
  the series of `φ` converges on the disc of radius `R_φ`, where `φ` is analytic, and is real on
  the real axis.
* `TauCeti.treeFunction_exists`: existence, nonnegativity, radius of convergence and uniqueness of
  the tree function.

## Implementation notes

The coefficients are those of the formal solution `PowerSeries.lagrangeSolution` of `y = X φ(y)`;
they are nonnegative by Lagrange inversion. Write `S_N` for the partial sum of degree `N`. The
coefficients of degree at most `N + 1` of `X φ(S_N)` are those of `y`, and all of its
coefficients are nonnegative, so `S_{N+1}(r) ≤ r φ(S_N(r))` for `r ≥ 0`. Since `ρ φ(τ) = τ` and
`φ` increases on `[0, R_φ)`, induction gives `S_N(ρ) ≤ τ`, hence convergence on the closed disc of
radius `ρ`. If the partial sums are bounded by `T < R_φ` at some `r' > |z|`, the excess of
`z φ(S_N(z))` over `S_{N+1}(z)` is at most a multiple of `(|z| / r')^(N + 1)` plus a tail of the
series of `φ(T)`, and letting `N → ∞` gives `y(z) = z φ(y(z))`.

The radius is not larger than `ρ`: by convexity of `φ` and the characteristic equation the tangent
line `u ↦ u / ρ` of `φ` at `τ` lies below `φ`, so `u ≤ ρ φ(u)` on `[0, R_φ)`, while a convergent
series at some `r > ρ` would give `y(r) = r φ(y(r)) > ρ φ(y(r))`. Uniqueness holds because `φ` is
Lipschitz near `0`, so two small solutions of `w = z φ(w)` coincide for small `z`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Proposition IV.5, p. 278, and conditions (H1)–(H2), (35)–(36), pp. 402–403.
-/

public section

open Filter Topology Finset
open scoped ENNReal Polynomial PowerSeries

namespace TauCeti

/-- The function `φ(u) = ∑ cₙ uⁿ` with real coefficients `c`, the degree function of a simple
variety of trees. Outside the disc of convergence of the series it takes the junk value `0`. -/
noncomputable def treeKernel (c : ℕ → ℝ) (u : ℂ) : ℂ :=
  ∑' n, (c n : ℂ) * u ^ n

/-- `φ` is the sum of its series, or `0` where the series does not converge. -/
theorem treeKernel_apply (c : ℕ → ℝ) (u : ℂ) : treeKernel c u = ∑' n, (c n : ℂ) * u ^ n := (rfl)

/-- On the real axis `φ` is the real series `∑ cₙ xⁿ`. -/
theorem treeKernel_ofReal (c : ℕ → ℝ) (x : ℝ) :
    treeKernel c x = ((∑' n, c n * x ^ n : ℝ) : ℂ) := by
  rw [treeKernel_apply, Complex.ofReal_tsum]
  push_cast
  rfl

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

/-- `φ` is analytic on the disc of radius `R_φ`. -/
theorem analyticOnNhd_treeKernel
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) :
    AnalyticOnNhd ℂ (treeKernel c) (Metric.ball 0 Rφ) := by
  intro u hu
  rw [mem_ball_zero_iff] at hu
  have hR : 0 < ENNReal.ofReal Rφ := ENNReal.ofReal_pos.2 ((norm_nonneg u).trans_lt hu)
  have h := hasFPowerSeriesOnBall_tsum_mul_pow (fun n ↦ (c n : ℂ)) hR
    (ofReal_le_radius_treeKernel hsum)
  exact h.analyticAt_of_mem (mem_eball_zero_iff.2 (eNorm_lt_ofReal_iff.2 hu))

/-- On `[0, R_φ)` the real series of `φ` is monotone. -/
private theorem tsum_mul_pow_le_tsum_mul_pow (hc : ∀ n, 0 ≤ c n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y < Rφ) : ∑' n, c n * x ^ n ≤ ∑' n, c n * y ^ n :=
  (hsum x hx (hxy.trans_lt hy)).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy n) (hc n))
    (hsum y (hx.trans hxy) hy)

/-- `φ(x) ≥ c₀` on `[0, R_φ)`. -/
private theorem le_tsum_mul_pow (hc : ∀ n, 0 ≤ c n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {x : ℝ} (hx : 0 ≤ x)
    (hxR : x < Rφ) : c 0 ≤ ∑' n, c n * x ^ n := by
  simpa using (hsum x hx hxR).le_tsum 0 fun n _ ↦ mul_nonneg (hc n) (pow_nonneg hx n)

/-- **The tangent line at `τ`.** If `φ(τ) = τ φ′(τ)` with `0 < τ < R_φ`, then the tangent line of
the convex function `φ` at `τ`, which is `u ↦ u φ(τ) / τ`, lies below `φ` on `[0, R_φ)`. -/
private theorem mul_le_mul_tsum_of_char (hc : ∀ n, 0 ≤ c n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {τ : ℝ} (hτ : 0 < τ)
    (hτR : τ < Rφ) (hchar : ∑' n, c n * τ ^ n = ∑' n : ℕ, (n : ℝ) * c n * τ ^ n) {u : ℝ}
    (hu : 0 ≤ u) (huR : u < Rφ) : (∑' n, c n * τ ^ n) * u ≤ τ * ∑' n, c n * u ^ n := by
  have hφτ := hsum τ hτ.le hτR
  have hψτ := summable_nat_mul_of_forall_lt hsum hτ.le hτR
  -- termwise, `τ uⁿ ≥ τⁿ⁺¹ + n τⁿ (u - τ)`, which is Bernoulli's inequality for `u / τ`
  have hterm : ∀ n : ℕ, c n * τ ^ n * τ + (n : ℝ) * c n * τ ^ n * (u - τ) ≤ τ * (c n * u ^ n) := by
    intro n
    have hB := one_add_mul_le_pow (a := u / τ - 1) (by linarith [div_nonneg hu hτ.le]) n
    rw [add_sub_cancel, div_pow] at hB
    have hτn : 0 < τ ^ n := pow_pos hτ n
    have key : τ ^ n * τ + (n : ℝ) * τ ^ n * (u - τ) ≤ τ * u ^ n := by
      have h := mul_le_mul_of_nonneg_left hB (mul_pos hτn hτ).le
      have h₁ : τ ^ n * τ * (1 + n * (u / τ - 1)) = τ ^ n * τ + (n : ℝ) * τ ^ n * (u - τ) := by
        field_simp
      have h₂ : τ ^ n * τ * (u ^ n / τ ^ n) = τ * u ^ n := by
        field_simp
      linarith
    nlinarith [hc n]
  have h := (((hφτ.mul_right τ).add (hψτ.mul_right (u - τ)))).tsum_le_tsum hterm
    ((hsum u hu huR).mul_left τ)
  rw [(hφτ.mul_right τ).tsum_add (hψτ.mul_right (u - τ)), tsum_mul_right, tsum_mul_right,
    tsum_mul_left, ← hchar] at h
  linarith

/-- The characteristic equation `φ(τ) = τ φ′(τ)` for the real series: `∑ cₙ τⁿ = ∑ n cₙ τⁿ`. -/
private theorem tsum_mul_pow_eq_of_char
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

open PowerSeries

/-- The formal solution of `y = X φ(y)`. -/
private noncomputable def treeSeries (c : ℕ → ℝ) : ℝ⟦X⟧ :=
  lagrangeSolution (PowerSeries.mk c)

/-- The truncation of `treeSeries c` of degree `N`. -/
private noncomputable def treeTrunc (c : ℕ → ℝ) (N : ℕ) : ℝ[X] :=
  trunc (N + 1) (treeSeries c)

variable {c : ℕ → ℝ}

private theorem coeff_zero_treeSeries (c : ℕ → ℝ) : coeff 0 (treeSeries c) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, treeSeries, constantCoeff_lagrangeSolution]

/-- The coefficients of the formal solution are nonnegative, by Lagrange inversion
`n [Xⁿ] y = [Xⁿ⁻¹] φⁿ`. -/
private theorem coeff_treeSeries_nonneg (hc : ∀ n, 0 ≤ c n) (n : ℕ) :
    0 ≤ coeff n (treeSeries c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_zero_treeSeries]
  have h := natCast_mul_coeff_lagrangeSolution_pow (PowerSeries.mk c) (k := 1) hn
  rw [pow_one, Nat.cast_one, one_mul] at h
  have h' : 0 ≤ (n : ℝ) * coeff n (treeSeries c) :=
    h ▸ coeff_pow_nonneg n (n - 1) fun i _ ↦ by simpa using hc i
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hn)).1 h'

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
  have hX : X ∣ treeSeries c := X_dvd_iff.2 (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_treeSeries])
  rw [treeSeries, lagrangeSolution_eq, coeff_succ_X_mul, coeff_subst' (.lagrangeSolution _),
    ← treeSeries]
  rw [finsum_eq_sum_of_support_subset _ (s := range (N + 1)) fun k hk ↦ ?_]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [coeff_mk, smul_eq_mul]
    congr 1
    have h := congrArg (fun p : ℝ[X] ↦ p.coeff m) (trunc_trunc_pow (treeSeries c) (N + 1) k)
    simp only [coeff_trunc, Nat.lt_succ_of_le hm, ite_true] at h
    rw [← h, treeTrunc, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  · rw [Function.mem_support] at hk
    rw [coe_range, Set.mem_Iio]
    by_contra hkN
    refine hk ?_
    rw [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd hX k) m (by omega), smul_zero]

variable {A : Type*} [CommRing A] [Algebra ℝ A]

private theorem aeval_treeTrunc (c : ℕ → ℝ) (N : ℕ) (z : A) :
    Polynomial.aeval z (treeTrunc c N) = ∑ n ∈ range (N + 1), coeff n (treeSeries c) • z ^ n := by
  rw [Polynomial.aeval_eq_sum_range' (p := treeTrunc c N) (natDegree_trunc_lt _ _)]
  refine sum_congr rfl fun n hn ↦ ?_
  simp [coeff_treeTrunc, mem_range.1 hn]

/-- The powers `S_Nᵏ` with `k ≤ N` have degree less than `(N + 1)²`. -/
private theorem aeval_treeTrunc_pow (c : ℕ → ℝ) {N k : ℕ} (hk : k ≤ N) (z : A) :
    Polynomial.aeval z (treeTrunc c N) ^ k =
      ∑ m ∈ range ((N + 1) ^ 2), ((treeTrunc c N) ^ k).coeff m • z ^ m := by
  rw [← map_pow, Polynomial.aeval_eq_sum_range']
  have hdeg := Nat.lt_succ_iff.1 (natDegree_trunc_lt (treeSeries c) N)
  calc ((treeTrunc c N) ^ k).natDegree ≤ k * (treeTrunc c N).natDegree :=
        Polynomial.natDegree_pow_le
    _ ≤ N * N := Nat.mul_le_mul hk hdeg
    _ < (N + 1) ^ 2 := by nlinarith

/-- `S_{N+1}(z) = z ∑_{k ≤ N} cₖ ∑_{m ≤ N} [Xᵐ] S_Nᵏ zᵐ`, by the recursion for the coefficients. -/
private theorem aeval_treeTrunc_succ (c : ℕ → ℝ) (N : ℕ) (z : A) :
    Polynomial.aeval z (treeTrunc c (N + 1)) =
      z * ∑ k ∈ range (N + 1),
        c k • ∑ m ∈ range (N + 1), ((treeTrunc c N) ^ k).coeff m • z ^ m := by
  rw [aeval_treeTrunc, sum_range_succ', coeff_zero_treeSeries, zero_smul, add_zero, mul_sum]
  simp_rw [smul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [coeff_succ_treeSeries c (Nat.lt_succ_iff.1 (mem_range.1 hm)), sum_smul]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [Algebra.smul_def, map_mul]
  ring

end Formal

/-! ### Convergence of the partial sums -/

section Analytic

open PowerSeries Polynomial

variable {c : ℕ → ℝ} {Rφ : ℝ}

private theorem aeval_treeTrunc_nonneg (hc : ∀ n, 0 ≤ c n) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ aeval r (treeTrunc c N) := by
  rw [aeval_treeTrunc]
  exact sum_nonneg fun n _ ↦ smul_nonneg (coeff_treeSeries_nonneg hc n) (pow_nonneg hr n)

private theorem aeval_treeTrunc_mono (hc : ∀ n, 0 ≤ c n) (N : ℕ) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) : aeval r (treeTrunc c N) ≤ aeval s (treeTrunc c N) := by
  rw [aeval_treeTrunc, aeval_treeTrunc]
  exact sum_le_sum fun n _ ↦
    smul_le_smul_of_nonneg_left (pow_le_pow_left₀ hr hrs n) (coeff_treeSeries_nonneg hc n)

private theorem norm_aeval_treeTrunc_le (hc : ∀ n, 0 ≤ c n) (N : ℕ) (z : ℂ) :
    ‖aeval z (treeTrunc c N)‖ ≤ aeval ‖z‖ (treeTrunc c N) := by
  rw [aeval_treeTrunc, aeval_treeTrunc]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ ↦ ?_))
  rw [norm_smul, norm_pow, Real.norm_of_nonneg (coeff_treeSeries_nonneg hc n), smul_eq_mul]

/-- `S_{N+1}(r) ≤ r φ(S_N(r))` for `r ≥ 0`: the series `X φ(S_N)` has nonnegative coefficients,
and those of degree at most `N + 1` are the coefficients of `S_{N+1}`. -/
private theorem aeval_treeTrunc_succ_le (hc : ∀ n, 0 ≤ c n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) (N : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hS : aeval r (treeTrunc c N) < Rφ) :
    aeval r (treeTrunc c (N + 1)) ≤ r * ∑' k, c k * aeval r (treeTrunc c N) ^ k := by
  have hu := aeval_treeTrunc_nonneg hc N hr
  rw [aeval_treeTrunc_succ]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ ((hsum _ hu hS).sum_le_tsum (range (N + 1))
    fun k _ ↦ mul_nonneg (hc k) (pow_nonneg hu k))) hr
  refine sum_le_sum fun k hk ↦ ?_
  rw [smul_eq_mul, aeval_treeTrunc_pow c (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_subset_range.2 (by nlinarith)) fun m _ _ ↦ ?_) (hc k)
  exact smul_nonneg (coeff_treeTrunc_pow_nonneg hc N k m) (pow_nonneg hr m)

/-- The excess of `z φ(S_N(z))` over `S_{N+1}(z)`: the terms of degree above `N` of `S_Nᵏ` for
`k ≤ N`, and the tail `k > N` of the series of `φ(S_N(z))`. -/
private theorem mul_treeKernel_sub_aeval_treeTrunc_succ
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {N : ℕ} {z : ℂ}
    (hu : ‖aeval z (treeTrunc c N)‖ < Rφ) :
    z * treeKernel c (aeval z (treeTrunc c N)) - aeval z (treeTrunc c (N + 1)) =
      z * (∑ k ∈ range (N + 1), (c k : ℂ) *
          ∑ m ∈ Ico (N + 1) ((N + 1) ^ 2), (((treeTrunc c N) ^ k).coeff m : ℂ) * z ^ m +
        ∑' k, (c (k + (N + 1)) : ℂ) * aeval z (treeTrunc c N) ^ (k + (N + 1))) := by
  have hpow : ∀ k ∈ range (N + 1), (c k : ℂ) * aeval z (treeTrunc c N) ^ k =
      (c k : ℂ) * ∑ m ∈ range (N + 1), (((treeTrunc c N) ^ k).coeff m : ℂ) * z ^ m +
        (c k : ℂ) *
          ∑ m ∈ Ico (N + 1) ((N + 1) ^ 2), (((treeTrunc c N) ^ k).coeff m : ℂ) * z ^ m := by
    intro k hk
    rw [aeval_treeTrunc_pow c (Nat.lt_succ_iff.1 (mem_range.1 hk)),
      ← sum_range_add_sum_Ico _ (by nlinarith : N + 1 ≤ (N + 1) ^ 2), mul_add]
    simp only [Complex.real_smul]
  rw [treeKernel_apply,
    ← (hasSum_treeKernel hsum hu).summable.sum_add_tsum_nat_add (N + 1),
    sum_congr rfl hpow, sum_add_distrib, aeval_treeTrunc_succ]
  simp only [Complex.real_smul]
  ring

/-- The terms of degree above `N` of `S_Nᵏ`, evaluated at `0 ≤ r < r'`, are at most
`(r / r')^(N + 1) Tᵏ` when `S_N(r') ≤ T`. -/
private theorem sum_Ico_coeff_treeTrunc_pow_le (hc : ∀ n, 0 ≤ c n) {N k : ℕ} (hk : k ≤ N)
    {r r' T : ℝ} (hr : 0 ≤ r) (hrr' : r < r') (hT : aeval r' (treeTrunc c N) ≤ T) :
    ∑ m ∈ Ico (N + 1) ((N + 1) ^ 2), ((treeTrunc c N) ^ k).coeff m * r ^ m ≤
      (r / r') ^ (N + 1) * T ^ k := by
  have hr' : 0 < r' := hr.trans_lt hrr'
  have hq := coeff_treeTrunc_pow_nonneg hc N k
  have hρ : 0 ≤ (r / r') ^ (N + 1) := by positivity
  calc ∑ m ∈ Ico (N + 1) ((N + 1) ^ 2), ((treeTrunc c N) ^ k).coeff m * r ^ m
      ≤ ∑ m ∈ Ico (N + 1) ((N + 1) ^ 2),
          (r / r') ^ (N + 1) * (((treeTrunc c N) ^ k).coeff m * r' ^ m) := by
        refine sum_le_sum fun m hm ↦ ?_
        have hpow : r ^ m ≤ (r / r') ^ (N + 1) * r' ^ m := by
          calc r ^ m = (r / r') ^ m * r' ^ m := by
                rw [div_pow, div_mul_cancel₀ _ (pow_pos hr' m).ne']
            _ ≤ (r / r') ^ (N + 1) * r' ^ m :=
                mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
                  ((div_le_one hr').2 hrr'.le) (mem_Ico.1 hm).1) (pow_nonneg hr'.le m)
        calc ((treeTrunc c N) ^ k).coeff m * r ^ m
            ≤ ((treeTrunc c N) ^ k).coeff m * ((r / r') ^ (N + 1) * r' ^ m) :=
              mul_le_mul_of_nonneg_left hpow (hq m)
          _ = _ := by ring
    _ = (r / r') ^ (N + 1) *
          ∑ m ∈ Ico (N + 1) ((N + 1) ^ 2), ((treeTrunc c N) ^ k).coeff m * r' ^ m :=
        (mul_sum _ _ _).symm
    _ ≤ (r / r') ^ (N + 1) * aeval r' (treeTrunc c N) ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ hρ
        rw [aeval_treeTrunc_pow c hk]
        simp only [smul_eq_mul]
        exact sum_le_sum_of_subset_of_nonneg
          (by rw [range_eq_Ico]; exact Ico_subset_Ico_left (Nat.zero_le _))
          fun m _ _ ↦ mul_nonneg (hq m) (pow_nonneg hr'.le m)
    _ ≤ (r / r') ^ (N + 1) * T ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (aeval_treeTrunc_nonneg hc N hr'.le) hT k) hρ

/-- **The key estimate.** If `|z| < r'` and `S_N(r') ≤ T < R_φ`, then the excess of
`z φ(S_N(z))` over `S_{N+1}(z)` is at most `|z| ((|z| / r')^(N + 1) φ(T) + ∑_{k > N} cₖ Tᵏ)`. -/
private theorem norm_mul_treeKernel_sub_le (hc : ∀ n, 0 ≤ c n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {N : ℕ} {z : ℂ} {r' T : ℝ}
    (hzr : ‖z‖ < r') (hT : aeval r' (treeTrunc c N) ≤ T) (hTR : T < Rφ) :
    ‖z * treeKernel c (aeval z (treeTrunc c N)) - aeval z (treeTrunc c (N + 1))‖ ≤
      ‖z‖ * ((‖z‖ / r') ^ (N + 1) * ∑' k, c k * T ^ k +
        ∑' k, c (k + (N + 1)) * T ^ (k + (N + 1))) := by
  have hr := norm_nonneg z
  have hr' : 0 < r' := hr.trans_lt hzr
  have hT0 : 0 ≤ T := (aeval_treeTrunc_nonneg hc N hr'.le).trans hT
  have hu : ‖aeval z (treeTrunc c N)‖ ≤ T :=
    (norm_aeval_treeTrunc_le hc N z).trans ((aeval_treeTrunc_mono hc N hr hzr.le).trans hT)
  rw [mul_treeKernel_sub_aeval_treeTrunc_succ hsum (hu.trans_lt hTR), norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hr
  · -- the terms of degree above `N`
    calc _ ≤ ∑ k ∈ range (N + 1), c k *
          ∑ m ∈ Ico (N + 1) ((N + 1) ^ 2), ((treeTrunc c N) ^ k).coeff m * ‖z‖ ^ m := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc k)]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (le_of_eq (sum_congr rfl fun m _ ↦ ?_))) (hc k)
          rw [norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (coeff_treeTrunc_pow_nonneg hc N k m)]
      _ ≤ ∑ k ∈ range (N + 1), (‖z‖ / r') ^ (N + 1) * (c k * T ^ k) := by
          refine sum_le_sum fun k hk ↦ ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (sum_Ico_coeff_treeTrunc_pow_le hc
            (Nat.lt_succ_iff.1 (mem_range.1 hk)) hr hzr hT) (hc k)
      _ ≤ (‖z‖ / r') ^ (N + 1) * ∑' k, c k * T ^ k := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left ((hsum T hT0 hTR).sum_le_tsum _
            fun k _ ↦ mul_nonneg (hc k) (pow_nonneg hT0 k)) (by positivity)
  · -- the tail of the series of `φ`
    have hs := (summable_norm_treeKernel hsum (hu.trans_lt hTR)).comp_injective
      (add_left_injective (N + 1))
    refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k ↦ ?_)
      ((hsum T hT0 hTR).comp_injective (add_left_injective (N + 1))))
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (hc _)

/-- Bounds on the partial sums `S_N(r)` bound the partial sums over `range N`. -/
private theorem sum_range_le_of_forall_aeval_le (hc : ∀ n, 0 ≤ c n) {r T : ℝ} (hr : 0 ≤ r)
    (hT : ∀ N, aeval r (treeTrunc c N) ≤ T) (N : ℕ) :
    ∑ n ∈ range N, PowerSeries.coeff n (treeSeries c) * r ^ n ≤ T := by
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 N.le_succ) fun n _ _ ↦
    mul_nonneg (coeff_treeSeries_nonneg hc n) (pow_nonneg hr n)).trans ?_
  have h := hT N
  rwa [aeval_treeTrunc] at h

/-- **The functional equation from bounded partial sums.** If `S_N(r') ≤ T < R_φ` for every `N`,
then for `|z| < r'` the series `y(z) = ∑ aₙ zⁿ` converges, `|y(z)| ≤ T`, and its sum is
`z φ(y(z))`. -/
private theorem hasSum_treeSeries (hc : ∀ n, 0 ≤ c n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {r' T : ℝ}
    (hT : ∀ N, aeval r' (treeTrunc c N) ≤ T) (hTR : T < Rφ) {z : ℂ} (hz : ‖z‖ < r') :
    ‖∑' n, ((PowerSeries.coeff n (treeSeries c) : ℝ) : ℂ) * z ^ n‖ ≤ T ∧
      HasSum (fun n ↦ ((PowerSeries.coeff n (treeSeries c) : ℝ) : ℂ) * z ^ n)
        (z * treeKernel c (∑' n, ((PowerSeries.coeff n (treeSeries c) : ℝ) : ℂ) * z ^ n)) := by
  set a := fun n ↦ PowerSeries.coeff n (treeSeries c)
  have ha := coeff_treeSeries_nonneg hc
  have hnn : ∀ n, 0 ≤ a n * ‖z‖ ^ n := fun n ↦ mul_nonneg (ha n) (pow_nonneg (norm_nonneg z) n)
  have hpart := sum_range_le_of_forall_aeval_le hc (norm_nonneg z)
    fun N ↦ (aeval_treeTrunc_mono hc N (norm_nonneg z) hz.le).trans (hT N)
  have hnorm : ∀ n, ‖(a n : ℂ) * z ^ n‖ = a n * ‖z‖ ^ n := fun n ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha n)]
  have hsz : Summable fun n ↦ ‖(a n : ℂ) * z ^ n‖ :=
    (summable_of_sum_range_le hnn hpart).congr fun n ↦ (hnorm n).symm
  set Y := ∑' n, (a n : ℂ) * z ^ n
  have hY : ‖Y‖ ≤ T := (norm_tsum_le_tsum_norm hsz).trans
    ((tsum_congr hnorm).le.trans (Real.tsum_le_of_sum_range_le hnn hpart))
  refine ⟨hY, ?_⟩
  -- the partial sums `S_N(z)` converge to `y(z)`, and `φ` is continuous at `y(z)`
  have hS : Tendsto (fun N ↦ aeval z (treeTrunc c N)) atTop (𝓝 Y) := by
    have h := hsz.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun N ↦ ?_
    simp only [Function.comp_apply, aeval_treeTrunc, Complex.real_smul, a]
  have hφ : ContinuousAt (treeKernel c) Y :=
    (analyticOnNhd_treeKernel hsum Y (mem_ball_zero_iff.2 (hY.trans_lt hTR))).continuousAt
  have hlim : Tendsto (fun N ↦ z * treeKernel c (aeval z (treeTrunc c N)) -
      aeval z (treeTrunc c (N + 1))) atTop (𝓝 (z * treeKernel c Y - Y)) :=
    ((hφ.tendsto.comp hS).const_mul z).sub (hS.comp (tendsto_add_atTop_nat 1))
  -- the excess tends to `0` by the key estimate
  have hbound : Tendsto (fun N : ℕ ↦ ‖z‖ * ((‖z‖ / r') ^ (N + 1) * ∑' k, c k * T ^ k +
      ∑' k, c (k + (N + 1)) * T ^ (k + (N + 1)))) atTop (𝓝 0) := by
    have hr' : 0 < r' := (norm_nonneg z).trans_lt hz
    have h1 : Tendsto (fun N : ℕ ↦ (‖z‖ / r') ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hr').2 hz)).comp
        (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_sum_nat_add fun k ↦ c k * T ^ k).comp (tendsto_add_atTop_nat 1)
    simpa using ((h1.mul_const (∑' k, c k * T ^ k)).add h2).const_mul ‖z‖
  have hzero := squeeze_zero_norm (fun N ↦ norm_mul_treeKernel_sub_le hc hsum hz (hT N) hTR)
    hbound
  rw [sub_eq_zero.1 (tendsto_nhds_unique hlim hzero)]
  exact hsz.of_norm.hasSum

/-- **Uniqueness near `0`.** Two coefficient sequences with vanishing constant term whose series
converge near `0` to solutions of `w = z φ(w)` coincide, because `φ` is Lipschitz near `0`. -/
private theorem eq_of_eventually_hasSum_mul_treeKernel
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) (hR : 0 < Rφ)
    {a b : ℕ → ℂ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ a n * z ^ n) (z * treeKernel c (∑' n, a n * z ^ n)))
    (hb : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ b n * z ^ n) (z * treeKernel c (∑' n, b n * z ^ n))) :
    a = b := by
  -- both sums are continuous at `0`, where they vanish
  have hcont : ∀ d : ℕ → ℂ, (∀ᶠ z in 𝓝 (0 : ℂ), Summable fun n ↦ d n * z ^ n) → d 0 = 0 →
      ∀ s ∈ 𝓝 (0 : ℂ), ∀ᶠ z in 𝓝 (0 : ℂ), ∑' n, d n * z ^ n ∈ s := by
    intro d hd hd0 s hs
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hd
    have h0 : ∑' n, d n * (0 : ℂ) ^ n = 0 := by
      rw [tsum_eq_single 0 fun n hn ↦ by simp [hn], pow_zero, mul_one, hd0]
    have hd' := continuousAt_tsum_mul_pow_zero hε d fun q _ hq ↦ hball (by simpa using hq)
    simp only [ContinuousAt, h0] at hd'
    exact hd'.eventually_mem hs
  obtain ⟨K, s, hs, hK⟩ := (analyticOnNhd_treeKernel hsum 0
    (Metric.mem_ball_self hR)).hasStrictFDerivAt.exists_lipschitzOnWith
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ * K < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 1 / (K + 1))]
      with z hz
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hz
    nlinarith [norm_nonneg z]
  have hAB : ∀ᶠ z in 𝓝 (0 : ℂ), ∑' n, a n * z ^ n = ∑' n, b n * z ^ n := by
    filter_upwards [ha, hb, hcont a (ha.mono fun _ h ↦ h.summable) ha0 s hs,
      hcont b (hb.mono fun _ h ↦ h.summable) hb0 s hs, hsmall] with z hza hzb hzA hzB hz
    set A := ∑' n, a n * z ^ n
    set B := ∑' n, b n * z ^ n
    have hlip := hK.dist_le_mul A hzA B hzB
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hle : ‖A - B‖ ≤ ‖z‖ * K * ‖A - B‖ := by
      calc ‖A - B‖ = ‖z‖ * ‖treeKernel c A - treeKernel c B‖ := by
            rw [← norm_mul, mul_sub, ← hza.tsum_eq, ← hzb.tsum_eq]
        _ ≤ ‖z‖ * (K * ‖A - B‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg z)
        _ = ‖z‖ * K * ‖A - B‖ := by ring
    have h0 : ‖A - B‖ = 0 := by nlinarith [norm_nonneg (A - B)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  refine FormalMultilinearSeries.ofScalars_coeff_eq_of_hasSum_nhdsNE
    (f := fun z ↦ ∑' n, a n * z ^ n) (nhdsWithin_le_nhds (ha.mono fun _ h ↦ h.summable.hasSum))
    (nhdsWithin_le_nhds ((hb.and hAB).mono fun z h ↦ ?_))
  rw [h.2]
  exact h.1.summable.hasSum

/-- For `r > ρ = τ / φ(τ)` the equation `v = r φ(v)` has no solution `v ∈ [0, R_φ)`: the tangent
line inequality gives `v ≤ ρ φ(v) < r φ(v)`. -/
private theorem lt_mul_tsum_of_char (hc : ∀ n, 0 ≤ c n) (hc0 : c 0 ≠ 0)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n) {τ : ℝ} (hτ : 0 < τ)
    (hτR : τ < Rφ) (hchar : ∑' n, c n * τ ^ n = ∑' n : ℕ, (n : ℝ) * c n * τ ^ n) {r : ℝ}
    (hr : τ / ∑' n, c n * τ ^ n < r) {v : ℝ} (hv : 0 ≤ v) (hvR : v < Rφ) :
    v < r * ∑' n, c n * v ^ n := by
  have hc0' : 0 < c 0 := lt_of_le_of_ne (hc 0) (Ne.symm hc0)
  have hφτ : 0 < ∑' n, c n * τ ^ n := hc0'.trans_le (le_tsum_mul_pow hc hsum hτ.le hτR)
  have htan := mul_le_mul_tsum_of_char hc hsum hτ hτR hchar hv hvR
  have hφv : 0 < ∑' n, c n * v ^ n := hc0'.trans_le (le_tsum_mul_pow hc hsum hv hvR)
  have hle : v ≤ τ / (∑' n, c n * τ ^ n) * ∑' n, c n * v ^ n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hφτ]
    linarith
  exact hle.trans_lt (mul_lt_mul_of_pos_right hr hφv)

/-- If `∑ aₙ xⁿ` with `aₙ ≥ 0` converges at `r₁ > ρ` and its sum at `ρ` is below `R_φ`, then it
converges at some `r' ∈ (ρ, r₁)` with sum below `R_φ`, by continuity of the sum at `ρ`. -/
private theorem exists_gt_tsum_lt {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {ρ r₁ : ℝ} (hρ : 0 ≤ ρ)
    (hρr₁ : ρ < r₁) (hs₁ : Summable fun n ↦ a n * r₁ ^ n) (hρR : ∑' n, a n * ρ ^ n < Rφ) :
    ∃ r', ρ < r' ∧ Summable (fun n ↦ a n * r' ^ n) ∧ ∑' n, a n * r' ^ n < Rφ := by
  have hr₁0 : 0 < r₁ := hρ.trans_lt hρr₁
  have hcont : ContinuousAt (fun x : ℝ ↦ ∑' n, a n * x ^ n) ρ := by
    have hrad := FormalMultilinearSeries.le_radius_ofScalars_of_summable_at hs₁
    have hp := hasFPowerSeriesOnBall_tsum_mul_pow a (by simpa using hr₁0.ne') hrad
    refine hp.continuousOn.continuousAt (Metric.isOpen_eball.mem_nhds ?_)
    rw [mem_eball_zero_iff, eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      coe_nnNorm, coe_nnNorm, Real.norm_of_nonneg hρ, Real.norm_of_nonneg hr₁0.le]
    exact hρr₁
  obtain ⟨u, hρu, hu⟩ := exists_Ico_subset_of_mem_nhds
    ((eventually_lt_nhds hρr₁).and (hcont.eventually (gt_mem_nhds hρR))) ⟨r₁, hρr₁⟩
  obtain ⟨hr'₁, hr'R⟩ : (ρ + u) / 2 < r₁ ∧ ∑' n, a n * ((ρ + u) / 2) ^ n < Rφ :=
    hu ⟨by linarith, by linarith⟩
  have hr'0 : 0 ≤ (ρ + u) / 2 := by linarith
  refine ⟨(ρ + u) / 2, by linarith, ?_, hr'R⟩
  exact hs₁.of_nonneg_of_le (fun n ↦ mul_nonneg (ha n) (pow_nonneg hr'0 n)) fun n ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr'0 hr'₁.le n) (ha n)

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
  have hρ : 0 < ρ := div_pos hτ ((lt_of_le_of_ne (hc 0) (Ne.symm hc0)).trans_le
    (le_tsum_mul_pow hc hsum hτ.le hτR))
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
  obtain ⟨r', hρr', hs', hr'R⟩ := exists_gt_tsum_lt ha hρ.le hρr₁' hs₁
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
    rw [Complex.ofReal_tsum]
    push_cast
    rfl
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
  have hre : (treeKernel c τ).re = φτ := by rw [treeKernel_ofReal, Complex.ofReal_re]
  have hφτ : 0 < φτ :=
    (lt_of_le_of_ne (hc 0) (Ne.symm hc0)).trans_le (le_tsum_mul_pow hc hsum hτ.le hτR)
  rw [hre]
  have hρ : 0 < τ / φτ := div_pos hτ hφτ
  have hchar' := tsum_mul_pow_eq_of_char hsum (by rwa [abs_of_pos hτ]) hchar
  -- the partial sums at `ρ` stay below `τ`
  have hbound : ∀ N, Polynomial.aeval (τ / φτ) (treeTrunc c N) ≤ τ := by
    intro N
    induction N with
    | zero => simp [aeval_treeTrunc, coeff_zero_treeSeries, hτ.le]
    | succ N ih =>
      calc _ ≤ τ / φτ * ∑' k, c k * Polynomial.aeval (τ / φτ) (treeTrunc c N) ^ k :=
            aeval_treeTrunc_succ_le hc hsum N hρ.le (ih.trans_lt hτR)
        _ ≤ τ / φτ * φτ := mul_le_mul_of_nonneg_left (tsum_mul_pow_le_tsum_mul_pow hc hsum
            (aeval_treeTrunc_nonneg hc N hρ.le) ih hτR) hρ.le
        _ = τ := div_mul_cancel₀ _ hφτ.ne'
  refine ⟨a, ha, coeff_zero_treeSeries c,
    le_antisymm (radius_treeSeries_le hc hc0 hsum hτ hτR hchar' hbound) ?_, fun z hz ↦ ?_,
    fun b hb0 hb n ↦ ?_⟩
  · exact ofReal_le_radius_ofScalars_of_summable (summable_of_sum_range_le
      (fun n ↦ mul_nonneg (ha n) (pow_nonneg hρ.le n))
      (sum_range_le_of_forall_aeval_le hc hρ.le hbound))
  · obtain ⟨h1, h2⟩ := hasSum_treeSeries hc hsum hbound hτR (mem_ball_zero_iff.1 hz)
    exact ⟨h1.trans_lt hτR, h2.tsum_eq⟩
  · have hab := eq_of_eventually_hasSum_mul_treeKernel hsum (hτ.trans hτR)
      (a := fun n ↦ (a n : ℂ)) (by simp [a, coeff_zero_treeSeries]) hb0
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hρ) fun z hz ↦
        (hasSum_treeSeries hc hsum hbound hτR (mem_ball_zero_iff.1 hz)).2) hb
    exact (congrFun hab n).symm

end TauCeti
