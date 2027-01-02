/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Lagrange.Solution
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.RingTheory.PowerSeries.Nonneg
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Tree functions

Let `φ(u) = ∑ cₙ uⁿ` have coefficients `cₙ ≥ 0` with `c₀ ≠ 0`, and let it converge for
`0 ≤ u < R`. The generating function `y` of the trees in which a node with `n` children has weight
`cₙ` is the solution of `y = z φ(y)`. If `τ ∈ (0, R)` satisfies the characteristic equation
`φ(τ) = τ φ′(τ)`, then `y` is a power series in `z` with nonnegative coefficients, its radius of
convergence is exactly `ρ = τ / φ(τ)`, and `|y(z)| ≤ τ` for `|z| ≤ ρ`.

The coefficients of `y` are those of the formal solution `PowerSeries.lagrangeSolution φ`. Bounding
the partial sums of `y(ρ)` by `τ`, one degree at a time, gives convergence on `|z| ≤ ρ`. If the
series converged beyond `ρ`, there would be `x > ρ` with `0 < y(x) < R` and `y(x) = x φ(y(x))`. But
the characteristic equation says that the tangent to `φ` at `τ` passes through the origin, so
`φ(u) ≥ u / ρ` wherever `φ` converges, and `y(x) ≥ (x / ρ) y(x) > y(x)`. This argument uses neither
Pringsheim's theorem nor a local inverse of `u / φ(u)`.

## Main definitions

* `TauCeti.treeKernel c`: the function `φ(u) = ∑ cₙ uⁿ` of a complex variable `u`.

## Main results

* `PowerSeries.hasSum_coeff_lagrangeSolution_smul_pow`: the formal solution of `f = X φ(f)` solves
  the equation at every point where the series involved converge absolutely.
* `PowerSeries.sum_range_coeff_lagrangeSolution_mul_pow_le`,
  `PowerSeries.summable_coeff_lagrangeSolution_mul_pow`: if `φ` has nonnegative coefficients and
  `ρ φ(τ) ≤ τ`, the partial sums of the solution at `ρ` are at most `τ`, so it converges there.
* `TauCeti.eq_coeff_lagrangeSolution_of_hasSum`: a convergent power series that solves `y = z φ(y)`
  near `0` has the coefficients of the formal solution, for any real coefficients `cₙ`.
* `TauCeti.le_div_re_treeKernel_of_eq_mul`: if `y = x φ(y)` with `y > 0`, then `x ≤ τ / φ(τ)`.
* `TauCeti.hasSum_coeff_lagrangeSolution_mul_pow_and_norm_tsum_le`: convergence, the equation and
  the bound `|y(z)| ≤ τ` on the closed disc `|z| ≤ ρ`.
* `TauCeti.radius_ofScalars_lagrangeSolution`: the radius of convergence is `τ / φ(τ)`.
* `TauCeti.treeFunction_exists`: existence, nonnegativity, radius of convergence and uniqueness.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Proposition IV.5, p. 278, and Section VI.7, pp. 402–403.
-/

public section

open Filter FormalMultilinearSeries PowerSeries
open scoped Topology ENNReal

namespace PowerSeries

/-- **The equation `y = z φ(y)` at a point.** Let `f` be the formal solution of `f = X φ(f)`. If the
terms of `f` at `b` are absolutely summable, and `φ` converges absolutely at the sum of their norms,
then the terms of `f` at `b` sum to `b φ(f(b))`; that is, `f(b) = b φ(f(b))`. -/
theorem hasSum_coeff_lagrangeSolution_smul_pow {R A : Type*} [NormedCommRing R] [NormedCommRing A]
    [CompleteSpace A] [Algebra R A] [IsBoundedSMul R A] {φ : R⟦X⟧} {b : A}
    (hb : Summable fun n ↦ ‖coeff n (lagrangeSolution φ) • b ^ n‖)
    (hφ : Summable fun k ↦
      ‖coeff k φ‖ * (∑' n, ‖coeff n (lagrangeSolution φ) • b ^ n‖) ^ k) :
    HasSum (fun n ↦ coeff n (lagrangeSolution φ) • b ^ n)
      (b * φ.evalAt ((lagrangeSolution φ).evalAt b)) := by
  have h := hasSum_coeff_subst_smul_pow (.lagrangeSolution φ) hb hφ
  have h1 := hasSum_coeff_X_mul_smul_pow h.summable
  rwa [← lagrangeSolution_eq, evalAt_def (φ.subst _), h.tsum_eq] at h1

/-- One step of the majorant argument: if `q` has nonnegative coefficients and sums to `S ≤ τ` at
`ρ`, and `ρ φ(τ) ≤ τ`, then the partial sums of `X φ(q)` at `ρ` are at most `τ`. -/
private theorem sum_range_coeff_X_mul_subst_mul_pow_le {φ q : ℝ⟦X⟧} (hφ : ∀ n, 0 ≤ coeff n φ)
    (hq : ∀ n, 0 ≤ coeff n q) (hqs : HasSubst q) {ρ τ S : ℝ} (hρ : 0 ≤ ρ)
    (hS : HasSum (fun n ↦ coeff n q • ρ ^ n) S) (hSτ : S ≤ τ)
    (hs : Summable fun n ↦ coeff n φ * τ ^ n) (h : ρ * ∑' n, coeff n φ * τ ^ n ≤ τ) (N : ℕ) :
    ∑ n ∈ Finset.range N, coeff n (X * φ.subst q) * ρ ^ n ≤ τ := by
  have hqn (n : ℕ) : ‖coeff n q • ρ ^ n‖ = coeff n q • ρ ^ n :=
    Real.norm_of_nonneg (mul_nonneg (hq n) (pow_nonneg hρ n))
  have hS0 : 0 ≤ S := hS.nonneg fun n ↦ mul_nonneg (hq n) (pow_nonneg hρ n)
  have hle (k : ℕ) : coeff k φ * S ^ k ≤ coeff k φ * τ ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hSτ k) (hφ k)
  have hφS : Summable fun k ↦ coeff k φ * S ^ k :=
    hs.of_nonneg_of_le (fun k ↦ mul_nonneg (hφ k) (pow_nonneg hS0 k)) hle
  have h1 := hasSum_coeff_subst_smul_pow (f := φ) (b := ρ) hqs
    (by simpa only [hqn] using hS.summable)
    (by simpa only [hqn, hS.tsum_eq, Real.norm_of_nonneg (hφ _)] using hφS)
  have h2 := hasSum_coeff_X_mul_smul_pow h1.summable
  rw [evalAt_def (φ.subst q), h1.tsum_eq, evalAt_def q, hS.tsum_eq, evalAt_def] at h2
  have h0 (n : ℕ) : 0 ≤ coeff n (X * φ.subst q) := by
    cases n with
    | zero => simp
    | succ n => simpa only [coeff_succ_X_mul] using coeff_subst_nonneg hqs hφ n fun i _ ↦ hq i
  calc ∑ n ∈ Finset.range N, coeff n (X * φ.subst q) * ρ ^ n
      ≤ ρ * ∑' k, coeff k φ * S ^ k := by
        simpa only [smul_eq_mul] using
          sum_le_hasSum _ (fun n _ ↦ mul_nonneg (h0 n) (pow_nonneg hρ n)) h2
    _ ≤ ρ * ∑' k, coeff k φ * τ ^ k :=
        mul_le_mul_of_nonneg_left (hφS.tsum_le_tsum hle hs) hρ
    _ ≤ τ := h

section Majorant

variable {φ : ℝ⟦X⟧} {ρ τ : ℝ}

/-- **The majorant argument.** Let `φ` have nonnegative coefficients and converge at `τ ≥ 0`. If
`ρ ≥ 0` and `ρ φ(τ) ≤ τ`, then the partial sums at `ρ` of the solution of `f = X φ(f)` are at most
`τ`. -/
theorem sum_range_coeff_lagrangeSolution_mul_pow_le (hφ : ∀ n, 0 ≤ coeff n φ)
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hs : Summable fun n ↦ coeff n φ * τ ^ n)
    (h : ρ * ∑' n, coeff n φ * τ ^ n ≤ τ) (N : ℕ) :
    ∑ n ∈ Finset.range N, coeff n (lagrangeSolution φ) * ρ ^ n ≤ τ := by
  induction N with
  | zero => simpa using hτ
  | succ N ih =>
    -- `q` is the solution truncated below degree `N`, and `X φ(q)` agrees with it through `N`
    set q : ℝ⟦X⟧ := ↑(trunc N (lagrangeSolution φ)) with hq
    have hqc (n : ℕ) : coeff n q = if n < N then coeff n (lagrangeSolution φ) else 0 := by
      rw [hq, Polynomial.coeff_coe, coeff_trunc]
    have hq0 (n : ℕ) : 0 ≤ coeff n q := by
      rw [hqc]
      split_ifs
      exacts [coeff_lagrangeSolution_nonneg n fun i _ ↦ hφ i, le_rfl]
    have hqS : HasSum (fun n ↦ coeff n q • ρ ^ n)
        (∑ n ∈ Finset.range N, coeff n (lagrangeSolution φ) * ρ ^ n) := by
      have hsum : ∑ n ∈ Finset.range N, coeff n (lagrangeSolution φ) * ρ ^ n =
          ∑ n ∈ Finset.range N, coeff n q • ρ ^ n :=
        Finset.sum_congr rfl fun n hn ↦ by simp [hqc, Finset.mem_range.1 hn]
      rw [hsum]
      exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [hqc, Finset.mem_range.not.1 hn]
    have hqs : HasSubst q := .of_constantCoeff_zero' <| by
      rw [← coeff_zero_eq_constantCoeff_apply, hqc]
      simp
    rw [Finset.sum_congr rfl fun n hn ↦ by
      rw [coeff_lagrangeSolution_eq_coeff_X_mul_subst_trunc φ (Finset.mem_range_succ_iff.1 hn)]]
    exact sum_range_coeff_X_mul_subst_mul_pow_le hφ hq0 hqs hρ hqS ih hs h (N + 1)

/-- Let `φ` have nonnegative coefficients and converge at `τ ≥ 0`. If `ρ ≥ 0` and `ρ φ(τ) ≤ τ`,
then the solution of `f = X φ(f)` converges at `ρ`. -/
theorem summable_coeff_lagrangeSolution_mul_pow (hφ : ∀ n, 0 ≤ coeff n φ)
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hs : Summable fun n ↦ coeff n φ * τ ^ n)
    (h : ρ * ∑' n, coeff n φ * τ ^ n ≤ τ) :
    Summable fun n ↦ coeff n (lagrangeSolution φ) * ρ ^ n :=
  summable_of_sum_range_le
    (fun n ↦ mul_nonneg (coeff_lagrangeSolution_nonneg n fun i _ ↦ hφ i) (pow_nonneg hρ n))
    (sum_range_coeff_lagrangeSolution_mul_pow_le hφ hρ hτ hs h)

end Majorant

end PowerSeries

namespace TauCeti

variable {c : ℕ → ℝ}

/-- The function `φ(u) = ∑ cₙ uⁿ` of a variety of trees, for real coefficients `cₙ` and a complex
variable `u`. It takes the junk value `0` where the series does not converge. -/
noncomputable def treeKernel (c : ℕ → ℝ) (u : ℂ) : ℂ :=
  ∑' n, (c n : ℂ) * u ^ n

/-- The value `φ(u)` is the infinite sum `∑ cₙ uⁿ`. -/
theorem treeKernel_def (c : ℕ → ℝ) (u : ℂ) : treeKernel c u = ∑' n, (c n : ℂ) * u ^ n :=
  (rfl)

/-- The value at `0` is `c₀`. -/
@[simp]
theorem treeKernel_apply_zero (c : ℕ → ℝ) : treeKernel c 0 = c 0 := by
  rw [treeKernel_def, tsum_eq_single 0 fun n hn ↦ by simp [hn]]
  simp

/-- On the real axis the values are real. -/
theorem treeKernel_ofReal (c : ℕ → ℝ) (r : ℝ) :
    treeKernel c r = ((∑' n, c n * r ^ n : ℝ) : ℂ) := by
  simp [treeKernel_def, Complex.ofReal_tsum]

/-- The function `φ` is the evaluation of the formal power series with the same coefficients. -/
theorem treeKernel_eq_evalAt (c : ℕ → ℝ) (u : ℂ) : treeKernel c u = (mk c).evalAt u := by
  simp [treeKernel_def, evalAt_def, Complex.real_smul]

/-- If `∑ cₙ rⁿ` converges for `0 ≤ r < R`, then `∑ cₙ uⁿ` is the power series of `treeKernel c` on
the disc of radius `R`. In particular `treeKernel c` is holomorphic there. -/
theorem hasFPowerSeriesOnBall_treeKernel {R : ℝ} (hR : 0 < R)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n ↦ c n * r ^ n) :
    HasFPowerSeriesOnBall (treeKernel c) (.ofScalars ℂ fun n ↦ (c n : ℂ)) 0
      (ENNReal.ofReal R) := by
  have hrad : ENNReal.ofReal R ≤ (ofScalars ℂ fun n ↦ (c n : ℂ)).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    simpa using ofReal_le_radius_ofScalars_of_summable
      (hsum r r.coe_nonneg (by simpa using (ENNReal.lt_ofReal_iff_toReal_lt (by simp)).1 hr))
  refine hasFPowerSeriesOnBall_of_hasSum_mul_pow (ENNReal.ofReal_pos.2 hR) fun z hz ↦ ?_
  rw [treeKernel_def]
  exact (summable_norm_mul_pow_of_lt_radius _
    ((mem_eball_zero_iff.1 hz).trans_le hrad)).of_norm.hasSum

/-- **The characteristic equation in terms of series.** If `∑ cₙ rⁿ` converges for `0 ≤ r < R` and
the real number `τ` with `|τ| < R` satisfies `φ(τ) = τ φ′(τ)`, then `∑ n cₙ τⁿ = ∑ cₙ τⁿ`. -/
theorem hasSum_natCast_mul_of_treeKernel_eq {R τ : ℝ} (hτR : |τ| < R)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n ↦ c n * r ^ n)
    (hchar : treeKernel c τ = τ * deriv (treeKernel c) τ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (c n * τ ^ n)) (∑' n, c n * τ ^ n) := by
  have hR := (abs_nonneg τ).trans_lt hτR
  have h1 := (hasFPowerSeriesOnBall_treeKernel hR hsum).hasSum_mul_deriv_ofScalars (y := τ) (by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 hτR)
  rw [← hchar, treeKernel_ofReal] at h1
  exact Complex.hasSum_ofReal.1 (by simpa [mul_assoc] using h1)

/-- **The tangent at the characteristic point.** Let `cₙ ≥ 0` and let `τ ≥ 0` satisfy the
characteristic equation in the form `∑ n cₙ τⁿ = ∑ cₙ τⁿ`. The tangent to `φ` at `τ` passes through
the origin, so `τ φ(u) ≥ u φ(τ)` at every `u ≥ 0` where `φ` converges. -/
theorem mul_tsum_mul_pow_le_mul_tsum_mul_pow (hc : ∀ n, 0 ≤ c n) {τ u : ℝ} (hτ : 0 ≤ τ)
    (hu : 0 ≤ u) (hsu : Summable fun n ↦ c n * u ^ n)
    (h : HasSum (fun n : ℕ ↦ (n : ℝ) * (c n * τ ^ n)) (∑' n, c n * τ ^ n)) :
    u * ∑' n, c n * τ ^ n ≤ τ * ∑' n, c n * u ^ n := by
  have hcτ (n : ℕ) : 0 ≤ c n * τ ^ n := mul_nonneg (hc n) (pow_nonneg hτ n)
  rcases hτ.eq_or_lt with rfl | hτ
  · have h0 : ∑' n, c n * (0 : ℝ) ^ n = 0 := h.unique <| by
      convert hasSum_zero with n
      rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
    rw [h0, mul_zero, zero_mul]
  -- the series of `φ` at `τ` converges, since that of `u φ′(u)` does
  have hsτ : Summable fun n ↦ c n * τ ^ n :=
    (summable_nat_add_iff 1).1 <| ((summable_nat_add_iff 1).2 h.summable).of_nonneg_of_le
      (fun n ↦ hcτ _) fun n ↦ le_mul_of_one_le_left (hcτ _) (by simp)
  rw [← div_le_iff₀' hτ, mul_div_right_comm]
  have h1 := hsτ.hasSum.add (h.mul_left (u / τ - 1))
  rw [← one_add_mul, add_sub_cancel] at h1
  refine hasSum_le (fun n ↦ ?_) h1 hsu.hasSum
  -- Bernoulli's inequality `1 + n (t - 1) ≤ tⁿ` for `t = u / τ`
  have h2 := one_add_mul_le_pow (a := u / τ - 1) (by linarith [div_nonneg hu hτ.le]) n
  rw [add_sub_cancel, div_pow] at h2
  calc c n * τ ^ n + (u / τ - 1) * (n * (c n * τ ^ n))
      = c n * τ ^ n * (1 + n * (u / τ - 1)) := by ring
    _ ≤ c n * τ ^ n * (u ^ n / τ ^ n) := mul_le_mul_of_nonneg_left h2 (hcτ n)
    _ = c n * u ^ n := by field_simp

/-- A solution of `y = z φ(y)` near `0` vanishes at `0`. -/
private theorem apply_zero_eq_zero_of_hasSum {b : ℕ → ℂ} (hb : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n ↦ b n * z ^ n) (z * treeKernel c (∑' n, b n * z ^ n))) : b 0 = 0 := by
  have h := hb.self_of_nhds.unique (hasSum_single 0 fun n hn ↦ by simp [hn])
  simpa using h.symm

/-- If `φ` diverges at every nonzero point, `y = z φ(y)` has a convergent solution near `0` only if
`c₀ = 0`, and then the solution is `0`: where `y(z) ≠ 0`, the junk value `φ(y(z)) = 0` would give
`y(z) = 0`. -/
private theorem eq_zero_of_hasSum_of_not_summable
    (hs : ∀ u : ℂ, u ≠ 0 → ¬ Summable fun n ↦ (c n : ℂ) * u ^ n) {b : ℕ → ℂ}
    (hb : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ b n * z ^ n)
      (z * treeKernel c (∑' n, b n * z ^ n))) :
    c 0 = 0 ∧ b = 0 := by
  have hy : ∀ᶠ z in 𝓝 (0 : ℂ), ∑' n, b n * z ^ n = 0 := by
    filter_upwards [hb] with z hz
    by_contra hne
    refine hne (hz.tsum_eq.trans ?_)
    rw [treeKernel_def, tsum_eq_zero_of_not_summable (hs _ hne), mul_zero]
  have hbz : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ b n * z ^ n) 0 := by
    filter_upwards [hb, hy] with z hz hyz
    exact hyz ▸ hz.summable.hasSum
  constructor
  · obtain ⟨z, ⟨hz, hyz⟩, hz0⟩ := (((hb.and hy).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
    have h := hz.tsum_eq
    rw [hyz, treeKernel_apply_zero] at h
    exact_mod_cast (mul_eq_zero.1 h.symm).resolve_left hz0
  · exact ofScalars_coeff_eq_of_hasSum_nhdsNE (f := fun _ ↦ 0)
      (hbz.filter_mono nhdsWithin_le_nhds) (.of_forall fun z ↦ by simp)

/-- A convergent solution of `y = z φ(y)` near `0` solves the equation as a formal power series. -/
private theorem mk_eq_X_mul_subst_of_hasSum {b : ℕ → ℂ} (hb : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n ↦ b n * z ^ n) (z * treeKernel c (∑' n, b n * z ^ n))) :
    mk b = X * (mk c).subst (mk b) := by
  by_cases h : ∃ u : ℂ, u ≠ 0 ∧ Summable fun n ↦ (c n : ℂ) * u ^ n
  swap
  · push Not at h
    obtain ⟨hc0, rfl⟩ := eq_zero_of_hasSum_of_not_summable h hb
    have hb : (mk 0 : ℂ⟦X⟧) = 0 := by
      ext
      simp
    rw [hb, subst_zero_of_constantCoeff_zero (by simpa using hc0), mul_zero]
  obtain ⟨u, hu, hs⟩ := h
  have hs : Summable fun n ↦ |c n| * ‖u‖ ^ n := by simpa using summable_norm_iff.2 hs
  have hb0 := apply_zero_eq_zero_of_hasSum hb
  have hbs : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Summable fun n ↦ b n * z ^ n :=
    (hb.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.summable
  have hsmall := (eventually_summable_norm_mul_pow hbs).and
    ((tendsto_tsum_norm_mul_pow_zero hbs).eventually_lt_const
      (by simpa [hb0] using hu : ‖b 0‖ < ‖u‖))
  have hg : HasSubst (mk b) := .of_constantCoeff_zero' (by simpa using hb0)
  -- `z φ(y(z))` is also the sum of the formal series `X φ(b)`
  have hX : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ coeff n (X * (mk c).subst (mk b)) * z ^ n)
      (z * treeKernel c (∑' n, b n * z ^ n)) := by
    filter_upwards [hsmall] with z hz
    have h := hasSum_coeff_subst_smul_pow (f := mk c) (b := z) hg (by simpa using hz.1) <| by
      refine hs.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
      simp only [coeff_mk, smul_eq_mul, Real.norm_eq_abs]
      gcongr
      exact hz.2.le
    have h1 := hasSum_coeff_X_mul_smul_pow h.summable
    rw [evalAt_def ((mk c).subst (mk b)), h.tsum_eq, ← treeKernel_eq_evalAt, evalAt_def] at h1
    simpa only [coeff_mk, smul_eq_mul] using h1
  have hcoeff := ofScalars_coeff_eq_of_hasSum_nhdsNE (hb.filter_mono nhdsWithin_le_nhds)
    (hX.filter_mono nhdsWithin_le_nhds)
  ext n
  rw [coeff_mk]
  exact congrFun hcoeff n

/-- **Uniqueness of the tree function.** Let `cₙ` be real numbers. If a power series `y = ∑ bₙ zⁿ`
with complex coefficients satisfies `y = z φ(y)` near `0`, then its coefficients are those of the
formal solution. The equation at `z = 0` forces `b₀ = 0`. If `φ` diverges at every nonzero point,
such a `y` exists only for `c₀ = 0`, and it is `0`. -/
theorem eq_coeff_lagrangeSolution_of_hasSum {b : ℕ → ℂ}
    (hb : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ b n * z ^ n)
      (z * treeKernel c (∑' n, b n * z ^ n))) (n : ℕ) :
    b n = coeff n (lagrangeSolution (mk c)) := by
  have hfix := mk_eq_X_mul_subst_of_hasSum hb
  rw [← subst_map_algebraMap (.of_constantCoeff_zero' (by
    simpa using apply_zero_eq_zero_of_hasSum hb))] at hfix
  have h := congrArg (coeff n) (eq_lagrangeSolution hfix)
  rwa [← map_lagrangeSolution, coeff_mk, coeff_map] at h

/-- **The positive solutions of `y = x φ(y)`.** Let `cₙ ≥ 0` and `c₀ ≠ 0`, let `φ` converge for
`0 ≤ u < R`, and let `τ ∈ [0, R)` satisfy the characteristic equation `φ(τ) = τ φ′(τ)`. If
`y = x φ(y)` for a real `x` and some `y > 0`, then `x ≤ τ / φ(τ)`. -/
theorem le_div_re_treeKernel_of_eq_mul (hc : ∀ n, 0 ≤ c n) (hc0 : c 0 ≠ 0) {R : ℝ}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n ↦ c n * r ^ n) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτR : τ < R) (hchar : treeKernel c τ = τ * deriv (treeKernel c) τ) {x y : ℝ}
    (hy : 0 < y) (hyx : y = x * ∑' n, c n * y ^ n) : x ≤ τ / (treeKernel c τ).re := by
  have hA := tsum_mul_pow_pos hc hc0 hτ (hsum τ hτ hτR)
  -- `φ` converges at `y`, since its value there is not `0`
  have hB0 : ∑' n, c n * y ^ n ≠ 0 := fun h ↦ hy.ne' (by rw [hyx, h, mul_zero])
  have hsy : Summable fun n ↦ c n * y ^ n := by
    by_contra h
    exact hB0 (tsum_eq_zero_of_not_summable h)
  have hB := tsum_mul_pow_pos hc hc0 hy.le hsy
  have htan := mul_tsum_mul_pow_le_mul_tsum_mul_pow hc hτ hy.le hsy
    (hasSum_natCast_mul_of_treeKernel_eq (by rwa [abs_of_nonneg hτ]) hsum hchar)
  rw [treeKernel_ofReal, Complex.ofReal_re, le_div_iff₀ hA]
  exact le_of_mul_le_mul_right (by rwa [mul_right_comm, ← hyx]) hB

/-- Under the hypotheses of `radius_ofScalars_lagrangeSolution`, the series of the formal solution
does not converge beyond `τ / φ(τ)`. -/
private theorem radius_ofScalars_lagrangeSolution_le (hc : ∀ n, 0 ≤ c n) (hc0 : c 0 ≠ 0) {R : ℝ}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n ↦ c n * r ^ n) {τ : ℝ}
    (hτ : 0 < τ) (hτR : τ < R) (hchar : treeKernel c τ = τ * deriv (treeKernel c) τ) :
    (ofScalars ℂ fun n ↦ ((coeff n (lagrangeSolution (mk c)) : ℝ) : ℂ)).radius ≤
      ENNReal.ofReal (τ / (treeKernel c τ).re) := by
  have hsτ := hsum τ hτ.le hτR
  have hA := tsum_mul_pow_pos hc hc0 hτ.le hsτ
  rw [treeKernel_ofReal, Complex.ofReal_re]
  set ρ := τ / ∑' n, c n * τ ^ n
  have hρ : 0 ≤ ρ := (div_pos hτ hA).le
  have hρτ : ρ * ∑' n, c n * τ ^ n = τ := div_mul_cancel₀ _ hA.ne'
  set f := lagrangeSolution (mk c)
  have hf0 (n : ℕ) : 0 ≤ coeff n f :=
    coeff_lagrangeSolution_nonneg n fun i _ ↦ by simpa using hc i
  rw [← radius_eq_radius_of_norm_eq (f := f) _ fun n ↦ by simp, radius_eq_radius_ofScalars ℝ]
  by_contra! hlt
  have hxs {x : ℝ} (hx : ‖x‖ₑ < (ofScalars ℝ fun n ↦ coeff n f).radius) :
      Summable fun n ↦ coeff n f * x ^ n := (summable_norm_mul_pow_of_lt_radius _ hx).of_norm
  -- by continuity there is `x > ρ` in the disc of convergence with `y(x) < R`
  have hle : ∑' n, coeff n f * ρ ^ n ≤ τ := Real.tsum_le_of_sum_range_le
    (fun n ↦ mul_nonneg (hf0 n) (pow_nonneg hρ n)) (sum_range_coeff_lagrangeSolution_mul_pow_le
      (by simpa using hc) hρ hτ.le (by simpa using hsτ) (by simpa using hρτ.le))
  have hcont : ContinuousAt (fun x : ℝ ↦ ∑' n, coeff n f * x ^ n) ρ :=
    ((hasFPowerSeriesOnBall_of_hasSum_mul_pow (hlt.trans_le' zero_le) fun x hx ↦
      (hxs (mem_eball_zero_iff.1 hx)).hasSum).analyticAt_of_mem (mem_eball_zero_iff.2
        (by rwa [← ofReal_norm, Real.norm_of_nonneg hρ]))).continuousAt
  have hball : ∀ᶠ x : ℝ in 𝓝 ρ, ENNReal.ofReal x < (ofScalars ℝ fun n ↦ coeff n f).radius :=
    ENNReal.continuous_ofReal.continuousAt.eventually_lt_const hlt
  obtain ⟨x, ⟨hxr, hxR⟩, hρx⟩ := (((hball.and (hcont.eventually_lt_const (hle.trans_lt hτR))
    ).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi ρ))).exists
  have hx0 : 0 < x := hρ.trans_lt hρx
  have hxs' := hxs (by rwa [← ofReal_norm, Real.norm_of_nonneg hx0.le])
  have hxn (n : ℕ) : 0 ≤ coeff n f * x ^ n := mul_nonneg (hf0 n) (pow_nonneg hx0.le n)
  have hy : 0 < ∑' n, coeff n f * x ^ n := hxs'.tsum_pos hxn 1 <| by
    rw [coeff_one_lagrangeSolution, pow_one]
    exact mul_pos (by simpa using (hc 0).lt_of_ne' hc0) hx0
  -- there `y(x) = x φ(y(x))`, which requires `x ≤ ρ`
  have h := (hasSum_coeff_lagrangeSolution_smul_pow (φ := mk c) (b := x) hxs'.norm
    (by simpa only [f, smul_eq_mul, Real.norm_of_nonneg (hxn _), coeff_mk,
      Real.norm_of_nonneg (hc _)] using hsum _ hy.le hxR)).tsum_eq
  have hle := le_div_re_treeKernel_of_eq_mul hc hc0 hsum hτ.le hτR hchar hy
    (by simpa only [evalAt_def, coeff_mk, smul_eq_mul] using h)
  rw [treeKernel_ofReal, Complex.ofReal_re] at hle
  exact hρx.not_ge hle

/-- **The tree function on the closed disc.** Let `cₙ ≥ 0`, let `φ` converge at `τ ≥ 0`, and let
`ρ φ(τ) ≤ τ`. For `|z| ≤ ρ` the series `y(z) = ∑ aₙ zⁿ` of the formal solution converges, with
`y(z) = z φ(y(z))` and `|y(z)| ≤ τ`. -/
theorem hasSum_coeff_lagrangeSolution_mul_pow_and_norm_tsum_le (hc : ∀ n, 0 ≤ c n) {ρ τ : ℝ}
    (hτ : 0 ≤ τ) (hs : Summable fun n ↦ c n * τ ^ n) (h : ρ * ∑' n, c n * τ ^ n ≤ τ) {z : ℂ}
    (hz : ‖z‖ ≤ ρ) :
    HasSum (fun n ↦ ((coeff n (lagrangeSolution (mk c)) : ℝ) : ℂ) * z ^ n)
        (z * treeKernel c (∑' n, ((coeff n (lagrangeSolution (mk c)) : ℝ) : ℂ) * z ^ n)) ∧
      ‖∑' n, ((coeff n (lagrangeSolution (mk c)) : ℝ) : ℂ) * z ^ n‖ ≤ τ := by
  have hφ (n : ℕ) : 0 ≤ coeff n (mk c) := by simpa using hc n
  have ha (n : ℕ) := coeff_lagrangeSolution_nonneg n fun i _ ↦ hφ i
  have hρ := (norm_nonneg z).trans hz
  have hsρ := summable_coeff_lagrangeSolution_mul_pow hφ hρ hτ (by simpa using hs)
    (by simpa using h)
  have hle := hsρ.tsum_le_of_sum_range_le
    (sum_range_coeff_lagrangeSolution_mul_pow_le hφ hρ hτ (by simpa using hs) (by simpa using h))
  have hn (n : ℕ) : ‖coeff n (lagrangeSolution (mk c)) • z ^ n‖ ≤
      coeff n (lagrangeSolution (mk c)) * ρ ^ n := by
    rw [norm_smul, norm_pow, Real.norm_of_nonneg (ha n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (ha n)
  have hzs := hsρ.of_nonneg_of_le (fun n ↦ norm_nonneg _) hn
  have hzτ := (hzs.tsum_le_tsum hn hsρ).trans hle
  have hsum := hasSum_coeff_lagrangeSolution_smul_pow hzs <|
    hs.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ by
      rw [coeff_mk, Real.norm_of_nonneg (hc k)]
      gcongr
      exact hc k
  rw [← treeKernel_eq_evalAt, evalAt_def] at hsum
  simp only [← Complex.real_smul]
  exact ⟨hsum, (norm_tsum_le_tsum_norm hzs).trans hzτ⟩

/-- **The radius of convergence of a tree function.** Let `cₙ ≥ 0` and `c₀ ≠ 0`, let `φ` converge
for `0 ≤ u < R`, and let `τ ∈ (0, R)` satisfy the characteristic equation `φ(τ) = τ φ′(τ)`. The
formal solution of `y = z φ(y)` has radius of convergence exactly `τ / φ(τ)`. -/
theorem radius_ofScalars_lagrangeSolution (hc : ∀ n, 0 ≤ c n) (hc0 : c 0 ≠ 0) {R : ℝ}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n ↦ c n * r ^ n) {τ : ℝ}
    (hτ : 0 < τ) (hτR : τ < R) (hchar : treeKernel c τ = τ * deriv (treeKernel c) τ) :
    (ofScalars ℂ fun n ↦ ((coeff n (lagrangeSolution (mk c)) : ℝ) : ℂ)).radius =
      ENNReal.ofReal (τ / (treeKernel c τ).re) := by
  refine le_antisymm (radius_ofScalars_lagrangeSolution_le hc hc0 hsum hτ hτR hchar)
    (ofReal_le_radius_ofScalars_of_summable ?_)
  have hsτ := hsum τ hτ.le hτR
  have hφτ := tsum_mul_pow_pos hc hc0 hτ.le hsτ
  rw [treeKernel_ofReal, Complex.ofReal_re]
  exact summable_coeff_lagrangeSolution_mul_pow (by simpa using hc) (div_pos hτ hφτ).le hτ.le
    (by simpa using hsτ) (by simpa using (div_mul_cancel₀ _ hφτ.ne').le)

/-- **The tree function** (Flajolet–Sedgewick, Proposition IV.5). Let `φ(u) = ∑ cₙ uⁿ` with
`cₙ ≥ 0` and `c₀ ≠ 0` converge for `0 ≤ u < Rφ`, and let `τ ∈ (0, Rφ)` satisfy the characteristic
equation `φ(τ) = τ φ′(τ)`. The equation `y = z φ(y)` has a solution `y = ∑ aₙ zⁿ` with `aₙ ≥ 0` and
`a₀ = 0`, whose radius of convergence is exactly `ρ = τ / φ(τ)`; for `|z| < ρ`, `|y(z)| < Rφ` and
`y(z) = z φ(y(z))`. Every complex power series that solves the equation near `0` has the
coefficients `aₙ`. -/
theorem treeFunction_exists (hc : ∀ n, 0 ≤ c n) (hc0 : c 0 ≠ 0) {Rφ : ℝ}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < Rφ → Summable fun n ↦ c n * r ^ n)
    {τ : ℝ} (hτ : 0 < τ) (hτR : τ < Rφ)
    (hchar : treeKernel c τ = τ * deriv (treeKernel c) τ) :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ a 0 = 0 ∧
      (ofScalars ℂ fun n ↦ (a n : ℂ)).radius = ENNReal.ofReal (τ / (treeKernel c τ).re) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (τ / (treeKernel c τ).re),
        ‖∑' n, (a n : ℂ) * z ^ n‖ < Rφ ∧
          ∑' n, (a n : ℂ) * z ^ n = z * treeKernel c (∑' n, (a n : ℂ) * z ^ n)) ∧
      ∀ b : ℕ → ℂ, (∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ b n * z ^ n)
          (z * treeKernel c (∑' n, b n * z ^ n))) → ∀ n, b n = a n := by
  have hsτ := hsum τ hτ.le hτR
  have hφτ := tsum_mul_pow_pos hc hc0 hτ.le hsτ
  refine ⟨fun n ↦ coeff n (lagrangeSolution (mk c)),
    fun n ↦ coeff_lagrangeSolution_nonneg n fun i _ ↦ by simpa using hc i, by simp,
    radius_ofScalars_lagrangeSolution hc hc0 hsum hτ hτR hchar, fun z hz ↦ ?_,
    fun b hb ↦ eq_coeff_lagrangeSolution_of_hasSum hb⟩
  rw [treeKernel_ofReal, Complex.ofReal_re] at hz
  have h := hasSum_coeff_lagrangeSolution_mul_pow_and_norm_tsum_le hc hτ.le hsτ
    (div_mul_cancel₀ _ hφτ.ne').le (mem_ball_zero_iff.1 hz).le
  exact ⟨h.2.trans_lt hτR, h.1.tsum_eq⟩

end TauCeti
