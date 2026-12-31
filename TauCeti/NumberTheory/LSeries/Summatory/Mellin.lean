/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Order.Northcott.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.ArithmeticDirichletSeries.SummatoryIntegral

/-!
# Mellin transform of the summatory function of a Dirichlet series

At a point of absolute convergence with positive real part, the upper-tail Mellin integral of
`x ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n` converges absolutely and equals `LSeries a s / s`. This
version of the partial-summation formula needs no convergence at a smaller real part and no
pointwise growth estimate for partial sums. Its absolute-integral estimate controls the
summatory function in applications of Landau's theorem to signed coefficients. With `x = exp u`,
the same formula gives the one-sided Laplace transform of the summatory function in the log
variable. The function `TauCeti.logSummatory` uses the finite cutoff from `TauCeti.summatory`.
For complex coefficients, `TauCeti.hasLaplace_logSummatory` expresses its transform in terms of
`LSeriesHasSum`. For real coefficients whose Dirichlet series sums to `z` at `s` with
positive real part, `TauCeti.hasLaplace_logSummatory_ofReal` gives the ordinary Laplace
transform `z / s`. For Tauberian arguments, `TauCeti.logSummatory_nonneg` and
`TauCeti.logSummatory_mono` provide the order hypotheses from nonnegativity at positive indices,
and `TauCeti.logSummatory_apply_zero` gives the initial value `c 1`.

Unlike Mathlib's `LSeries_eq_mul_integral`, which uses a partial-sum growth bound, the proof here
integrates the contribution of each index on its own ray and sums the resulting integrals. This
argument is `TauCeti.hasSum_integral_Ioi_smul`, which holds for any Northcott function and any real
or complex kernel that is integrable on the rays of the indices, if the integrals of its norm over
these rays, weighted by the norms of the coefficients, are summable. Here it is applied to the
identity on `ℕ` and the kernel `x ↦ x ^ (-(s + 1))`.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti.LSeries

/-- The integrand below in the form used by `TauCeti.hasSum_integral_Ioi_smul`. The coefficient at
index zero does not contribute. -/
private theorem sum_Icc_mul_cpow (a : ℕ → ℂ) (s : ℂ) (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (x : ℂ) ^ (-(s + 1)) =
      (x : ℂ) ^ (-(s + 1)) • summatory (fun n : ℕ ↦ n) (Function.update a 0 0) x := by
  rw [summatory_id_eq_sum_Icc (Function.update_self 0 0 a), smul_eq_mul, mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun n hn ↦
    (Function.update_of_ne (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1) 0 a).symm

private theorem integrableOn_Ioi_max_one_cpow {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-(s + 1))) (Ioi (max 1 (n : ℝ))) :=
  integrableOn_Ioi_cpow_of_lt (by simp; linarith) (zero_lt_one.trans_le (le_max_left _ _))

private theorem integral_Ioi_max_one_cpow_smul (a : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    (∫ x in Ioi (max 1 (n : ℝ)), (x : ℂ) ^ (-(s + 1))) • Function.update a 0 0 n =
      _root_.LSeries.term a s n / s := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hexp : -(s + 1) + 1 = -s := by ring
  rw [max_eq_right hn1, integral_Ioi_cpow_of_lt (by simp; linarith) (zero_lt_one.trans_le hn1),
    Function.update_of_ne hn, _root_.LSeries.term_of_ne_zero hn, ofReal_natCast, hexp,
    neg_div_neg_eq, cpow_neg, smul_eq_mul]
  simp only [div_eq_mul_inv]
  ring

private theorem integral_norm_Ioi_max_one_cpow_mul (a : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    (∫ x in Ioi (max 1 (n : ℝ)), ‖(x : ℂ) ^ (-(s + 1))‖) * ‖Function.update a 0 0 n‖ =
      ‖_root_.LSeries.term a s n‖ / s.re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hexp : -(s.re + 1) + 1 = -s.re := by ring
  have hnorm : ∫ x in Ioi (n : ℝ), ‖(x : ℂ) ^ (-(s + 1))‖ = ∫ x in Ioi (n : ℝ), x ^ (-(s.re + 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      simp [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (hn1.trans_lt hx))]
  rw [max_eq_right hn1, hnorm, integral_Ioi_rpow_of_lt (by linarith) (zero_lt_one.trans_le hn1),
    Function.update_of_ne hn, _root_.LSeries.norm_term_eq, ite_eq_right hn, hexp, neg_div_neg_eq,
    Real.rpow_neg (zero_le_one.trans hn1)]
  simp only [div_eq_mul_inv]
  ring

private theorem summable_integral_norm_Ioi_max_one_cpow {a : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable a s) (hs : 0 < s.re) :
    Summable fun n : ℕ ↦
      (∫ x in Ioi (max 1 (n : ℝ)), ‖(x : ℂ) ^ (-(s + 1))‖) * ‖Function.update a 0 0 n‖ := by
  simpa only [integral_norm_Ioi_max_one_cpow_mul a hs] using ha.norm.div_const _

/-- For nonnegative real coefficients at a positive real parameter, the absolute Mellin integral
of the summatory function is the absolute Dirichlet series divided by the parameter, whether or
not either is finite: the summands are nonnegative reals, so the norm estimate behind
`LSeriesSummable.integral_norm_summatory_mul_cpow_le` is an equality. -/
theorem lintegral_eNorm_summatory_mul_cpow_of_nonneg {c : ℕ → ℝ} (hc : 0 ≤ c) {σ : ℝ}
    (hσ : 0 < σ) :
    (∫⁻ x in Ioi (1 : ℝ),
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (c n : ℂ)) * (x : ℂ) ^ (-((σ : ℂ) + 1))‖ₑ) =
      ∑' n, ENNReal.ofReal (‖_root_.LSeries.term (fun n ↦ (c n : ℂ)) σ n‖ / σ) := by
  have hσ' : 0 < (σ : ℂ).re := by simpa using hσ
  have hnorm {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]
  have hsum (x : ℝ) : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (c n : ℂ)) * (x : ℂ) ^ (-((σ : ℂ) + 1))‖ₑ =
      ‖(x : ℂ) ^ (-((σ : ℂ) + 1))‖ₑ *
        summatory (fun n : ℕ ↦ n) (fun n ↦ ‖Function.update (fun n ↦ (c n : ℂ)) 0 0 n‖ₑ) x := by
    rw [summatory_id_eq_sum_Icc (by simp), eNorm_mul, mul_comm, ← ofReal_sum,
      hnorm (Finset.sum_nonneg fun n _ ↦ hc n), ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hc n]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Function.update_of_ne (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1), hnorm (hc n)]
  simp_rw [hsum]
  rw [lintegral_mul_summatory _ fun n ↦
    (integrableOn_Ioi_max_one_cpow hσ' n).aestronglyMeasurable.eNorm]
  refine tsum_congr fun n ↦ ?_
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrableOn_Ioi_max_one_cpow hσ' n),
    ← ofReal_norm, ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _),
    integral_norm_Ioi_max_one_cpow_mul _ hσ' n, ofReal_re]

/-- Absolute convergence of a Dirichlet series at `s` with `0 < Re s` implies absolute
convergence of the upper Mellin tail of its summatory function at the same parameter. -/
theorem _root_.LSeriesSummable.integrableOn_summatory_mul_cpow {a : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable a s) (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (x : ℂ) ^ (-(s + 1)))
      (Ioi 1) := by
  simp_rw [sum_Icc_mul_cpow]
  exact integrableOn_smul_summatory _ (integrableOn_Ioi_max_one_cpow hs)
    (summable_integral_norm_Ioi_max_one_cpow ha hs)

/-- The absolute Mellin integral of the summatory function is at most the absolute Dirichlet
series divided by `Re s`. -/
theorem _root_.LSeriesSummable.integral_norm_summatory_mul_cpow_le {a : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable a s) (hs : 0 < s.re) :
    (∫ x in Ioi (1 : ℝ), ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (x : ℂ) ^ (-(s + 1))‖) ≤
      (∑' n, ‖_root_.LSeries.term a s n‖) / s.re := by
  simp_rw [sum_Icc_mul_cpow]
  refine (integral_norm_smul_summatory_le _ (integrableOn_Ioi_max_one_cpow hs)
    (summable_integral_norm_Ioi_max_one_cpow ha hs)).trans_eq ?_
  simp_rw [integral_norm_Ioi_max_one_cpow_mul a hs, tsum_div_const]

/-- The Mellin integral of a summatory function at a point of absolute convergence with
positive real part equals the Dirichlet series divided by its parameter. -/
theorem _root_.LSeriesSummable.integral_summatory_mul_cpow {a : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable a s) (hs : 0 < s.re) :
    ∫ x in Ioi (1 : ℝ), (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (x : ℂ) ^ (-(s + 1)) =
      LSeries a s / s := by
  simp_rw [sum_Icc_mul_cpow]
  rw [← (hasSum_integral_Ioi_smul _ (integrableOn_Ioi_max_one_cpow hs)
    (summable_integral_norm_Ioi_max_one_cpow ha hs)).tsum_eq]
  simp_rw [integral_Ioi_max_one_cpow_smul a hs, tsum_div_const, LSeries]

/-- The Laplace transform of the summatory function in the variable `x = exp u` is the
Dirichlet series divided by its parameter. -/
theorem _root_.LSeriesSummable.hasLaplace_summatory_comp_exp {a : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable a s) (hs : 0 < s.re) :
    HasLaplace (fun u : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n) s (LSeries a s / s) := by
  let g : ℝ → ℂ := fun x ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (x : ℂ) ^ (-(s + 1))
  have h (u : ℝ) : Real.exp u • g (Real.exp u) =
      Complex.exp (-s * u) • (∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n) := by
    have hexp : (u : ℂ) + u * -(s + 1) = -s * u := by ring
    dsimp only [g]
    rw [real_smul, ofReal_exp_cpow, ofReal_exp, smul_eq_mul, mul_left_comm,
      ← Complex.exp_add, hexp, mul_comm]
  have hi := integrableOn_comp_exp_Ioi g 0
  have he := integral_comp_exp_Ioi g 0
  simp only [Real.exp_zero, h] at hi he
  exact HasLaplace.intro (hi.mpr (ha.integrableOn_summatory_mul_cpow hs))
    (he.trans (ha.integral_summatory_mul_cpow hs))

end TauCeti.LSeries

namespace TauCeti

/-- The logarithmic summatory function is the sum of the coefficients `c n` over
positive integers `n ≤ Real.exp t`. -/
noncomputable def logSummatory {M : Type*} [AddCommMonoid M] (c : ℕ → M) (t : ℝ) : M :=
  summatory (fun n : ℕ ↦ n) (Function.update c 0 0) (Real.exp t)

/-- The logarithmic summatory function is the ordinary summatory function at `Real.exp t`.
The coefficient at index zero is ignored. -/
theorem logSummatory_eq_summatory_exp {M : Type*} [AddCommMonoid M] (c : ℕ → M) (t : ℝ) :
    logSummatory c t =
      summatory (fun n : ℕ ↦ n) (Function.update c 0 0) (Real.exp t) := by
  rw [logSummatory]

/-- At positive `X`, the logarithmic summatory function at `Real.log X` is the
ordinary summatory function at `X`. -/
@[simp]
theorem logSummatory_log {M : Type*} [AddCommMonoid M] {c : ℕ → M} {X : ℝ}
    (hX : 0 < X) :
    logSummatory c (Real.log X) = summatory (fun n : ℕ ↦ n) (Function.update c 0 0) X := by
  rw [logSummatory_eq_summatory_exp, Real.exp_log hX]

/-- The logarithmic summatory function is the inclusive sum up to the natural floor
of `Real.exp t`, starting at index one. -/
theorem logSummatory_eq_sum_Icc {M : Type*} [AddCommMonoid M] (c : ℕ → M) (t : ℝ) :
    logSummatory c t = ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, c n := by
  rw [logSummatory_eq_summatory_exp, summatory_id_eq_sum_Icc (Function.update_self 0 0 c)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn₀ : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
  exact Function.update_of_ne hn₀ 0 c

/-- At zero, the logarithmic summatory function equals the coefficient at index one, `c 1`. -/
@[simp]
theorem logSummatory_apply_zero {M : Type*} [AddCommMonoid M] (c : ℕ → M) :
    logSummatory c 0 = c 1 := by
  rw [logSummatory_eq_sum_Icc]
  simp

/-- Nonnegative coefficients at positive indices give a nonnegative logarithmic
summatory function. -/
theorem logSummatory_nonneg {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {c : ℕ → M} (hc : ∀ n > 0, 0 ≤ c n) (t : ℝ) : 0 ≤ logSummatory c t := by
  rw [logSummatory_eq_sum_Icc]
  exact Finset.sum_nonneg fun n hn ↦ hc n (Finset.mem_Icc.mp hn).1

/-- Nonnegative coefficients at positive indices give a monotone logarithmic
summatory function on all of `ℝ`. -/
theorem logSummatory_mono {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {c : ℕ → M} (hc : ∀ n > 0, 0 ≤ c n) : Monotone (logSummatory c) := by
  intro t u htu
  rw [logSummatory_eq_sum_Icc, logSummatory_eq_sum_Icc]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.exp_monotone htu))) ?_
  exact fun n hn _ ↦ hc n (Finset.mem_Icc.mp hn).1

/-- At a point `s` of absolute convergence with positive real part, the Laplace
transform of `logSummatory a` is the Dirichlet series sum divided by `s`. -/
theorem hasLaplace_logSummatory {a : ℕ → ℂ} {s F : ℂ}
    (hs : 0 < s.re) (hF : LSeriesHasSum a s F) :
    HasLaplace (logSummatory a) s (F / s) := by
  have h : logSummatory a = fun t ↦ ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, a n :=
    funext (logSummatory_eq_sum_Icc a)
  rw [h, ← hF.LSeries_eq]
  exact hF.LSeriesSummable.hasLaplace_summatory_comp_exp hs

/-- If the Dirichlet series of the real coefficients `c` sums to `F` at `s` with `0 < s.re`,
the ordinary Laplace transform of the complex-valued coercion of `logSummatory c` at `s`
is `F / s`. -/
theorem hasLaplace_logSummatory_ofReal {c : ℕ → ℝ} {s F : ℂ}
    (hs : 0 < s.re) (hF : LSeriesHasSum (fun n ↦ (c n : ℂ)) s F) :
    HasLaplace (fun t ↦ Complex.ofReal (logSummatory c t)) s (F / s) := by
  have h : logSummatory (fun n ↦ (c n : ℂ)) = fun t ↦ Complex.ofReal (logSummatory c t) := by
    funext t
    simp only [logSummatory_eq_sum_Icc, Complex.ofReal_sum]
  rw [← h]
  exact hasLaplace_logSummatory hs hF

end TauCeti
