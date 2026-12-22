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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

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
integrates the contribution of each index on its own ray and sums the resulting integrals.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti.LSeries

/-- The contribution of one positive index to the weighted summatory function. -/
private noncomputable def summatoryMellinTerm (a : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℝ → ℂ :=
  if n = 0 then 0 else (Ici (n : ℝ)).indicator fun x ↦ a n * (x : ℂ) ^ (-(s + 1))

private theorem measurable_summatoryMellinTerm (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    Measurable (summatoryMellinTerm a s n) := by
  by_cases hn : n = 0
  · rw [summatoryMellinTerm, ite_eq_left hn]
    exact measurable_const
  simpa only [summatoryMellinTerm, ite_eq_right hn] using
    ((measurable_ofReal.pow_const (-(s + 1))).const_mul (a n)).indicator measurableSet_Ici

private theorem summatoryMellinTerm_eq_zero (a : ℕ → ℂ) (s : ℂ) {x : ℝ} {n : ℕ}
    (hn : n ∉ Finset.Icc 1 ⌊x⌋₊) : summatoryMellinTerm a s n x = 0 := by
  by_cases hn0 : n = 0
  · simp [summatoryMellinTerm, hn0]
  have hnx : ¬ (n : ℝ) ≤ x := fun h ↦ hn <| Finset.mem_Icc.mpr
    ⟨Nat.pos_of_ne_zero hn0, (Nat.le_floor_iff' hn0).mpr h⟩
  simp [summatoryMellinTerm, hn0, hnx]

private theorem tsum_summatoryMellinTerm (a : ℕ → ℂ) (s : ℂ) (x : ℝ) :
    ∑' n, summatoryMellinTerm a s n x =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (x : ℂ) ^ (-(s + 1)) := by
  rw [Finset.sum_mul, tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)
    fun _ hn ↦ summatoryMellinTerm_eq_zero a s hn]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hn, hnx⟩ := Finset.mem_Icc.mp hn
  have hn0 := Nat.ne_zero_of_lt hn
  have hx := (Nat.le_floor_iff' hn0).mp hnx
  simp [summatoryMellinTerm, hn0, hx]

/-- For nonnegative real coefficients at a real parameter, each summand is a nonnegative real. -/
private theorem summatoryMellinTerm_ofReal_eq_norm {c : ℕ → ℝ} (hc : 0 ≤ c) (σ : ℝ) (n : ℕ)
    (x : ℝ) :
    summatoryMellinTerm (fun n ↦ (c n : ℂ)) σ n x =
      (‖summatoryMellinTerm (fun n ↦ (c n : ℂ)) σ n x‖ : ℂ) := by
  by_cases hn : n = 0
  · simp [summatoryMellinTerm, hn]
  by_cases hx : (n : ℝ) ≤ x
  · have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hx
    have hreal : (c n : ℂ) * (x : ℂ) ^ (-((σ : ℂ) + 1)) = ((c n * x ^ (-(σ + 1)) : ℝ) : ℂ) := by
      simp [Complex.ofReal_cpow hx0]
    have hpos : 0 ≤ c n * x ^ (-(σ + 1)) := mul_nonneg (hc n) (Real.rpow_nonneg hx0 _)
    simp only [summatoryMellinTerm, hn, ↓reduceIte, indicator_of_mem (mem_Ici.mpr hx), hreal,
      Complex.norm_real, Real.norm_of_nonneg hpos]
  · simp [summatoryMellinTerm, hn, hx]

/-- For nonnegative real coefficients at a real parameter, the summands at each point are
nonnegative reals, so the norm of their sum is the sum of their norms. -/
private theorem eNorm_tsum_summatoryMellinTerm_of_nonneg {c : ℕ → ℝ} (hc : 0 ≤ c) (σ : ℝ)
    (x : ℝ) :
    ‖∑' n, summatoryMellinTerm (fun n ↦ (c n : ℂ)) σ n x‖ₑ =
      ∑' n, ‖summatoryMellinTerm (fun n ↦ (c n : ℂ)) σ n x‖ₑ := by
  have hsum : Summable fun n ↦ ‖summatoryMellinTerm (fun n ↦ (c n : ℂ)) σ n x‖ :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊x⌋₊) fun _ hn ↦ by
      rw [summatoryMellinTerm_eq_zero _ _ hn, norm_zero]
  conv_lhs => enter [1, 1, n]; rw [summatoryMellinTerm_ofReal_eq_norm hc]
  rw [← Complex.ofReal_tsum, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
  simp_rw [ofReal_norm]

-- Work on the closed ray during the termwise calculation so that each indicator's support
-- is contained in the domain, including for `n = 1`.
private theorem integrableOn_summatoryMellinTerm (a : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (summatoryMellinTerm a s n) (Ici 1) := by
  by_cases hn : n = 0
  · rw [summatoryMellinTerm, ite_eq_left hn]
    exact integrable_zero _ _ _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [summatoryMellinTerm, ite_eq_right hn, IntegrableOn,
    integrable_indicator_iff measurableSet_Ici, IntegrableOn,
    Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr hn1)]
  exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    ((integrableOn_Ioi_cpow_of_lt (by simp; linarith) (zero_lt_one.trans_le hn1)).const_mul _)

private theorem integral_summatoryMellinTerm (a : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∫ x in Ici (1 : ℝ), summatoryMellinTerm a s n x = _root_.LSeries.term a s n / s := by
  by_cases hn : n = 0
  · simp [summatoryMellinTerm, hn]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [summatoryMellinTerm, ite_eq_right hn, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr hn1), integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_Ioi_cpow_of_lt (by simp; linarith) (zero_lt_one.trans_le hn1),
    _root_.LSeries.term_def, ite_eq_right hn, ofReal_natCast]
  have hexp : -(s + 1) + 1 = -s := by ring
  rw [hexp, neg_div_neg_eq, cpow_neg]
  simp only [div_eq_mul_inv, mul_assoc]

private theorem integral_norm_summatoryMellinTerm (a : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re)
    (n : ℕ) : ∫ x in Ici (1 : ℝ), ‖summatoryMellinTerm a s n x‖ =
      ‖_root_.LSeries.term a s n‖ / s.re := by
  by_cases hn : n = 0
  · simp [summatoryMellinTerm, hn]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have heq : (fun x ↦ ‖summatoryMellinTerm a s n x‖) =
      (Ici (n : ℝ)).indicator fun x ↦ ‖a n‖ * x ^ (-(s.re + 1)) := by
    funext x
    by_cases hx : (n : ℝ) ≤ x
    · simp [summatoryMellinTerm, hn, hx,
        norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le (hn1.trans hx))]
    · simp [summatoryMellinTerm, hn, hx]
  rw [heq, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr hn1), integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (zero_lt_one.trans_le hn1),
    _root_.LSeries.norm_term_eq, ite_eq_right hn]
  have hexp : -(s.re + 1) + 1 = -s.re := by ring
  rw [hexp, neg_div_neg_eq, Real.rpow_neg (zero_le_one.trans hn1)]
  simp only [div_eq_mul_inv, mul_assoc]

private theorem lintegral_eNorm_summatory_le (a : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re) :
    (∫⁻ x in Ici (1 : ℝ), ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (x : ℂ) ^ (-(s + 1))‖ₑ) ≤
      ∑' n, ENNReal.ofReal (‖_root_.LSeries.term a s n‖ / s.re) := by
  simp_rw [← tsum_summatoryMellinTerm]
  refine (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_eq ?_
  rw [lintegral_tsum fun n ↦ (measurable_summatoryMellinTerm a s n).eNorm.aemeasurable]
  congr with n
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrableOn_summatoryMellinTerm a hs n),
    integral_norm_summatoryMellinTerm a hs n]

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
  rw [← setLIntegral_congr Ioi_ae_eq_Ici.symm]
  simp_rw [← tsum_summatoryMellinTerm, eNorm_tsum_summatoryMellinTerm_of_nonneg hc]
  rw [lintegral_tsum fun n ↦ (measurable_summatoryMellinTerm _ _ n).eNorm.aemeasurable]
  congr with n
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrableOn_summatoryMellinTerm _ hσ' n),
    integral_norm_summatoryMellinTerm _ hσ' n, ofReal_re]

/-- Absolute convergence of a Dirichlet series at `s` with `0 < Re s` implies absolute
convergence of the upper Mellin tail of its summatory function at the same parameter. -/
theorem _root_.LSeriesSummable.integrableOn_summatory_mul_cpow {a : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable a s) (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (x : ℂ) ^ (-(s + 1)))
      (Ioi 1) := by
  apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mp
  refine ⟨?_, hasFiniteIntegral_iff_eNorm.mpr
    ((lintegral_eNorm_summatory_le a hs).trans_lt (ha.norm.div_const _).tsum_ofReal_lt_top)⟩
  simp_rw [← tsum_summatoryMellinTerm]
  exact (Measurable.tsum fun n ↦ measurable_summatoryMellinTerm a s n).aestronglyMeasurable

/-- The absolute Mellin integral of the summatory function is at most the absolute Dirichlet
series divided by `Re s`. -/
theorem _root_.LSeriesSummable.integral_norm_summatory_mul_cpow_le {a : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable a s) (hs : 0 < s.re) :
    (∫ x in Ioi (1 : ℝ), ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (x : ℂ) ^ (-(s + 1))‖) ≤
      (∑' n, ‖_root_.LSeries.term a s n‖) / s.re := by
  have hi := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    (ha.integrableOn_summatory_mul_cpow hs)
  have h := lintegral_eNorm_summatory_le a hs
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (ha.norm.div_const _),
    tsum_div_const] at h
  rw [← integral_Ici_eq_integral_Ioi]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- The Mellin integral of a summatory function at a point of absolute convergence with
positive real part equals the Dirichlet series divided by its parameter. -/
theorem _root_.LSeriesSummable.integral_summatory_mul_cpow {a : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable a s) (hs : 0 < s.re) :
    ∫ x in Ioi (1 : ℝ), (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (x : ℂ) ^ (-(s + 1)) =
      LSeries a s / s := by
  rw [← integral_Ici_eq_integral_Ioi]
  simp_rw [← tsum_summatoryMellinTerm]
  rw [← integral_tsum_of_summable_integral_norm (integrableOn_summatoryMellinTerm a hs) (by
    simp_rw [integral_norm_summatoryMellinTerm a hs]
    exact ha.norm.div_const _)]
  simp_rw [integral_summatoryMellinTerm a hs, tsum_div_const, LSeries]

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
