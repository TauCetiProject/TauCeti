/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.MellinTransform.UpperTail
import TauCeti.NumberTheory.AbelSummation.Basic

/-!
# Analytic continuation of an L-series from a bound on its partial sums

If the partial sums `A(n) = ∑_{k=1}^n f k` of a sequence `f : ℕ → ℂ` are `O(n ^ r)`, Mathlib's
`LSeries_eq_mul_integral` (from `Mathlib/NumberTheory/LSeries/SumCoeff.lean`)
writes the L-series of `f` as

`LSeries f s = s * ∫ t in Set.Ioi 1, A(⌊t⌋₊) * t ^ (-(s + 1))`

wherever `LSeries f` converges and `r < Re s`. The right-hand side makes sense on the whole
half-plane `r < Re s`, independently of the convergence of the series, and this file proves that it
is holomorphic there: it is `s` times the Mellin transform of the step function `t ↦ A(⌊t⌋₊)`
at `-s`, and Mathlib's `mellin_differentiableAt_of_isBigO_rpow` applies because the step function
vanishes on `(0, 1)` and is `O(t ^ r)` at infinity.

Together the two statements continue `LSeries f` analytically from its half-plane of convergence
to `Re s > r`; this is the classical continuation of a Dirichlet series with cancelling
coefficients by partial summation (see e.g. Tenenbaum, *Introduction to Analytic and
Probabilistic Number Theory*, Chapter II.1).

## Main results

* `TauCeti.LSeries.differentiableOn_mul_integral_of_isBigO`: under the bound `A(n) = O(n ^ r)`,
  the function `s ↦ s * ∫ t in Set.Ioi 1, A(⌊t⌋₊) * t ^ (-(s + 1))` is
  complex-differentiable on `{s | r < s.re}`.
* `TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO`,
  `TauCeti.LSeries.integrableOn_sum_mul_log_mul_cpow_of_isBigO`, and
  `TauCeti.LSeries.integrableOn_sum_mul_one_sub_mul_log_mul_cpow_of_isBigO`: under the same bound,
  the partial-summation integral, its `log t`-weighted companion, and the derivative integrand all
  converge absolutely on `{s | r < s.re}`.
* `TauCeti.LSeries.hasDerivAt_mul_integral_of_isBigO`: under the same bound, the complex derivative
  of `z ↦ z * ∫ t in Set.Ioi 1, A(⌊t⌋₊) * t ^ (-(z + 1))` at `s` (`r < s.re`) is
  `∫ t in Set.Ioi 1, A(⌊t⌋₊) * (1 - s * log t) * t ^ (-(s + 1))`.
* `TauCeti.LSeries.norm_mul_integral_le_of_bound`: uniformly bounded partial sums give the
  explicit bound `C * ‖s‖ / s.re` on `Re(s) > 0`.
* `TauCeti.LSeries.exists_norm_mul_integral_le_of_isBigO`: under the bound `A(n) = O(n ^ r)`, the
  same function is bounded by `C * ‖s‖ / (s.re - r)` on `Re(s) > r`, for some `C`.
* `TauCeti.LSeries.setIntegral_Ioc_norm_sum_mul_rpow_le_mul_log`: if `‖f k‖ ≤ C` for every
  `k ≠ 0` and `1 ≤ x`, the partial-summation integrand at `s = 1` has
  `∫_{(1, x]} ‖A(⌊t⌋₊)‖ t⁻² dt ≤ C log x`.
* `TauCeti.LSeries.exists_differentiableOn_eq_LSeries_sub_div_of_isBigO`: if instead the partial
  sums are `κ n + O(n ^ r)` and `LSeries f` converges absolutely on `Re s > 1`, then
  `LSeries f s - κ / (s - 1)` continues holomorphically from `Re s > 1` to `Re s > r`. When
  `r < 1` this half-plane contains `s = 1`, so there `LSeries f` has at most a simple pole, at
  `s = 1`, with residue `κ`.
-/

public section

open Finset Filter MeasureTheory Complex Asymptotics

open scoped Topology

namespace TauCeti.LSeries

/-! ### The partial-summation integral -/

/-- **Holomorphy of the partial-summation integral.** If the partial sums
`∑ k ∈ Icc 1 n, f k` are `O(n ^ r)`, then
`s ↦ s * ∫ t in Set.Ioi 1, (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + 1))` is complex-differentiable
on the half-plane `r < Re s`.

By Mathlib's `LSeries_eq_mul_integral` this function agrees with `LSeries f` wherever the series
converges in that half-plane, so it is an analytic continuation of `LSeries f` to `Re s > r`. -/
theorem differentiableOn_mul_integral_of_isBigO (f : ℕ → ℂ) {r : ℝ}
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)))
      {s | r < s.re} :=
  differentiableOn_id.mul <|
    differentiableOn_integral_mul_cpow_of_isBigO one_pos hO.comp_natFloor_rpow

/-- If the partial sums `∑ k ∈ Icc 1 n, f k` are `O(n ^ r)`, the partial-summation integral
converges absolutely on the half-plane `r < Re s`. -/
theorem integrableOn_sum_mul_cpow_of_isBigO (f : ℕ → ℂ) {r : ℝ}
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) {s : ℂ} (hs : r < s.re) :
    IntegrableOn (fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) :=
  integrableOn_mul_cpow_of_isBigO one_pos
    ((locallyIntegrableOn_sum_Icc_natFloor f 1).mono_set (Set.Ici_subset_Ici.mpr zero_le_one))
    hO.comp_natFloor_rpow hs

/-- If the partial sums `∑ k ∈ Icc 1 n, f k` are `O(n ^ r)`, the log-weighted partial-summation
integral converges absolutely on the half-plane `r < Re s`. -/
theorem integrableOn_sum_mul_log_mul_cpow_of_isBigO (f : ℕ → ℂ) {r : ℝ}
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) {s : ℂ} (hs : r < s.re) :
    IntegrableOn
      (fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) :=
  integrableOn_mul_log_mul_cpow_of_isBigO one_pos
    ((locallyIntegrableOn_sum_Icc_natFloor f 1).mono_set (Set.Ici_subset_Ici.mpr zero_le_one))
    hO.comp_natFloor_rpow hs

/-- If the partial sums `∑ k ∈ Icc 1 n, f k` are `O(n ^ r)`, the derivative integrand
`t ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (1 - s * log t) * t ^ (-(s + 1))` appearing in
`hasDerivAt_mul_integral_of_isBigO` is integrable on `(1, ∞)` for `r < Re s`. -/
theorem integrableOn_sum_mul_one_sub_mul_log_mul_cpow_of_isBigO (f : ℕ → ℂ) {r : ℝ}
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) {s : ℂ} (hs : r < s.re) :
    IntegrableOn
      (fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (1 - s * Real.log t) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) := by
  refine ((integrableOn_sum_mul_cpow_of_isBigO f hO hs).sub
    ((integrableOn_sum_mul_log_mul_cpow_of_isBigO f hO hs).const_mul s)).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  ring

/-- **Derivative of the partial-summation continuation.** If the partial sums
`∑ k ∈ Icc 1 n, f k` are `O(n ^ r)`, then on the half-plane `r < Re s` the complex derivative of
`z ↦ z * ∫ t in Set.Ioi 1, (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(z + 1))` is
`∫ t in Set.Ioi 1, (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (1 - s * log t) * t ^ (-(s + 1))`. -/
theorem hasDerivAt_mul_integral_of_isBigO (f : ℕ → ℂ) {r : ℝ}
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) {s : ℂ} (hs : r < s.re) :
    HasDerivAt
      (fun z : ℂ ↦ z * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(z + 1)))
      (∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (1 - s * Real.log t) * (t : ℂ) ^ (-(s + 1))) s := by
  have hd := (hasDerivAt_id s).mul <| hasDerivAt_integral_mul_cpow_of_isBigO one_pos
    ((locallyIntegrableOn_sum_Icc_natFloor f 1).mono_set (Set.Ici_subset_Ici.mpr zero_le_one))
    hO.comp_natFloor_rpow hs
  refine hd.congr_deriv ?_
  rw [id_eq, one_mul, mul_neg, ← sub_eq_add_neg, ← integral_const_mul,
    ← integral_sub (integrableOn_sum_mul_cpow_of_isBigO f hO hs)
      ((integrableOn_sum_mul_log_mul_cpow_of_isBigO f hO hs).const_mul s)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- If partial sums are bounded by `C`, their partial-summation continuation has norm at most
`C * ‖s‖ / s.re` on `Re(s) > 0`. -/
theorem norm_mul_integral_le_of_bound (f : ℕ → ℂ) {C : ℝ}
    (hf : ∀ n, ‖∑ k ∈ Icc 1 n, f k‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    ‖s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) *
      (t : ℂ) ^ (-(s + 1))‖ ≤ C * ‖s‖ / s.re := by
  have h := norm_integral_mul_cpow_le_of_bound (g := fun t : ℝ ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, f k) one_pos
    (fun _ _ ↦ hf _) hs
  rw [Real.one_rpow, mul_one] at h
  rw [norm_mul, mul_comm C, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- If the partial sums `∑ k ∈ Icc 1 n, f k` are `O(n ^ r)`, their partial-summation continuation
has norm at most `C * ‖s‖ / (s.re - r)` on the half-plane `r < Re s`, for some `C`. -/
theorem exists_norm_mul_integral_le_of_isBigO (f : ℕ → ℂ) {r : ℝ}
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    ∃ C, ∀ s : ℂ, r < s.re →
      ‖s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1))‖ ≤
        C * ‖s‖ / (s.re - r) := by
  obtain ⟨C, hC, hbound⟩ := bound_of_isBigO_nat_atTop hO
  have hfloor {t : ℝ} (ht : 1 < t) : (⌊t⌋₊ : ℝ) ^ r ≤ 2 ^ |r| * t ^ r := by
    have ht₀ : 0 < t := zero_lt_one.trans ht
    rcases le_total 0 r with hr | hr
    · exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht₀.le) hr).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow one_le_two (abs_nonneg r)))
    · have h₁ : (1 : ℝ) ≤ ⌊t⌋₊ := mod_cast Nat.floor_pos.mpr ht.le
      have h₂ : t / 2 ≤ ⌊t⌋₊ := by linarith [Nat.lt_floor_add_one t]
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h₂ hr).trans_eq ?_
      rw [Real.div_rpow ht₀.le zero_le_two, abs_of_nonpos hr, Real.rpow_neg zero_le_two,
        div_eq_inv_mul]
  refine ⟨C * 2 ^ |r|, fun s hs ↦ ?_⟩
  -- apply the bound for a bounded function to `A(⌊t⌋₊) t ^ (-r)` at `s - r`
  have h := norm_integral_mul_cpow_le_of_bound (C := C * 2 ^ |r|) (s := s - r)
    (g := fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-r : ℂ)) one_pos
    (fun t (ht : 1 < t) ↦ ?_) (by simpa using hs)
  · rw [Real.one_rpow, mul_one, setIntegral_congr_fun (g := fun t : ℝ ↦
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1))) measurableSet_Ioi fun t (ht : 1 < t) ↦ by
        rw [mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne')]
        ring_nf, sub_re, ofReal_re] at h
    rw [norm_mul, mul_comm (C * _), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · have ht₀ : 0 < t := zero_lt_one.trans ht
    have hfl : (0 : ℝ) < ⌊t⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr ht.le)
    have hsum := hbound (Real.rpow_pos_of_pos hfl r).ne'
    rw [Real.norm_of_nonneg (by positivity)] at hsum
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht₀, neg_re, ofReal_re, Real.rpow_neg ht₀.le,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_assoc]
    exact hsum.trans (by gcongr; exact hfloor ht)

/-- If `‖f k‖ ≤ C` for every `k ≠ 0`, the partial sums `A(n) = ∑_{k=1}^n f k` satisfy
`‖A(⌊t⌋₊)‖ ≤ C t`, so `∫_{(1, x]} ‖A(⌊t⌋₊)‖ t⁻² dt ≤ C log x` for `1 ≤ x`. -/
theorem setIntegral_Ioc_norm_sum_mul_rpow_le_mul_log (f : ℕ → ℂ) {C : ℝ}
    (hf : ∀ k ≠ 0, ‖f k‖ ≤ C) {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Set.Ioc 1 x, ‖∑ k ∈ Icc 1 ⌊t⌋₊, f k‖ * t ^ (-2 : ℝ) ≤ C * Real.log x := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf 1 one_ne_zero)
  have hinv : IntegrableOn (fun t : ℝ ↦ C * t⁻¹) (Set.Ioc 1 x) := by
    refine Integrable.const_mul ?_ C
    exact (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc 1 x) ↦
      (zero_lt_one.trans_le ht.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  calc
    _ ≤ ∫ t in Set.Ioc 1 x, C * t⁻¹ := by
      refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _
        fun t ht ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht.1).le _)))
        hinv ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_))
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      -- Termwise, the partial sum up to `t` has norm at most `⌊t⌋₊ C ≤ C t`.
      have hsum : ‖∑ k ∈ Icc 1 ⌊t⌋₊, f k‖ ≤ C * t :=
        calc
          _ ≤ ∑ _k ∈ Icc 1 ⌊t⌋₊, C := (norm_sum_le _ _).trans
            (sum_le_sum fun k hk ↦ hf k (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hk).1))
          _ ≤ C * t := by
            simpa [mul_comm] using mul_le_mul_of_nonneg_left (Nat.floor_le ht0.le) hC
      calc
        _ ≤ C * t * t ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg ht0.le _)
        _ = C * t⁻¹ := by
          rw [Real.rpow_neg ht0.le, Real.rpow_two]
          field_simp
    _ = C * Real.log x := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hx,
        integral_inv_of_pos one_pos (by linarith), div_one]

/-- **Continuation of an L-series with its pole at `s = 1` removed.** If the partial sums
`∑ k ∈ Icc 1 n, f k` are `κ n + O(n ^ r)` and `LSeries f` converges absolutely on
`Re s > 1`, then there is a function holomorphic on the half-plane `Re s > r` that agrees with
`LSeries f s - κ / (s - 1)` on `Re s > 1`. When `r < 1`, so that the half-plane contains `s = 1`,
`LSeries f` therefore continues meromorphically to `Re s > r` with at most a simple pole, at
`s = 1`, of residue `κ`.

`TauCeti.exists_differentiableOn_eq_dedekindZeta_sub` is the Dedekind-zeta instance. -/
theorem exists_differentiableOn_eq_LSeries_sub_div_of_isBigO (f : ℕ → ℂ) (κ : ℂ) {r : ℝ}
    (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, f k - κ * n) =O[atTop] fun n ↦ (n : ℝ) ^ r)
    (hf : ∀ s : ℂ, 1 < s.re → LSeriesSummable f s) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | r < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = LSeries f s - κ / (s - 1) := by
  have hsum (n : ℕ) : ∑ k ∈ Icc 1 n, (f - κ • (1 : ℕ → ℂ)) k = ∑ k ∈ Icc 1 n, f k - κ * n := by
    simp [sum_sub_distrib, mul_comm]
  have hO' : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (f - κ • (1 : ℕ → ℂ)) k) =O[atTop]
      fun n ↦ (n : ℝ) ^ r := by
    simpa only [hsum] using hO
  -- Mathlib's integral representation needs a nonnegative exponent, so weaken `r` to `max r 0`.
  have hO₀ : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (f - κ • (1 : ℕ → ℂ)) k) =O[atTop]
      fun n ↦ (n : ℝ) ^ max r 0 := by
    refine hO'.trans <| .of_bound' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (mod_cast hn) (le_max_left r 0)
  -- Subtracting `κ` times the coefficients of the Riemann zeta function leaves partial sums
  -- `O(n ^ r)`, so the partial-summation integral of `f - κ` continues its `L`-series; add
  -- `κ (ζ(s) - 1/(s-1))`, which is entire (Mathlib's `riemannZeta₀`).
  -- The formula below is only used on `Re s > r`; elsewhere `G` is the required value itself.
  set F : ℂ → ℂ := fun s ↦ s * (∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Icc 1 ⌊t⌋₊, (f - κ • (1 : ℕ → ℂ)) k) * (t : ℂ) ^ (-(s + 1))) + κ * riemannZeta₀ s
    with hF
  have hdiff : DifferentiableOn ℂ F {s | r < s.re} :=
    (differentiableOn_mul_integral_of_isBigO _ hO').fun_add
      (differentiable_riemannZeta₀.const_mul _).differentiableOn
  refine ⟨fun s ↦ if r < s.re then F s else LSeries f s - κ / (s - 1),
    hdiff.congr fun s (hs : r < s.re) ↦ by simp only [hs, ↓reduceIte], fun s hs ↦ ?_⟩
  by_cases hrs : r < s.re
  swap
  · simp [hrs]
  have hs1 : LSeriesSummable (κ • (1 : ℕ → ℂ)) s :=
    LSeriesSummable.smul _ (LSeriesSummable_one_iff.mpr hs)
  have hs0 : s ≠ 1 := fun h ↦ by simp [h] at hs
  simp only [hrs, ↓reduceIte, hF]
  rw [← LSeries_eq_mul_integral _ (le_max_right r 0) (max_lt hrs (by linarith))
      ((hf s hs).sub hs1) hO₀,
    LSeries_sub (hf s hs) hs1, LSeries_smul, LSeries_one_eq_riemannZeta hs,
    riemannZeta_eq_inv_sub_add hs0]
  ring

end TauCeti.LSeries
