/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.LSeries.Continuity

/-!
# Vertical averages and half-line integrability of L-series

If a Dirichlet series `LSeries a` converges absolutely at `s : ℂ`, then weighting it along the
vertical line `s + i ℝ` by `N ^ (s + it)` (for `N ≠ 0`) and averaging over intervals `[u i, v i]`
whose length `v i - u i` tends to `+∞` extracts the `N`-th coefficient `a N`.

As an immediate consequence, an absolutely convergent Dirichlet series that is integrable on a
vertical half-line `(-∞, u]` must have `a N = 0` for every `N ≠ 0`. This supplies the vertical
uniqueness principle used when contour integrals of Dirichlet series fail to converge on a
half-line (for instance at negative arguments in Landau's iterated Perron identity).

## Main results

* `LSeriesSummable.tendsto_inv_mul_integral_natCast_cpow_mul_LSeries`: vertical-average
  coefficient extraction `((v i - u i) : ℂ)⁻¹ ∫ t in u i..v i, N ^ (s + it) * LSeries a (s + it)
  → a N` whenever `v i - u i → +∞`.
* `LSeriesSummable.apply_eq_zero_of_integrableOn_Iic`: an absolutely convergent Dirichlet series
  that is integrable on a vertical half-line `(-∞, u]` has `a N = 0` for every `N ≠ 0`.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Interval Real Topology

namespace LSeriesSummable

private lemma continuous_natCast_cpow_mul_term_vertical (a : ℕ → ℂ) (s : ℂ) {N : ℕ}
    (hN : N ≠ 0) (n : ℕ) :
    Continuous fun t : ℝ ↦ (N : ℂ) ^ (s + t * I) * LSeries.term a (s + t * I) n :=
  (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hN))).mul
    (TauCeti.LSeries.continuous_term_vertical a s n)

private theorem offDiag_average_tendsto_zero {a : ℕ → ℂ} {s : ℂ} {ι : Type*} {l : Filter ι}
    {u v : ι → ℝ} (huv : Tendsto (fun i ↦ v i - u i) l atTop) {M N : ℕ} (hN : N ≠ 0) :
    Tendsto (fun i ↦ ((v i - u i : ℝ) : ℂ)⁻¹ * ∫ t in u i..v i,
      ∑ n ∈ (Finset.range (M + 1)).erase N,
        (N : ℂ) ^ (s + t * I) * LSeries.term a (s + t * I) n) l (𝓝 0) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  set B : ℝ := ∑ n ∈ (Finset.range (M + 1)).erase N,
    ‖a n‖ * ((N : ℝ) / n) ^ s.re * (2 / |Real.log ((N : ℝ) / n)|)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have htop : Tendsto (fun i ↦ B / (v i - u i)) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp huv).const_mul B
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htop
  filter_upwards [huv.eventually (eventually_gt_atTop (0 : ℝ))] with i hT
  rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hT, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hT.le
  rw [intervalIntegral.integral_finsetSum fun n _ ↦
    (continuous_natCast_cpow_mul_term_vertical a s hN n).intervalIntegrable _ _]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn_ne : n ≠ N := (Finset.mem_erase.mp hn).1
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hdiv_pos : 0 < (N : ℝ) / n := div_pos hNpos hnpos
  have hdiv_ne : (N : ℝ) / n ≠ 1 := fun h ↦
    hn_ne (by exact_mod_cast ((div_eq_one_iff_eq hnpos.ne').mp h).symm)
  have hlog_ne : Real.log ((N : ℝ) / n) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hdiv_pos hdiv_ne
  have hterm (t : ℝ) : (N : ℂ) ^ (s + t * I) * LSeries.term a (s + t * I) n =
      (a n * (((N : ℝ) / n : ℝ) : ℂ) ^ s) *
        Complex.exp (((t * Real.log ((N : ℝ) / n) : ℝ) : ℂ) * I) := by
    rw [LSeries.term_of_ne_zero hn0, mul_div_left_comm, ← ofReal_natCast, ← ofReal_natCast,
      ← TauCeti.div_ofReal_cpow hnpos.le, ← ofReal_div,
      cpow_add _ _ (ofReal_ne_zero.mpr hdiv_pos.ne'), ← mul_assoc]
    congr 1
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hdiv_pos.ne'), ofReal_mul, ofReal_log hdiv_pos.le]
    congr 1
    ring
  simp_rw [hterm]
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul,
    norm_cpow_eq_rpow_re_of_pos hdiv_pos]
  exact mul_le_mul_of_nonneg_left
    (TauCeti.norm_integral_cexp_le_of_ne_zero hlog_ne (u i) (v i)) (by positivity)

private theorem LSeries_diag_average_decomp {a : ℕ → ℂ} {s : ℂ} {u v : ℝ} {M N : ℕ}
    (hN : N ≠ 0) (hNM : N ≤ M) (huv : u < v) :
    (((v - u : ℝ) : ℂ)⁻¹ * ∫ t in u..v, (N : ℂ) ^ (s + t * I) * LSeries a (s + t * I)) - a N =
      (((v - u : ℝ) : ℂ)⁻¹ * ∫ t in u..v, (N : ℂ) ^ (s + t * I) *
        (LSeries a (s + t * I) - ∑ n ∈ Finset.range (M + 1), LSeries.term a (s + t * I) n)) +
      (((v - u : ℝ) : ℂ)⁻¹ * ∫ t in u..v, ∑ n ∈ (Finset.range (M + 1)).erase N,
        (N : ℂ) ^ (s + t * I) * LSeries.term a (s + t * I) n) := by
  have hNmem : N ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hNM)
  have hT : v - u ≠ 0 := (sub_pos.mpr huv).ne'
  have hdiag : ((v - u : ℝ) : ℂ)⁻¹ * ∫ _t in u..v, a N = a N := by
    rw [intervalIntegral.integral_const, Complex.real_smul, ← mul_assoc,
      inv_mul_cancel₀ (ofReal_ne_zero.mpr hT), one_mul]
  have hpt (t : ℝ) : (N : ℂ) ^ (s + t * I) * LSeries a (s + t * I) - a N =
      (N : ℂ) ^ (s + t * I) *
        (LSeries a (s + t * I) - ∑ n ∈ Finset.range (M + 1), LSeries.term a (s + t * I) n) +
      ∑ n ∈ (Finset.range (M + 1)).erase N,
        (N : ℂ) ^ (s + t * I) * LSeries.term a (s + t * I) n := by
    rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ hNmem, LSeries.term_of_ne_zero hN,
      mul_sub, mul_add,
      mul_div_cancel₀ _ (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hN)))]
    ring
  have hI1 : IntervalIntegrable (fun t : ℝ ↦ (N : ℂ) ^ (s + t * I) * LSeries a (s + t * I))
      volume u v :=
    ((Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hN))).mul
      (TauCeti.LSeries.continuous_vertical a s)).intervalIntegrable u v
  have hsum_int (S : Finset ℕ) : IntervalIntegrable
      (fun t : ℝ ↦ ∑ n ∈ S, (N : ℂ) ^ (s + t * I) * LSeries.term a (s + t * I) n) volume u v :=
    (continuous_finsetSum S fun n _ ↦
      continuous_natCast_cpow_mul_term_vertical a s hN n).intervalIntegrable u v
  have hI2 : IntervalIntegrable (fun t : ℝ ↦ (N : ℂ) ^ (s + t * I) *
      (LSeries a (s + t * I) - ∑ n ∈ Finset.range (M + 1), LSeries.term a (s + t * I) n))
      volume u v := by
    convert hI1.sub (hsum_int (Finset.range (M + 1))) using 1
    ext t
    rw [mul_sub, Finset.mul_sum]
  conv_lhs => rw [← hdiag]
  rw [← mul_sub, ← intervalIntegral.integral_sub hI1 intervalIntegrable_const,
    intervalIntegral.integral_congr fun t _ ↦ hpt t,
    intervalIntegral.integral_add hI2 (hsum_int _), mul_add]

/-- **Vertical-average coefficient extraction for a Dirichlet series.** If `LSeries a` converges
absolutely at `s : ℂ`, then for every `N ≠ 0` and every family of intervals `[u i, v i]` whose
length `v i - u i` tends to `+∞`, the weighted averages
`((v i - u i) : ℂ)⁻¹ ∫ t in u i..v i, N ^ (s + it) * LSeries a (s + it)` tend to `a N`. -/
theorem tendsto_inv_mul_integral_natCast_cpow_mul_LSeries {a : ℕ → ℂ} {s : ℂ}
    (ha : LSeriesSummable a s) {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (huv : Tendsto (fun i ↦ v i - u i) l atTop) {N : ℕ} (hN : N ≠ 0) :
    Tendsto (fun i ↦ ((v i - u i : ℝ) : ℂ)⁻¹ * ∫ t in u i..v i,
        (N : ℂ) ^ (s + t * I) * LSeries a (s + t * I)) l (𝓝 (a N)) := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hNs : 0 < (N : ℝ) ^ s.re := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNpos) _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp ha.norm.hasSum.tendsto_sum_nat)
    (ε / (2 * (N : ℝ) ^ s.re)) (by positivity)
  set M : ℕ := max M₀ N
  have htail (t : ℝ) : ‖LSeries a (s + t * I) -
      ∑ n ∈ Finset.range (M + 1), LSeries.term a (s + t * I) n‖ ≤
      ε / (2 * (N : ℝ) ^ s.re) := by
    have hrem := eq_sub_of_add_eq' (ha.norm.sum_add_tsum_nat_add (M + 1))
    have hdist := hM₀ (M + 1) (by omega)
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (by rw [← hrem]; exact tsum_nonneg fun _ ↦ norm_nonneg _)] at hdist
    exact (ha.norm_LSeries_sub_sum_le (by simp) (M + 1)).trans hdist.le
  have hoff := Metric.tendsto_nhds.mp (offDiag_average_tendsto_zero (a := a) (s := s) (M := M)
    huv hN) (ε / 2) (by positivity)
  filter_upwards [huv.eventually (eventually_gt_atTop (0 : ℝ)), hoff] with i hT hi
  rw [dist_eq_norm, LSeries_diag_average_decomp hN (le_max_right M₀ N) (sub_pos.mp hT)]
  have h_off : ‖((v i - u i : ℝ) : ℂ)⁻¹ * ∫ t in u i..v i,
      ∑ n ∈ (Finset.range (M + 1)).erase N,
        (N : ℂ) ^ (s + t * I) * LSeries.term a (s + t * I) n‖ < ε / 2 := by
    simpa [dist_zero_right] using hi
  have h_tail : ‖((v i - u i : ℝ) : ℂ)⁻¹ * ∫ t in u i..v i, (N : ℂ) ^ (s + t * I) *
      (LSeries a (s + t * I) - ∑ n ∈ Finset.range (M + 1), LSeries.term a (s + t * I) n)‖ ≤
      ε / 2 := by
    rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hT, inv_mul_eq_div,
      div_le_iff₀ hT]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := u i) (b := v i)
      (C := ε / 2) (f := fun t : ℝ ↦ (N : ℂ) ^ (s + t * I) * (LSeries a (s + t * I) -
        ∑ n ∈ Finset.range (M + 1), LSeries.term a (s + t * I) n)) fun t _ ↦ by
      rw [norm_mul, norm_natCast_cpow_of_pos hNpos]
      simpa using (mul_le_mul_of_nonneg_left (htail t) hNs.le).trans_eq (by field_simp [hNs.ne'])
    rwa [abs_of_pos hT] at hb
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem norm_LSeries_weighted_average_le {a : ℕ → ℂ} {s : ℂ} {u T : ℝ} {N : ℕ}
    (hint : IntegrableOn (fun t : ℝ ↦ LSeries a (s + t * I)) (Iic u))
    (hN : N ≠ 0) (hT : 0 < T) :
    ‖(T : ℂ)⁻¹ * ∫ t in (u - T)..u, (N : ℂ) ^ (s + t * I) * LSeries a (s + t * I)‖ ≤
      (N : ℝ) ^ s.re * (∫ t in Iic u, ‖LSeries a (s + t * I)‖) / T := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hT, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hT.le
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpoint (t : ℝ) : ‖(N : ℂ) ^ (s + t * I) * LSeries a (s + t * I)‖ =
      (N : ℝ) ^ s.re * ‖LSeries a (s + t * I)‖ := by
    simp [norm_natCast_cpow_of_pos hNpos]
  simp_rw [hpoint, integral_const_mul]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint.norm ?_ ?_)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · exact Eventually.of_forall fun _ ht ↦ ht.2

/-- An absolutely convergent Dirichlet series that is integrable on a vertical half-line
`(-∞, u]` has `a N = 0` for every `N ≠ 0`. -/
theorem apply_eq_zero_of_integrableOn_Iic {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s)
    {u : ℝ} (hint : IntegrableOn (fun t : ℝ ↦ LSeries a (s + t * I)) (Iic u))
    {N : ℕ} (hN : N ≠ 0) : a N = 0 := by
  have havg : Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (u - T)..u,
      (N : ℂ) ^ (s + t * I) * LSeries a (s + t * I)) atTop (𝓝 (a N)) := by
    have huv : Tendsto (fun T : ℝ ↦ u - (u - T)) atTop atTop :=
      tendsto_id.congr fun T ↦ (sub_sub_cancel u T).symm
    simpa only [sub_sub_cancel] using
      ha.tendsto_inv_mul_integral_natCast_cpow_mul_LSeries (u := fun T ↦ u - T) (v := fun _ ↦ u)
        huv hN
  have hzero : Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (u - T)..u,
      (N : ℂ) ^ (s + t * I) * LSeries a (s + t * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have htop : Tendsto (fun T : ℝ ↦
        ((N : ℝ) ^ s.re * ∫ t in Iic u, ‖LSeries a (s + t * I)‖) / T) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_inv_atTop_zero.const_mul ((N : ℝ) ^ s.re * ∫ t in Iic u, ‖LSeries a (s + t * I)‖)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htop
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact norm_LSeries_weighted_average_le hint hN hT
  exact tendsto_nhds_unique havg hzero

end LSeriesSummable
