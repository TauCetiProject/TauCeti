/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Iterated
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.LSeries.Continuity
import TauCeti.NumberTheory.LSeries.VerticalAverage

/-!
# Landau's iterated Perron identity

For an integer `j ≥ 1`, an arithmetic function `a : ℕ → ℂ` whose Dirichlet series `LSeries a`
converges absolutely at `c > 0` (in particular whenever `c > max(abscissaOfAbsConv a, 0)`, by
`LSeriesSummable_of_abscissaOfAbsConv_lt_re`), and `0 ≤ x`, Landau's iterated Perron identity
evaluates the absolutely convergent vertical contour integral

`(2π)⁻¹ ∫ t : ℝ, LSeries a (c + it) * x ^ (c + it + j) / (s (s + 1) ⋯ (s + j))`

with `s = c + it` as

`(j!)⁻¹ ∑_{1 ≤ n ≤ x} a n * (x - n) ^ j = TauCeti.iteratedPerronSum a j x`.

For `0 ≤ x`, the shifted kernel `x ^ (c + it + j) / (ascPochhammer ℂ (j + 1)).eval (c + it)` is
integrable on every pole-free vertical line `c ∉ {0, -1, …, -j}`
(`TauCeti.integrable_cpow_add_natCast_div_ascPochhammer`), and for `0 < c` termwise integration
via `MeasureTheory.integral_tsum` reduces the contour integral to the scalar kernel evaluation
`TauCeti.integral_cpow_div_ascPochhammer`. Combining with Cauchy's formula for repeated
integration (`TauCeti.iteratedPerronSum_succ_eq_integral`) gives the single-integral form at
order `j + 1`.

For `x < 0`, the integrand is non-integrable unless `a n = 0` for all `n ≥ 1` (since
`‖x ^ (c + it + j)‖` grows like `e^{-πt}` as `t → -∞`, while any nonzero absolutely convergent
Dirichlet series fails to be integrable on a vertical half-line `(-∞, -T₀]` by
`LSeriesSummable.apply_eq_zero_of_integrableOn_Iic`). Consequently, the identity still holds for
all `x < 0` trivially with both sides equal to `0` (via Lean's Bochner integral convention
returning `0` on non-integrable functions).

## Main results

* `TauCeti.integrable_LSeries_mul_cpow_add_natCast_div_ascPochhammer`: absolute integrability on
  `ℝ` of `t ↦ LSeries a (c + it) * x ^ (c + it + j) / (ascPochhammer ℂ (j + 1)).eval (c + it)` on
  any pole-free line `c ∉ {0, -1, …, -j}` for `1 ≤ j` and `0 ≤ x`.
* `TauCeti.inv_mul_integral_LSeries_mul_cpow_add_natCast_div_ascPochhammer_eq_iteratedPerronSum`:
  Landau's iterated Perron identity matching `TauCeti.iteratedPerronSum a j x`.
* `TauCeti.inv_mul_integral_LSeries_mul_cpow_add_natCast_div_ascPochhammer`:
  the explicit weighted-sum form `(j!)⁻¹ ∑_{1 ≤ n ≤ x} a n * (x - n) ^ j`.
* `TauCeti.inv_mul_integral_LSeries_mul_cpow_add_natCast_div_ascPochhammer_eq_integral`:
  the single-integral Cauchy form at order `j + 1`.

## References

* E. Landau, *Handbuch der Lehre von der Verteilung der Primzahlen*, §17.
* K. S. Kedlaya, *Notes on analytic number theory*, §1.6, Exercise 1.6.6.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Interval Real Topology

namespace TauCeti

/-! ### Pole-free vertical integrability of the `LSeries` Landau integrand -/

/-- **Absolute integrability in Landau's iterated Perron formula**: for `1 ≤ j` and `0 ≤ x`, on
every pole-free line `c ∉ {0, -1, …, -j}`, `t ↦ LSeries a (c + it) * x ^ (c + it + j) /
(ascPochhammer ℂ (j + 1)).eval (c + it)` is integrable on `ℝ` (when `LSeriesSummable a c` fails,
`LSeries a` vanishes along the line). -/
theorem integrable_LSeries_mul_cpow_add_natCast_div_ascPochhammer (a : ℕ → ℂ) {j : ℕ} (hj : 1 ≤ j)
    {c x : ℝ} (hc : ∀ k : ℕ, k ≤ j → c ≠ -(k : ℝ)) (hx : 0 ≤ x) :
    Integrable fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) := by
  simp_rw [mul_div_assoc]
  by_cases h : LSeriesSummable a (c : ℂ)
  · exact (integrable_cpow_add_natCast_div_ascPochhammer j hj hc hx).bdd_mul
      (TauCeti.LSeries.continuous_vertical a (c : ℂ)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ h.norm_LSeries_le (by simp))
  · have hzero : (fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I) *
        ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))) = 0 := by
      ext t
      have hz : LSeries a ((c : ℂ) + t * I) = 0 :=
        LSeries.eq_zero_of_not_LSeriesSummable _ _ fun hs ↦
          h ((LSeriesSummable_iff_of_re_eq_re (by simp)).mp hs)
      simp [hz]
    rw [hzero]
    exact integrable_zero ℝ ℂ volume

/-! ### Landau's iterated Perron identity for `0 ≤ x` -/

private theorem lintegral_norm_term_mul_cpow_add_natCast_div_ascPochhammer_ne_top
    {a : ℕ → ℂ} {j : ℕ} {c x : ℝ} (ha : LSeriesSummable a (c : ℂ))
    (hk : Integrable fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + t * I + j) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) :
    ∑' n : ℕ, ∫⁻ t : ℝ, ‖LSeries.term a ((c : ℂ) + t * I) n *
      ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
        (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))‖ₑ ≠ ⊤ := by
  set I0 : ENNReal := ∫⁻ t : ℝ,
    ‖(x : ℂ) ^ ((c : ℂ) + t * I + j) / (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖ₑ
  have hI0 : I0 < ⊤ := hk.hasFiniteIntegral
  have hstep (n : ℕ) : ∫⁻ t : ℝ, ‖LSeries.term a ((c : ℂ) + t * I) n *
      ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
        (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))‖ₑ ≤
      ‖LSeries.term a (c : ℂ) n‖ₑ * I0 := by
    have hle (t : ℝ) : ‖LSeries.term a ((c : ℂ) + t * I) n *
        ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))‖ₑ ≤
        ‖LSeries.term a (c : ℂ) n‖ₑ *
          ‖(x : ℂ) ^ ((c : ℂ) + t * I + j) /
            (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖ₑ := by
      rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
      exact LSeries.norm_term_le_of_re_le_re a (by simp) n
    exact (lintegral_mono hle).trans_eq (lintegral_const_mul'' _ hk.aestronglyMeasurable.eNorm)
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ hI0
  have hfin : ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ₑ =
      ENNReal.ofReal (∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖) := by
    simp_rw [← ofReal_norm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ha.norm).symm
  rw [hfin]
  exact ENNReal.ofReal_lt_top

private theorem term_mul_cpow_add_natCast_div_ascPochhammer_eval {a : ℕ → ℂ} {j : ℕ} (hj : 1 ≤ j)
    {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (n : ℕ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries.term a ((c : ℂ) + t * I) n *
          ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
            (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) =
      if 1 ≤ n ∧ (n : ℝ) ≤ x then ((x - n) ^ j / (j.factorial : ℝ)) • a n else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hrew (t : ℝ) : LSeries.term a ((c : ℂ) + t * I) n *
      ((x : ℂ) ^ ((c : ℂ) + t * I + j) / (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) =
      (a n * (x : ℂ) ^ j) * (((x / n : ℝ) : ℂ) ^ ((c : ℂ) + t * I) /
        (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) := by
    rw [LSeries.term_of_ne_zero hn0, cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_natCast,
      ofReal_div, div_ofReal_cpow hnpos.le, ofReal_natCast]
    ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_cpow_div_ascPochhammer j hj hc (div_nonneg hx.le hnpos.le)]
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hxn : x / n ≠ 0 := div_ne_zero hx.ne' hnpos.ne'
  simp only [hxn, ↓reduceIte, hn1, true_and]
  have hcancel (z : ℂ) : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (a n * (x : ℂ) ^ j * (((2 * Real.pi : ℝ) : ℂ) * z)) = a n * (x : ℂ) ^ j * z := by
    field_simp [hπ]
  rw [hcancel]
  by_cases hnx : (n : ℝ) ≤ x
  · have hnn : 0 ≤ 1 - (x / n)⁻¹ := by
      rw [inv_div, sub_nonneg, div_le_one hx]
      exact hnx
    simp only [hnx, ↓reduceIte]
    rw [max_eq_left hnn, Complex.real_smul]
    push_cast
    rw [inv_div, ← mul_div_assoc, mul_assoc (a n), ← mul_pow, mul_sub, mul_one,
      mul_div_cancel₀ _ (ofReal_ne_zero.mpr hx.ne')]
    ring
  · have hle : 1 - (x / n)⁻¹ ≤ 0 := by
      rw [inv_div, sub_nonpos, one_le_div hx]
      exact (not_le.mp hnx).le
    simp only [hnx, ↓reduceIte]
    rw [max_eq_right hle, zero_pow (by omega), zero_div, ofReal_zero, mul_zero]

private theorem inv_mul_integral_LSeries_mul_cpow_add_natCast_div_ascPochhammer_of_nonneg
    {a : ℕ → ℂ} {j : ℕ} (hj : 1 ≤ j) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (ha : LSeriesSummable a (c : ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) =
      iteratedPerronSum a j x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · have hzero (t : ℝ) : LSeries a ((c : ℂ) + t * I) * ((0 : ℝ) : ℂ) ^ ((c : ℂ) + t * I + j) /
        (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) = 0 := by
      have hne : (c : ℂ) + t * I + j ≠ 0 :=
        ne_zero_of_re_pos (by simpa using (by positivity : (0 : ℝ) < c + j))
      rw [ofReal_zero, zero_cpow hne, mul_zero, zero_div]
    simp_rw [hzero]
    rw [integral_zero, mul_zero, iteratedPerronSum_eq_weighted_sum]
    simp
  have hk := integrable_cpow_add_natCast_div_ascPochhammer j hj (c := c)
    (fun k _ ↦ ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) k])) hxpos.le
  have htsum (t : ℝ) : LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) =
      ∑' n : ℕ, LSeries.term a ((c : ℂ) + t * I) n *
        ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) := by
    rw [mul_div_assoc, LSeries, ← tsum_mul_right]
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun t : ℝ ↦ LSeries.term a ((c : ℂ) + t * I) n *
      ((x : ℂ) ^ ((c : ℂ) + t * I + j) /
        (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))) :=
    (TauCeti.LSeries.continuous_term_vertical a (c : ℂ) n).aestronglyMeasurable.mul
      hk.aestronglyMeasurable
  simp_rw [htsum]
  rw [MeasureTheory.integral_tsum hmeas
      (lintegral_norm_term_mul_cpow_add_natCast_div_ascPochhammer_ne_top ha hk),
    ← tsum_mul_left]
  simp_rw [term_mul_cpow_add_natCast_div_ascPochhammer_eval hj hc hxpos]
  rw [iteratedPerronSum_eq_weighted_sum, tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
    have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff' (by omega)).mp hnx
    simp [hn1, hnx']
  · intro n hn
    simp only [Finset.mem_Icc, not_and, not_le] at hn
    split_ifs with h
    · exact False.elim (((Nat.floor_lt' (by omega)).mp (hn h.1)).not_ge h.2)
    · rfl

/-! ### Vanishing for `x < 0` via half-line non-integrability of `LSeries` -/

private theorem exists_norm_ascPochhammer_le_norm_cpow_of_neg {j : ℕ} {c x : ℝ}
    (hc : 0 < c) (hx : x < 0) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t ≤ -T₀,
      ‖(ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖ ≤
        ‖(x : ℂ) ^ ((c : ℂ) + t * I + j)‖ := by
  have hxpos : 0 < |x| ^ (c + j) := Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) _
  have hlim : Tendsto (fun u : ℝ ↦ (2 * u) ^ (j + 1) * Real.exp (-(Real.pi * u))) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (j + 1)).comp
      (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul ((2 / Real.pi) ^ (j + 1))
    rw [mul_zero] at h1
    refine h1.congr fun u ↦ ?_
    simp only [Function.comp_apply, id_eq]
    rw [div_pow, mul_pow, mul_pow]
    field_simp [Real.pi_ne_zero]
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hxpos))
  refine ⟨max T₀ (c + (j + 1 : ℕ)), le_max_of_le_right (by positivity), fun t ht ↦ ?_⟩
  have hu : c + (j + 1 : ℕ) ≤ -t := (le_max_right _ _).trans (by linarith)
  have hlt : (2 * (-t)) ^ (j + 1) * Real.exp (-(Real.pi * (-t))) < |x| ^ (c + j) :=
    hT₀ (-t) ((le_max_left _ _).trans (by linarith))
  have hnorm : ‖(c : ℂ) + t * I‖ + (j + 1 : ℕ) ≤ 2 * (-t) := by
    have h1 : ‖(c : ℂ) + t * I‖ ≤ c + (-t) := (norm_add_le _ _).trans_eq <| by
      simp [abs_of_pos hc, abs_of_nonpos (by linarith : t ≤ 0)]
    linarith
  have hpow : ‖(x : ℂ) ^ ((c : ℂ) + t * I + j)‖ = |x| ^ (c + j) * Real.exp (-(Real.pi * t)) := by
    rw [norm_cpow_of_ne_zero (ofReal_ne_zero.mpr hx.ne), Complex.arg_ofReal_of_neg hx]
    simp [Real.exp_neg, div_eq_mul_inv]
  rw [hpow]
  calc ‖(ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖
      ≤ (‖(c : ℂ) + t * I‖ + (j + 1 : ℕ)) ^ (j + 1) := norm_ascPochhammer_eval_le_pow _ _
    _ ≤ (2 * (-t)) ^ (j + 1) := pow_le_pow_left₀ (by positivity) hnorm _
    _ ≤ |x| ^ (c + j) * Real.exp (-(Real.pi * t)) := by
        have hmul := (mul_lt_mul_of_pos_right hlt (Real.exp_pos (-(Real.pi * t)))).le
        simpa [mul_assoc, ← Real.exp_add, mul_neg] using hmul

private theorem integrableOn_LSeries_Iic_of_integrable_neg {a : ℕ → ℂ} {j : ℕ} {c x : ℝ}
    (hc : 0 < c) (hx : x < 0)
    (hint : Integrable fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
      (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ IntegrableOn (fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I)) (Iic (-T₀)) := by
  obtain ⟨T₀, hT₀, hbound⟩ := exists_norm_ascPochhammer_le_norm_cpow_of_neg (j := j) hc hx
  refine ⟨T₀, hT₀, (hint.norm.integrableOn (s := Iic (-T₀))).mono'
    (TauCeti.LSeries.continuous_vertical a (c : ℂ)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ ?_)⟩
  have hden_pos : 0 < ‖(ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)‖ :=
    norm_pos_iff.mpr (ascPochhammer_eval_ne_zero_of_re_pos (by simp [hc]))
  rw [norm_div, norm_mul, le_div_iff₀ hden_pos]
  exact mul_le_mul_of_nonneg_left (hbound t (mem_Iic.mp ht)) (norm_nonneg _)

private theorem inv_mul_integral_LSeries_mul_cpow_add_natCast_div_ascPochhammer_of_neg
    {a : ℕ → ℂ} {j : ℕ} {c x : ℝ} (hc : 0 < c) (hx : x < 0) (ha : LSeriesSummable a (c : ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) =
      iteratedPerronSum a j x := by
  rw [iteratedPerronSum_eq_weighted_sum, Nat.floor_of_nonpos hx.le]
  simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]
  by_cases hint : Integrable fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I) *
      (x : ℂ) ^ ((c : ℂ) + t * I + j) / (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)
  · obtain ⟨T₀, _, hIic⟩ := integrableOn_LSeries_Iic_of_integrable_neg hc hx hint
    have hL (t : ℝ) : LSeries a ((c : ℂ) + t * I) = 0 := by
      rw [LSeries_congr (g := 0) (fun {n} hn ↦ ha.apply_eq_zero_of_integrableOn_Iic hIic hn),
        LSeries_zero]
      rfl
    simp [hL]
  · rw [integral_undef hint, mul_zero]

/-! ### Landau's iterated Perron identity -/

/-- **Landau's iterated Perron identity** (`TauCeti.iteratedPerronSum` form): for `1 ≤ j`,
`0 < c`, `LSeriesSummable a (c : ℂ)`, and any real `x`,
`(2π)⁻¹ ∫ t : ℝ, LSeries a (c + it) * x ^ (c + it + j) / (ascPochhammer ℂ (j + 1)).eval (c + it)`
equals `TauCeti.iteratedPerronSum a j x`. The integral converges absolutely for `0 ≤ x`; for
`x < 0` the integrand is non-integrable unless `a n = 0` for all `n ≥ 1`, so both sides vanish. -/
theorem inv_mul_integral_LSeries_mul_cpow_add_natCast_div_ascPochhammer_eq_iteratedPerronSum
    {a : ℕ → ℂ} {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) (x : ℝ)
    (ha : LSeriesSummable a (c : ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) =
      iteratedPerronSum a j x := by
  rcases le_or_gt 0 x with hx | hx
  · exact inv_mul_integral_LSeries_mul_cpow_add_natCast_div_ascPochhammer_of_nonneg hj hc hx ha
  · exact inv_mul_integral_LSeries_mul_cpow_add_natCast_div_ascPochhammer_of_neg hc hx ha

/-- **Landau's iterated Perron identity** (weighted-sum form): for `1 ≤ j`, `0 < c`,
`LSeriesSummable a (c : ℂ)`, and any real `x`,
`(2π)⁻¹ ∫ t : ℝ, LSeries a (c + it) * x ^ (c + it + j) / (ascPochhammer ℂ (j + 1)).eval (c + it)`
equals `(j!)⁻¹ ∑_{1 ≤ n ≤ x} a n * (x - n) ^ j`. The integral converges absolutely for `0 ≤ x`;
for `x < 0` both sides vanish. -/
theorem inv_mul_integral_LSeries_mul_cpow_add_natCast_div_ascPochhammer
    {a : ℕ → ℂ} {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) (x : ℝ)
    (ha : LSeriesSummable a (c : ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + j) /
          (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) =
      ((j.factorial : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x : ℂ) - n) ^ j := by
  rw [inv_mul_integral_LSeries_mul_cpow_add_natCast_div_ascPochhammer_eq_iteratedPerronSum
      hj hc x ha,
    iteratedPerronSum_eq_weighted_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- **Landau's iterated Perron identity** (Cauchy single-integral form): for `j : ℕ`, `0 < c`,
`LSeriesSummable a (c : ℂ)`, and any real `x`, the order-`(j + 1)` Landau contour integral equals
`∫ y in 0..x, ((x - y) ^ j / j!) • iteratedPerronSum a 0 y`. The integral converges absolutely
for `0 ≤ x`; for `x < 0` both sides vanish. -/
theorem inv_mul_integral_LSeries_mul_cpow_add_natCast_div_ascPochhammer_eq_integral
    {a : ℕ → ℂ} (j : ℕ) {c : ℝ} (hc : 0 < c) (x : ℝ)
    (ha : LSeriesSummable a (c : ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I + ((j + 1 : ℕ) : ℂ)) /
          (ascPochhammer ℂ (j + 2)).eval ((c : ℂ) + t * I) =
      ∫ y in (0 : ℝ)..x, ((x - y) ^ j / (j.factorial : ℝ)) • iteratedPerronSum a 0 y := by
  rw [inv_mul_integral_LSeries_mul_cpow_add_natCast_div_ascPochhammer_eq_iteratedPerronSum
    (Nat.succ_le_succ (Nat.zero_le j)) hc x ha, iteratedPerronSum_succ_eq_integral]

end TauCeti
