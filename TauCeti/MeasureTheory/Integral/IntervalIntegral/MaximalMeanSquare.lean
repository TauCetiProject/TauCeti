/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A maximal estimate from mean squares on an interval

A mean-square bound at the initial point and a decaying mean-square bound for the
integrands control how many primitives can exceed a power threshold anywhere on the
interval. The points where individual primitives exceed the threshold need not agree.
The estimate applies to families of truncated prime sums with piecewise constant integrands.
We normalize by the threshold before integration and use the norm of a finite `ℓ²` space,
so the bound is uniform in the right endpoint without a partition into dyadic intervals.
-/

public section

open MeasureTheory Set

namespace TauCeti

-- Separate the logarithm before integrating the majorant for the normalized increments.
private theorem sqrt_log_div_mul_rpow_neg_le {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ) :
    √(Real.log v / v) * v ^ (-(1 / 2 + τ : ℝ)) ≤
      √(1 / τ) * v ^ (-1 - τ / 2 : ℝ) := by
  calc
    _ ≤ √(v ^ (τ - 1) * (1 / τ)) * v ^ (-(1 / 2 + τ : ℝ)) := by
      gcongr
      rw [Real.rpow_sub hv, Real.rpow_one]
      calc
        Real.log v / v ≤ (v ^ τ / τ) / v :=
          div_le_div_of_nonneg_right (Real.log_le_rpow_div hv.le hτ) hv.le
        _ = v ^ τ / v * (1 / τ) := by ring
    _ = _ := by
      rw [mul_comm (v ^ (τ - 1)) _, Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow (v ^ (τ - 1)), ← Real.rpow_mul hv.le, mul_assoc,
        ← Real.rpow_add hv]
      congr 2
      ring

-- An estimate for all coordinatewise truncations of the normalized integrands at once.
private theorem sqrt_sum_truncated_sq_le {ι : Type*} [Fintype ι] {b c : ι → ℝ}
    {v τ A : ℝ} (hv : 0 < v) (hτ : 0 < τ) (hA : 0 ≤ A) (hb : ∀ i, 0 ≤ b i)
    (hbc : ∀ i, b i ≤ v ^ (-(1 / 2 + τ : ℝ)) * c i)
    (hc : ∑ i, c i ^ 2 ≤ A * (Real.log v / v)) :
    √(∑ i, b i ^ 2) ≤ (√A * √(1 / τ)) * v ^ (-1 - τ / 2 : ℝ) := by
  calc
    _ ≤ √((v ^ (-(1 / 2 + τ : ℝ))) ^ 2 * (A * (Real.log v / v))) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ i, (v ^ (-(1 / 2 + τ : ℝ)) * c i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hb i) (hbc i) 2
        _ = (v ^ (-(1 / 2 + τ : ℝ))) ^ 2 * ∑ i, c i ^ 2 := by
          simp_rw [mul_pow, Finset.mul_sum]
        _ ≤ _ := by gcongr
    _ = √A * (√(Real.log v / v) * v ^ (-(1 / 2 + τ : ℝ))) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hA]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sqrt_log_div_mul_rpow_neg_le hv hτ) (by positivity)

-- At a contributing coordinate the endpoint is at least the integration variable.
private theorem norm_indicator_rpow_neg_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y u v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ) (g : ℝ → E) :
    ‖(Ioc Y u).indicator (fun x ↦ u ^ (-(1 / 2 + τ : ℝ)) • g x) v‖ ≤
      v ^ (-(1 / 2 + τ : ℝ)) * ‖g v‖ := by
  by_cases h : v ∈ Ioc Y u
  · simp only [indicator_of_mem h, norm_smul, Real.norm_of_nonneg
      (Real.rpow_nonneg (hv.le.trans h.2) _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hv h.2 (by linarith)) (norm_nonneg _)
  · simp only [indicator_of_notMem h, norm_zero]
    positivity

-- Truncate each integrand at its own endpoint, then take the norm in the finite ℓ² space.
private theorem sqrt_sum_normalized_integral_sq_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y X τ A : ℝ} (hY : 0 < Y) (hτ : 0 < τ) (hA : 0 ≤ A)
    {u : ι → ℝ} (hu : ∀ i, u i ∈ Icc Y X) {g : ι → ℝ → E}
    (hg : ∀ i, IntegrableOn (g i) (Ioc Y X))
    (hmean : ∀ᵐ v ∂volume.restrict (Ioc Y X), ∑ i, ‖g i v‖ ^ 2 ≤ A * (Real.log v / v)) :
    √(∑ i, (‖∫ v in Y..u i, g i v‖ * (u i) ^ (-(1 / 2 + τ : ℝ))) ^ 2) ≤
      (√A * √(1 / τ)) * (Y ^ (-τ / 2 : ℝ) / (τ / 2)) := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [intervalIntegral, integral_of_not_completeSpace hE, sub_self, norm_zero, zero_mul,
      zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, Real.sqrt_zero]
    positivity
  let G (v : ℝ) : PiLp 2 (fun _ : ι ↦ E) := WithLp.toLp 2 fun i ↦
    (Ioc Y (u i)).indicator (fun x ↦ (u i) ^ (-(1 / 2 + τ : ℝ)) • g i x) v
  have hi (i : ι) : IntegrableOn (fun v ↦ G v i) (Ioc Y X) := by
    simp only [G, IntegrableOn, integrable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right (hu i).2)]
    exact Integrable.smul _ ((hg i).mono_set (Ioc_subset_Ioc_right (hu i).2))
  have he (i : ι) : (∫ v in Ioc Y X, G v) i =
      (u i) ^ (-(1 / 2 + τ : ℝ)) • ∫ v in Y..u i, g i v := by
    rw [eval_integral_piLp hi i]
    simp only [G]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right (hu i).2), integral_smul,
      intervalIntegral.integral_of_le (hu i).1]
  have hmajor (v : ℝ) (hv : v ∈ Ioc Y X) (hm : ∑ i, ‖g i v‖ ^ 2 ≤ A * (Real.log v / v)) :
      ‖G v‖ ≤ (√A * √(1 / τ)) * v ^ (-1 - τ / 2 : ℝ) := by
    have hv₀ := hY.trans hv.1
    rw [PiLp.norm_eq_of_L2]
    exact sqrt_sum_truncated_sq_le hv₀ hτ hA (fun _ ↦ norm_nonneg _)
      (fun i ↦ norm_indicator_rpow_neg_smul_le hv₀ hτ (g i)) hm
  have htail : IntegrableOn (fun v : ℝ ↦ v ^ (-1 - τ / 2 : ℝ)) (Ioi Y) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)
  calc
    _ = ‖∫ v in Ioc Y X, G v‖ := by
      rw [PiLp.norm_eq_of_L2]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hui : 0 ≤ u i := hY.le.trans (hu i).1
      rw [he, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hui _), mul_comm]
    _ ≤ ∫ v in Ioc Y X, ‖G v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in Ioc Y X, (√A * √(1 / τ)) * v ^ (-1 - τ / 2 : ℝ) := by
      refine integral_mono_ae (Integrable.of_eval_piLp hi).norm
        (IntegrableOn.mono_set (htail.const_mul _) Ioc_subset_Ioi_self) ?_
      filter_upwards [hmean, ae_restrict_mem measurableSet_Ioc] with v hm hv using hmajor v hv hm
    _ ≤ ∫ v in Ioi Y, (√A * √(1 / τ)) * v ^ (-1 - τ / 2 : ℝ) := by
      refine setIntegral_mono_set (htail.const_mul _) ?_ (Filter.Eventually.of_forall
        fun v hv ↦ Ioc_subset_Ioi_self hv)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv₀ := hY.trans hv
      positivity
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by positivity)]
      ring_nf

-- The common initial point pays just one factor of log, absorbed in one of the two powers.
private theorem initial_mul_rpow_neg_sq_le {Y τ : ℝ} (hY : 0 < Y) (hτ : 0 < τ) :
    Y * Real.log Y * (Y ^ (-(1 / 2 + τ : ℝ))) ^ 2 ≤ (1 / τ) * Y ^ (-τ) := by
  calc
    _ ≤ Y * (Y ^ τ / τ) * (Y ^ (-(1 / 2 + τ : ℝ))) ^ 2 := by
      gcongr
      exact Real.log_le_rpow_div hY.le hτ
    _ = (1 / τ) * ((Y ^ (1 : ℝ) * Y ^ τ) * (Y ^ (-(1 / 2 + τ : ℝ))) ^ 2) := by
      rw [Real.rpow_one]
      ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hY.le, ← Real.rpow_add hY, ← Real.rpow_add hY]
      congr 2
      push_cast
      ring

/-- Mean-square bound for power-normalized primitives evaluated at individually chosen points.
Only the initial values and the integrands need mean-square bounds. -/
theorem sum_norm_sq_mul_rpow_neg_le_of_mean_square {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y X τ A : ℝ}
    (hY : 0 < Y) (hτ : 0 < τ) (hA : 0 ≤ A) {u : ι → ℝ} (hu : ∀ i, u i ∈ Icc Y X)
    {z : ι → E} {g : ι → ℝ → E} (hg : ∀ i, IntegrableOn (g i) (Ioc Y X))
    (hz : ∑ i, ‖z i‖ ^ 2 ≤ A * (Y * Real.log Y))
    (hmean : ∀ᵐ v ∂volume.restrict (Ioc Y X), ∑ i, ‖g i v‖ ^ 2 ≤ A * (Real.log v / v)) :
    ∑ i, (‖z i + ∫ v in Y..u i, g i v‖ * (u i) ^ (-(1 / 2 + τ : ℝ))) ^ 2 ≤
      2 * (1 / τ + (1 / τ) / (τ / 2) ^ 2) * A * Y ^ (-τ) := by
  let p : ℝ := -(1 / 2 + τ)
  have hp : p ≤ 0 := by dsimp [p]; linarith
  have hinc := sqrt_sum_normalized_integral_sq_le hY hτ hA hu hg hmean
  have hinc' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hinc 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hinc'
  have hinc'' : ∑ i, (‖∫ v in Y..u i, g i v‖ * (u i) ^ p) ^ 2 ≤
      ((1 / τ) / (τ / 2) ^ 2) * A * Y ^ (-τ) := by
    refine hinc'.trans_eq ?_
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hA, Real.sq_sqrt (by positivity),
      ← Real.rpow_mul_natCast hY.le]
    norm_num
    ring
  calc
    _ ≤ ∑ i, 2 * ((‖z i‖ * Y ^ p) ^ 2 + (‖∫ v in Y..u i, g i v‖ * (u i) ^ p) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ le_trans ?_ add_sq_le
      have hui : 0 ≤ u i := hY.le.trans (hu i).1
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ (‖z i‖ + ‖∫ v in Y..u i, g i v‖) * (u i) ^ p :=
          mul_le_mul_of_nonneg_right (norm_add_le ..) (by positivity)
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hY (hu i).1 hp) (norm_nonneg _)) le_rfl
    _ = 2 * ((Y ^ p) ^ 2 * (∑ i, ‖z i‖ ^ 2) +
        ∑ i, (‖∫ v in Y..u i, g i v‖ * (u i) ^ p) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow]
      ring
    _ ≤ _ := by
      have hinit := mul_le_mul_of_nonneg_right hz (sq_nonneg (Y ^ p))
      have hscale := mul_le_mul_of_nonneg_left (initial_mul_rpow_neg_sq_le hY hτ) hA
      dsimp [p] at hinit ⊢
      linarith

/-- A maximal mean-square estimate. If the initial values on `P` and the integrands have the
indicated mean-square bounds, the number of indices whose primitive exceeds
`y^(1/2 + τ) / 2` anywhere in `[Y, X]` is at most
`8 * (1 / τ + (1 / τ) / (τ / 2)^2) * M * Y^(-τ) * #P`. -/
theorem card_exists_norm_gt_rpow_of_mean_square {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Finset ι)
    {Y X τ M : ℝ} (hY : 0 < Y) (hτ : 0 < τ) (hM : 0 ≤ M) {f g : ι → ℝ → E}
    (hg : ∀ i ∈ P, IntegrableOn (g i) (Ioc Y X))
    (hf : ∀ i ∈ P, ∀ y ∈ Icc Y X, f i y = f i Y + ∫ v in Y..y, g i v)
    (hinit : ∑ i ∈ P, ‖f i Y‖ ^ 2 ≤ M * (P.card : ℝ) * (Y * Real.log Y))
    (hmean : ∀ᵐ v ∂volume.restrict (Ioc Y X),
      ∑ i ∈ P, ‖g i v‖ ^ 2 ≤ M * (P.card : ℝ) * (Real.log v / v)) :
    letI := Classical.propDecidable
    ((P.filter fun i ↦ ∃ y ∈ Icc Y X, y ^ (1 / 2 + τ : ℝ) / 2 < ‖f i y‖).card : ℝ) ≤
      8 * (1 / τ + (1 / τ) / (τ / 2) ^ 2) * M * Y ^ (-τ) * (P.card : ℝ) := by
  classical
  let B := P.filter fun i ↦ ∃ y ∈ Icc Y X, y ^ (1 / 2 + τ : ℝ) / 2 < ‖f i y‖
  have hB (i : B) := (Finset.mem_filter.mp i.property).1
  have hex (i : B) := (Finset.mem_filter.mp i.property).2
  choose u hu ht using hex
  have hsub (a : ι → ℝ) (ha : ∀ i ∈ P, 0 ≤ a i) : ∑ i : B, a i ≤ ∑ i ∈ P, a i := by
    rw [Finset.sum_coe_sort]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦ ha i hi
  have hbound := sum_norm_sq_mul_rpow_neg_le_of_mean_square hY hτ
    (mul_nonneg hM (Nat.cast_nonneg _)) hu (z := fun i : B ↦ f i Y) (g := fun i : B ↦ g i)
    (fun i ↦ hg i (hB i)) ((hsub _ fun _ _ ↦ sq_nonneg _).trans hinit)
    (hmean.mono fun _ hv ↦ (hsub _ fun _ _ ↦ sq_nonneg _).trans hv)
  have hpoint (i : B) : (1 / 2 : ℝ) ^ 2 ≤
      (‖f i Y + ∫ v in Y..u i, g i v‖ * (u i) ^ (-(1 / 2 + τ : ℝ))) ^ 2 := by
    have hpos : 0 < u i := hY.trans_le (hu i).1
    have h := mul_le_mul_of_nonneg_right (ht i).le
      (Real.rpow_nonneg hpos.le (-(1 / 2 + τ : ℝ)))
    rw [div_mul_eq_mul_div, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero,
      hf i (hB i) _ (hu i)] at h
    exact pow_le_pow_left₀ (by norm_num) h 2
  have hcount := Finset.sum_le_sum (s := (Finset.univ : Finset B)) fun i _ ↦ hpoint i
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe] at hcount
  linear_combination 4 * hcount + 4 * hbound

end TauCeti
