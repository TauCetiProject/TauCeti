/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# The series `∏ᵢ (1 - t ^ dᵢ)⁻¹` near `t = 1`

Let `d i` be finitely many natural numbers and let `f` be the formal inverse of
`∏ i, (1 - X ^ d i)` over the real numbers, so that no `d i` is zero. For `|t| < 1` the series
`f` converges at `t`, to `∏ i, (1 - t ^ d i)⁻¹`
(`PowerSeries.hasSum_coeff_mul_pow_of_mul_prod_one_sub_X_pow_eq_one`), and as `t` increases to `1`
this value has a pole whose order is the number of factors and whose leading coefficient is
`(∏ i, d i)⁻¹` (`Real.tendsto_one_sub_pow_card_mul_prod_inv_one_sub_pow`).

So the number of factors and the product of the exponents can be read off from the growth of the
coefficients of `f`. This is how the Hilbert series of a graded algebra determines ranks and
degrees.
-/

public section

open Filter Finset Topology

/-- Shifting a convergent real power series by `c` multiplies its value by `t ^ c`. -/
theorem HasSum.mul_pow_shift {a : ℕ → ℝ} {t α : ℝ} (h : HasSum (fun n ↦ a n * t ^ n) α)
    (c : ℕ) :
    HasSum (fun n ↦ (if c ≤ n then a (n - c) else 0) * t ^ n) (t ^ c * α) := by
  refine ((add_left_injective c).hasSum_iff fun n hn ↦ ?_).1 ?_
  · have : ¬c ≤ n := fun h ↦ hn ⟨n - c, Nat.sub_add_cancel h⟩
    simp [this]
  · refine (h.mul_left (t ^ c)).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring

/-- The series `∑ t ^ (p * k)` as a series over all exponents `n`. -/
theorem PowerSeries.hasSum_coeff_expand_mk_one_mul_pow {p : ℕ} (hp : p ≠ 0) {t : ℝ}
    (ht : |t| < 1) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.expand p hp (PowerSeries.mk 1)) * t ^ n)
      (1 - t ^ p)⁻¹ := by
  refine ((mul_right_injective₀ hp).hasSum_iff fun n hn ↦ ?_).1 ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd p hp _ fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩, zero_mul]
  · simpa [Function.comp_def, pow_mul] using
      hasSum_geometric_of_abs_lt_one (abs_pow t p ▸ pow_lt_one₀ (abs_nonneg t) ht hp)

/-- The Cauchy product of two power series converging absolutely at a real number `t`. -/
theorem PowerSeries.hasSum_coeff_mul_mul_pow {f g : PowerSeries ℝ} {t a b : ℝ}
    (hf : HasSum (fun n ↦ PowerSeries.coeff n f * t ^ n) a)
    (hg : HasSum (fun n ↦ PowerSeries.coeff n g * t ^ n) b) :
    HasSum (fun n ↦ PowerSeries.coeff n (f * g) * t ^ n) (a * b) := by
  have hf' : Summable fun n ↦ ‖PowerSeries.coeff n f • t ^ n‖ := by
    simpa only [smul_eq_mul, Real.norm_eq_abs] using hf.summable.abs
  have hg' : Summable fun n ↦ ‖PowerSeries.coeff n g • t ^ n‖ := by
    simpa only [smul_eq_mul, Real.norm_eq_abs] using hg.summable.abs
  have h := PowerSeries.hasSum_evalAt_of_summable_norm (f := f * g) (b := t)
    (PowerSeries.summable_norm_coeff_mul_smul_pow (f := f) (g := g) (b := t) hf' hg')
  rw [PowerSeries.evalAt_mul_of_summable_norm (f := f) (g := g) (b := t) hf' hg',
    PowerSeries.evalAt_def, PowerSeries.evalAt_def] at h
  simpa only [smul_eq_mul, hf.tsum_eq, hg.tsum_eq] using h

/-- The formal inverse `f` of `∏ i, (1 - X ^ d i)` converges on `(-1, 1)`, to
`∏ i, (1 - t ^ d i)⁻¹`. The hypothesis on `f` forces every `d i` to be positive. -/
theorem PowerSeries.hasSum_coeff_mul_pow_of_mul_prod_one_sub_X_pow_eq_one {ι : Type*} [Fintype ι]
    {d : ι → ℕ} {f : PowerSeries ℝ} (hf : f * ∏ i, (1 - PowerSeries.X ^ d i) = 1) {t : ℝ}
    (ht : |t| < 1) :
    HasSum (fun n ↦ PowerSeries.coeff n f * t ^ n) (∏ i, (1 - t ^ d i)⁻¹) := by
  classical
  have hd := PowerSeries.ne_zero_of_mul_prod_one_sub_X_pow_eq_one hf
  -- `f` is the product of the expanded geometric series.
  have hf' : f = ∏ i, PowerSeries.expand (d i) (hd i) (PowerSeries.mk 1) := by
    refine left_inv_eq_right_inv hf ?_
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ ↦ by
      rw [mul_comm, PowerSeries.expand_mk_one_mul_one_sub_X_pow]
  rw [hf']
  suffices h : ∀ s : Finset ι, HasSum (fun n ↦ PowerSeries.coeff n
      (∏ i ∈ s, PowerSeries.expand (d i) (hd i) (PowerSeries.mk 1 : PowerSeries ℝ)) * t ^ n)
      (∏ i ∈ s, (1 - t ^ d i)⁻¹) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ ?_
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact PowerSeries.hasSum_coeff_mul_mul_pow
      (PowerSeries.hasSum_coeff_expand_mk_one_mul_pow (hd i) ht) ih

/-- As `t` increases to `1`, the product `∏ i, (1 - t ^ d i)⁻¹` has a pole of order the number of
factors with leading coefficient `(∏ i, d i)⁻¹`. If some `d i` is zero, then the inverse of zero
being zero, both the product and the limit are `0`. -/
theorem Real.tendsto_one_sub_pow_card_mul_prod_inv_one_sub_pow {ι : Type*} [Fintype ι]
    (d : ι → ℕ) :
    Tendsto (fun t : ℝ ↦ (1 - t) ^ Fintype.card ι * ∏ i, (1 - t ^ d i)⁻¹) (𝓝[<] 1)
      (𝓝 (∏ i, (d i : ℝ))⁻¹) := by
  -- Each factor `(1 - t) / (1 - t ^ d)` is the inverse of the geometric sum `∑ k < d, t ^ k`.
  have h (i : ι) : Tendsto (fun t : ℝ ↦ (∑ k ∈ range (d i), t ^ k)⁻¹) (𝓝[<] 1)
      (𝓝 (d i : ℝ)⁻¹) := by
    obtain hi | hi := eq_or_ne (d i) 0
    · simp [hi]
    · have hc : Continuous fun t : ℝ ↦ ∑ k ∈ range (d i), t ^ k := by fun_prop
      have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at this
      exact this.inv₀ (Nat.cast_ne_zero.2 hi)
  rw [← prod_inv_distrib]
  refine (tendsto_finsetProd univ fun i _ ↦ h i).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 1 - t ≠ 0 := sub_ne_zero.2 (Set.mem_Iio.1 ht).ne'
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← mul_neg_geom_sum, mul_inv, mul_inv_cancel_left₀ ht']
