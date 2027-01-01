/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GeneratingFunction
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Endpoint moments of probability-generating functions

The left secants of the probability-generating function of a finite law converge at one to
its extended first moment. When the first moment is finite, the normalized quadratic remainder
approaches half the extended second factorial moment.
Within the closed unit disc of `ℝ` or `ℂ`, the generating function has the first moment as its
derivative at one (`TauCeti.Probability.hasDerivWithinAt_integral_pow_one`), and with a second
moment it has the corresponding quadratic expansion there
(`TauCeti.Probability.tendsto_integral_pow_quadratic_nhdsWithin_one`).

A measure on `ℕ`, not assumed finite, is a probability measure when its generating function is
`s + c (1 - s) ^ α + o((1 - s) ^ α)` as `s ↑ 1`, with `α > 0`
(`TauCeti.Probability.isProbabilityMeasure_of_tendsto_pgf_sub_div_rpow`). An exact formula near one
gives such an expansion (`TauCeti.Probability.tendsto_pgf_sub_div_rpow_of_pgf_eq`).

The endpoint arguments adapt the nonnegative coefficient calculations in Axiom Math's
[first-order Abel theorem][mean] and [second-order Abel converse][second].

[mean]: https://github.com/AxiomMath/BSDTamagawa/blob/5cdbc198a58eea13830614854ab60b7579f78112/BSDTamagawa/Analysis/PGFMean.lean#L42-L145
[second]: https://github.com/AxiomMath/BSDTamagawa/blob/5cdbc198a58eea13830614854ab60b7579f78112/BSDTamagawa/Analysis/PGFSecondDeriv.lean#L133-L244
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace TauCeti.Probability

private theorem eventually_left_one : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ico (0 : ℝ) 1 :=
  Ico_mem_nhdsLT zero_lt_one

private def geometric {R : Type*} [Ring R] (s : R) (k : ℕ) : R := ∑ j ∈ range k, s ^ j

private def quadraticGeometric {R : Type*} [Ring R] (s : R) (k : ℕ) : R :=
  ∑ j ∈ range k, geometric s j

private theorem quadraticGeometric_mul_sq {R : Type*} [CommRing R] (s : R) (k : ℕ) :
    (1 - s) ^ 2 * quadraticGeometric s k = s ^ k - 1 + k * (1 - s) := by
  induction k with
  | zero => simp [quadraticGeometric]
  | succ k hk =>
    have he : (1 - s) ^ 2 * geometric s k = (1 - s) * (1 - s ^ k) := by
      rw [pow_two, mul_assoc, geometric, mul_neg_geom_sum]
    rw [quadraticGeometric, sum_range_succ, mul_add, ← quadraticGeometric, hk, he,
      Nat.cast_succ, pow_succ s k]
    ring

private theorem geometric_nonneg {s : ℝ} (hs : -1 ≤ s) (k : ℕ) : 0 ≤ geometric s k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [geometric]
  · exact le_of_not_gt fun h ↦ by linarith [((geom_sum_neg_iff hk).mp h).2]

private theorem norm_geometric_le {𝕜 : Type*} [RCLike 𝕜] {s : 𝕜} (hs : ‖s‖ ≤ 1) (k : ℕ) :
    ‖geometric s k‖ ≤ k := by
  simpa [geometric] using norm_sum_le_of_le (range k) fun j _ ↦
    (norm_pow s j).trans_le (pow_le_one₀ (norm_nonneg s) hs)

private theorem geometric_le {s : ℝ} (hs : |s| ≤ 1) (k : ℕ) : geometric s k ≤ k :=
  (Real.le_norm_self _).trans (norm_geometric_le hs k)

private theorem quadraticGeometric_nonneg {s : ℝ} (hs : -1 ≤ s) (k : ℕ) :
    0 ≤ quadraticGeometric s k :=
  sum_nonneg fun j _ ↦ geometric_nonneg hs j

private theorem quadraticGeometric_one {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    quadraticGeometric (1 : 𝕜) k = (k.descFactorial 2 : 𝕜) / 2 := by
  simp only [quadraticGeometric, geometric, one_geom_sum]
  rw [← Nat.cast_sum, sum_range_id, ← Nat.choose_two_right, Nat.cast_choose_two,
    Nat.cast_descFactorial_two]

private theorem norm_quadraticGeometric_le {𝕜 : Type*} [RCLike 𝕜] {s : 𝕜} (hs : ‖s‖ ≤ 1)
    (k : ℕ) : ‖quadraticGeometric s k‖ ≤ quadraticGeometric (1 : ℝ) k := by
  refine norm_sum_le_of_le _ fun j _ ↦ ?_
  simpa only [geometric, one_geom_sum] using norm_geometric_le hs j

private theorem quadraticGeometric_le {s : ℝ} (hs : |s| ≤ 1) (k : ℕ) :
    quadraticGeometric s k ≤ quadraticGeometric 1 k :=
  (Real.le_norm_self _).trans (norm_quadraticGeometric_le hs k)

private theorem continuous_geometric {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    Continuous fun s : 𝕜 ↦ geometric s k := by
  unfold geometric
  fun_prop

private theorem continuous_quadraticGeometric {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    Continuous fun s : 𝕜 ↦ quadraticGeometric s k :=
  continuous_finsetSum _ fun j _ ↦ continuous_geometric j

private theorem geometric_le_inv_sub {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    geometric s k ≤ (1 - s)⁻¹ := by
  simpa only [geometric, Nat.Ico_zero_eq_range, pow_zero, one_div] using
    geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hs.1 hs.2

private theorem integrable_geometric (ν : Measure ℕ) [IsFiniteMeasure ν] {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : Integrable (geometric s) ν := by
  refine (integrable_const ((1 - s)⁻¹)).mono' (by fun_prop) (.of_forall fun k ↦ ?_)
  have hnonneg := geometric_nonneg (s := s) (by linarith [hs.1]) k
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using
    geometric_le_inv_sub hs k

private theorem integral_geometric_eq_secant {𝕜 : Type*} [RCLike 𝕜] (ν : Measure ℕ)
    [IsFiniteMeasure ν] {s : 𝕜} (hs : ‖s‖ ≤ 1) (hs1 : s ≠ 1) :
    ∫ k, geometric s k ∂ν = ((∫ k, (1 : 𝕜) ^ k ∂ν) - ∫ k, s ^ k ∂ν) / (1 - s) := by
  have hp {z : 𝕜} (hz : ‖z‖ ≤ 1) : Integrable (fun k : ℕ ↦ z ^ k) ν :=
    integrable_pow_of_norm_le_one aemeasurable_id' hz
  rw [eq_div_iff (sub_ne_zero.mpr hs1.symm), mul_comm, ← integral_const_mul,
    ← integral_sub (hp (by simp)) (hp hs)]
  simp only [geometric, mul_neg_geom_sum, one_pow]

/-- The nonnegative left secants of the PGF of a finite law converge to its extended mean. -/
theorem tendsto_ofReal_pgf_secant_nhdsLT_one (ν : Measure ℕ) [IsFiniteMeasure ν] :
    Tendsto (fun s ↦ ENNReal.ofReal ((pgf id ν 1 - pgf id ν s) / (1 - s)))
      (𝓝[<] 1) (𝓝 (∫⁻ k, (k : ℝ≥0∞) ∂ν)) := by
  have hlim : Tendsto (fun s ↦ ∫⁻ k, ENNReal.ofReal (geometric s k) ∂ν) (𝓝[<] 1)
      (𝓝 (∫⁻ k, (k : ℝ≥0∞) ∂ν)) := by
    refine tendsto_lintegral_countable_of_eventually_le ?_ fun k ↦ ?_
    · filter_upwards [eventually_left_one] with s hs k
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (geometric_le ((abs_of_nonneg hs.1).trans_le hs.2.le) k)
    · simpa only [geometric, one_geom_sum, ENNReal.ofReal_natCast] using ENNReal.tendsto_ofReal
        (((continuous_geometric k).tendsto 1).mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  filter_upwards [eventually_left_one] with s hs
  have hint := integrable_geometric ν hs
  have hnonneg := geometric_nonneg (s := s) (by linarith [hs.1])
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnonneg),
    integral_geometric_eq_secant ν ((abs_of_nonneg hs.1).trans_le hs.2.le) hs.2.ne]
  simp only [pgf_def, id_eq]

/-- The PGF of an offspring law of arbitrary finite mass has a finite left derivative at one
exactly when its first moment is finite. The derivative is that moment. -/
theorem hasDerivWithinAt_pgf_one_iff (ν : Measure ℕ) [IsFiniteMeasure ν] (m : ℝ) :
    HasDerivWithinAt (pgf id ν) m (Iio 1) 1 ↔
      0 ≤ m ∧ (∫⁻ k, (k : ℝ≥0∞) ∂ν) = ENNReal.ofReal m := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have he : (slope (pgf id ν) 1) = fun s ↦ (pgf id ν 1 - pgf id ν s) / (1 - s) := by
    ext s
    rw [slope_def_field, ← neg_sub (pgf id ν 1), ← neg_sub (1 : ℝ), neg_div_neg_eq]
  rw [he]
  have hlim := tendsto_ofReal_pgf_secant_nhdsLT_one ν
  have hnonneg : ∀ᶠ s in 𝓝[<] (1 : ℝ),
      0 ≤ (pgf id ν 1 - pgf id ν s) / (1 - s) := by
    filter_upwards [eventually_left_one] with s hs
    simp only [pgf_def, id_eq]
    rw [← integral_geometric_eq_secant ν ((abs_of_nonneg hs.1).trans_le hs.2.le) hs.2.ne]
    exact integral_nonneg (geometric_nonneg (by linarith [hs.1]))
  constructor
  · intro hm
    exact ⟨ge_of_tendsto hm hnonneg, tendsto_nhds_unique hlim (ENNReal.tendsto_ofReal hm)⟩
  · rintro ⟨hm, hmean⟩
    rw [hmean] at hlim
    have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlim
    rw [ENNReal.toReal_ofReal hm] at h
    refine h.congr' ?_
    filter_upwards [hnonneg] with s hs
    exact ENNReal.toReal_ofReal hs

private theorem integrable_quadraticGeometric {ν : Measure ℕ}
    (hk : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Integrable (quadraticGeometric s) ν := by
  refine (hk.mul_const ((1 - s)⁻¹)).mono' (by fun_prop) (.of_forall fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (quadraticGeometric_nonneg (by linarith [hs.1]) k)]
  calc
    quadraticGeometric s k ≤ ∑ j ∈ range k, (1 - s)⁻¹ :=
      sum_le_sum fun j _ ↦ geometric_le_inv_sub hs j
    _ = (k : ℝ) * (1 - s)⁻¹ := by simp

private theorem integral_quadraticGeometric_eq {𝕜 : Type*} [RCLike 𝕜] {ν : Measure ℕ}
    [IsFiniteMeasure ν] (hk : Integrable (fun k : ℕ ↦ (k : 𝕜)) ν) {s : 𝕜} (hs : ‖s‖ ≤ 1)
    (hs1 : s ≠ 1) :
    ∫ k, quadraticGeometric s k ∂ν =
      ((∫ k, s ^ k ∂ν) - ν.real univ + (∫ k : ℕ, (k : 𝕜) ∂ν) * (1 - s)) / (1 - s) ^ 2 := by
  have hp : Integrable (fun k : ℕ ↦ s ^ k) ν := integrable_pow_of_norm_le_one aemeasurable_id' hs
  have hsub : Integrable (fun k : ℕ ↦ s ^ k - 1) ν := hp.sub (integrable_const 1)
  rw [eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hs1.symm)), mul_comm, ← integral_const_mul]
  simp only [quadraticGeometric_mul_sq]
  rw [integral_add hsub (hk.mul_const _), integral_sub hp (integrable_const _),
    integral_mul_const, integral_const, RCLike.real_smul_eq_coe_mul, mul_one]

/-- The probability-generating function lies above its tangent at one on `[-1, 1]`, when the
first moment is finite. -/
theorem tangent_one_le_pgf {ν : Measure ℕ}
    (hk : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    pgf id ν 1 + (∫ k : ℕ, (k : ℝ) ∂ν) * (s - 1) ≤ pgf id ν s := by
  by_cases hfin : IsFiniteMeasure ν
  · rcases hs.2.lt_or_eq with hs' | rfl
    · have hn := integral_nonneg (μ := ν) (f := quadraticGeometric s)
        (quadraticGeometric_nonneg hs.1)
      rw [integral_quadraticGeometric_eq hk (abs_le.mpr hs) hs'.ne] at hn
      have hnum := (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hs'))).mp hn
      simp only [zero_mul, RCLike.ofReal_real_eq_id, id_eq] at hnum
      rw [pgf_one, pgf_def]
      simp only [id_eq]
      linarith
    · simp
  · have hp : ¬ Integrable (fun k : ℕ ↦ s ^ k) ν := by
      intro hi
      apply hfin
      apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
      refine (hi.norm.add hk).mono' (by fun_prop) (.of_forall fun k ↦ ?_)
      cases k with
      | zero => norm_num
      | succ k =>
        simp only [norm_one, Pi.add_apply, Nat.cast_succ]
        linarith [norm_nonneg (s ^ (k + 1)), Nat.cast_nonneg (α := ℝ) k]
    rw [pgf_one, measureReal_def, not_isFiniteMeasure_iff.mp hfin, ENNReal.toReal_top]
    simp only [pgf_def, id_eq]
    rw [integral_undef hp, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (integral_nonneg fun k ↦ Nat.cast_nonneg k)
      (sub_nonpos.mpr hs.2)

/-- The quadratic PGF remainder divided by `(1 - s)²` converges from the left to half the
extended second factorial moment, provided that the first moment is finite. -/
theorem tendsto_ofReal_pgf_quadratic_nhdsLT_one {ν : Measure ℕ} [IsFiniteMeasure ν]
    (hk : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) :
    Tendsto (fun s ↦ ENNReal.ofReal
      ((pgf id ν s - pgf id ν 1 + (∫ k : ℕ, (k : ℝ) ∂ν) * (1 - s)) / (1 - s) ^ 2))
      (𝓝[<] 1) (𝓝 ((∫⁻ k, (k.descFactorial 2 : ℝ≥0∞) ∂ν) / 2)) := by
  have he : (∫⁻ k, ENNReal.ofReal (quadraticGeometric 1 k) ∂ν) =
      (∫⁻ k, (k.descFactorial 2 : ℝ≥0∞) ∂ν) / 2 := by
    have hm : Measurable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ≥0∞)) := measurable_of_countable _
    simp only [quadraticGeometric_one, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    simp only [div_eq_mul_inv, lintegral_mul_const _ hm]
  rw [← he]
  have hlim : Tendsto (fun s ↦ ∫⁻ k, ENNReal.ofReal (quadraticGeometric s k) ∂ν) (𝓝[<] 1)
      (𝓝 (∫⁻ k, ENNReal.ofReal (quadraticGeometric 1 k) ∂ν)) := by
    refine tendsto_lintegral_countable_of_eventually_le ?_ fun k ↦ ?_
    · filter_upwards [eventually_left_one] with s hs k
      exact ENNReal.ofReal_le_ofReal
        (quadraticGeometric_le ((abs_of_nonneg hs.1).trans_le hs.2.le) k)
    · exact ENNReal.tendsto_ofReal
        (((continuous_quadraticGeometric k).tendsto 1).mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  filter_upwards [eventually_left_one] with s hs
  have hnonneg := quadraticGeometric_nonneg (s := s) (by linarith [hs.1])
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_quadraticGeometric hk hs)
    (.of_forall hnonneg),
    integral_quadraticGeometric_eq hk ((abs_of_nonneg hs.1).trans_le hs.2.le) hs.2.ne]
  simp only [pgf_one, RCLike.ofReal_real_eq_id, id_eq]
  simp only [pgf_def, id_eq]

private theorem eventually_norm_le_one_and_ne_one {𝕜 : Type*} [RCLike 𝕜] :
    ∀ᶠ w : 𝕜 in 𝓝[Metric.closedBall 0 1 \ {1}] 1, ‖w‖ ≤ 1 ∧ w ≠ 1 := by
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact ⟨mem_closedBall_zero_iff.mp hw.1, hw.2⟩

/-- **The derivative at one within the closed unit disc.** If a finite measure `ν` on `ℕ` has a
first moment, its generating function `w ↦ ∫ k, w ^ k ∂ν` has that moment as its derivative at `1`
within the closed unit disc of `𝕜 = ℝ` or `ℂ`. -/
theorem hasDerivWithinAt_integral_pow_one
    {𝕜 : Type*} [RCLike 𝕜] {ν : Measure ℕ} [IsFiniteMeasure ν]
    (hν : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) :
    HasDerivWithinAt (fun w : 𝕜 ↦ ∫ k, w ^ k ∂ν) (∫ k : ℕ, (k : 𝕜) ∂ν)
      (Metric.closedBall 0 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim : Tendsto (fun w : 𝕜 ↦ ∫ k, geometric w k ∂ν)
      (𝓝[Metric.closedBall 0 1 \ {1}] 1) (𝓝 (∫ k, geometric (1 : 𝕜) k ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
      (eventually_norm_le_one_and_ne_one.mono fun w hw ↦ .of_forall (norm_geometric_le hw.1)) hν
      (.of_forall fun k ↦ ((continuous_geometric k).tendsto 1).mono_left nhdsWithin_le_nhds)
  have hone (k : ℕ) : geometric (1 : 𝕜) k = k := one_geom_sum k
  simp only [hone] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_norm_le_one_and_ne_one] with w ⟨hw, hw1⟩
  rw [integral_geometric_eq_secant ν hw hw1, slope_def_field, ← neg_sub (∫ k, w ^ k ∂ν),
    ← neg_sub w, neg_div_neg_eq]

/-- **Second-order expansion at one on the closed unit disc.** For a finite measure `ν` on `ℕ`
with a second moment, the generating function `f w = ∫ k, w ^ k ∂ν` satisfies
`f w = f 1 - m (1 - w) + (c / 2) (1 - w) ^ 2 + o((1 - w) ^ 2)` as `w → 1` in the closed unit disc
of `𝕜 = ℝ` or `ℂ`, where `m` is the first moment and `c` the second factorial moment of `ν`. -/
theorem tendsto_integral_pow_quadratic_nhdsWithin_one
    {𝕜 : Type*} [RCLike 𝕜] {ν : Measure ℕ} [IsFiniteMeasure ν]
    (hν : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) :
    Tendsto (fun w : 𝕜 ↦
      ((∫ k, w ^ k ∂ν) - ν.real univ + (∫ k : ℕ, (k : 𝕜) ∂ν) * (1 - w)) / (1 - w) ^ 2)
      (𝓝[Metric.closedBall 0 1 \ {1}] 1) (𝓝 ((∫ k, (k.descFactorial 2 : 𝕜) ∂ν) / 2)) := by
  have hball := eventually_norm_le_one_and_ne_one (𝕜 := 𝕜)
  have hbound : Integrable (quadraticGeometric (1 : ℝ)) ν :=
    ((integrable_descFactorial_of_integrable_pow_natCast hν).div_const 2).congr
      (.of_forall fun k ↦ (quadraticGeometric_one k).symm)
  have hk : Integrable (fun k : ℕ ↦ (k : 𝕜)) ν := by
    refine hν.mono' (by fun_prop) (.of_forall fun k ↦ ?_)
    rw [RCLike.norm_natCast]
    exact_mod_cast Nat.le_self_pow two_ne_zero k
  have hlim : Tendsto (fun w : 𝕜 ↦ ∫ k, quadraticGeometric w k ∂ν)
      (𝓝[Metric.closedBall 0 1 \ {1}] 1) (𝓝 (∫ k, quadraticGeometric (1 : 𝕜) k ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
      (hball.mono fun w hw ↦ .of_forall (norm_quadraticGeometric_le hw.1)) hbound
      (.of_forall fun k ↦
        ((continuous_quadraticGeometric k).tendsto 1).mono_left nhdsWithin_le_nhds)
  simp only [quadraticGeometric_one, integral_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [hball] with w ⟨hw, hw1⟩
  exact integral_quadraticGeometric_eq hk hw hw1

/-! ### Power expansions at one -/

section PowerExpansion

variable {ν : Measure ℕ} {α c : ℝ}

/-- If the generating function of `ν` is exactly `s + (1 - s) ^ α / d` for `s < 1` close to `1`,
then it has the expansion `s + c (1 - s) ^ α + o((1 - s) ^ α)` as `s ↑ 1`, with `c = 1 / d`. -/
theorem tendsto_pgf_sub_div_rpow_of_pgf_eq {d : ℝ}
    (hν : ∀ᶠ s in 𝓝[<] (1 : ℝ), pgf id ν s = s + (1 - s) ^ α / d) :
    Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 (1 / d)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hν, self_mem_nhdsWithin] with s h hs
  have := (Real.rpow_pos_of_pos (sub_pos.2 hs) α).ne'
  rw [h, add_sub_cancel_left]
  field_simp

/-- A measure on `ℕ` whose generating function is `s + c (1 - s) ^ α + o((1 - s) ^ α)` as `s ↑ 1`,
with `α > 0`, is a probability measure. Finiteness need not be assumed: the generating function
tends to `1`, so its integrals converge near `1`, and their limit is the total mass. -/
theorem isProbabilityMeasure_of_tendsto_pgf_sub_div_rpow (hα : 0 < α)
    (hν : Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 c)) :
    IsProbabilityMeasure ν := by
  have hpow : Tendsto (fun s : ℝ ↦ (1 - s) ^ α) (𝓝[<] 1) (𝓝 0) :=
    (((continuous_sub_left 1).tendsto' 1 0 (sub_self 1)).rpow_const_nhds_zero hα).mono_left
      nhdsWithin_le_nhds
  have hzero : Tendsto (fun s ↦ pgf id ν s - s) (𝓝[<] 1) (𝓝 0) := by
    refine (by simpa using hν.mul hpow : Tendsto _ _ (𝓝 (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (sub_pos.2 hs) α).ne'
  have hone : Tendsto (pgf id ν) (𝓝[<] 1) (𝓝 1) := by
    simpa using hzero.add (tendsto_id.mono_left nhdsWithin_le_nhds)
  -- The lower integrals of `s ^ k` tend to the total mass.
  have hmass : Tendsto (fun s : ℝ ↦ ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂ν) (𝓝[<] 1)
      (𝓝 (∫⁻ _, 1 ∂ν)) := by
    refine tendsto_lintegral_countable_of_eventually_le ?_ fun k ↦ ?_
    · filter_upwards [eventually_left_one] with s hs k
      exact ENNReal.ofReal_le_one.2 (pow_le_one₀ hs.1 hs.2.le)
    · simpa using (ENNReal.tendsto_ofReal ((continuous_pow k).tendsto (1 : ℝ))).mono_left
        nhdsWithin_le_nhds
  rw [lintegral_one] at hmass
  refine ⟨tendsto_nhds_unique hmass ?_⟩
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.tendsto_ofReal hone).congr' ?_
  -- Where the generating function is not zero, `s ^ k` is integrable.
  filter_upwards [hone.eventually_ne one_ne_zero, eventually_left_one] with s hne hs
  rw [pgf_def] at hne ⊢
  exact ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero hne)
    (.of_forall fun k ↦ pow_nonneg hs.1 k)

end PowerExpansion

end TauCeti.Probability
