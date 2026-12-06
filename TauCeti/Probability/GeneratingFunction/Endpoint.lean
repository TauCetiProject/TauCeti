/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GeneratingFunction
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Endpoint moments of probability-generating functions

The left secants of the probability-generating function of a finite law converge at one to
its extended first moment. Its second derivatives and its normalized quadratic remainder
approach the extended second factorial moment and half that moment, respectively.

The secant and second-derivative arguments adapt the nonnegative coefficient calculations
in Axiom Math's [first-order Abel theorem][mean] and [second-order Abel converse][second].

[mean]: https://github.com/AxiomMath/BSDTamagawa/blob/5cdbc198a58eea13830614854ab60b7579f78112/BSDTamagawa/Analysis/PGFMean.lean#L42-L145
[second]: https://github.com/AxiomMath/BSDTamagawa/blob/5cdbc198a58eea13830614854ab60b7579f78112/BSDTamagawa/Analysis/PGFSecondDeriv.lean#L133-L244
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace TauCeti.Probability

private theorem tendsto_lintegral_nat_of_eventually_le {ν : Measure ℕ}
    {ι : Type*} {l : Filter ι} {f : ι → ℕ → ℝ≥0∞} {g : ℕ → ℝ≥0∞}
    (hle : ∀ᶠ i in l, ∀ k, f i k ≤ g k)
    (ht : ∀ k, Tendsto (fun i ↦ f i k) l (𝓝 (g k))) :
    Tendsto (fun i ↦ ∫⁻ k, f i k ∂ν) l (𝓝 (∫⁻ k, g k ∂ν)) := by
  simp only [lintegral_countable']
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [tsum_eq_iSup_sum, lt_iSup_iff] at ha
    obtain ⟨s, hs⟩ := ha
    have hlim : Tendsto (fun i ↦ ∑ k ∈ s, f i k * ν {k}) l
        (𝓝 (∑ k ∈ s, g k * ν {k})) := by
      refine tendsto_finsetSum s fun k _ ↦ ?_
      by_cases hg : g k = 0
      · rw [hg, zero_mul]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hle] with i hi
        rw [show f i k = 0 from nonpos_iff_eq_zero.mp (hg ▸ hi k), zero_mul]
      · exact ENNReal.Tendsto.mul_const (ht k) (Or.inl hg)
    filter_upwards [hlim.eventually (lt_mem_nhds hs)] with i hi
    exact hi.trans_le (sum_le_tsum s)
  · filter_upwards [hle] with i hi
    exact lt_of_le_of_lt (tsum_le_tsum fun k ↦ by gcongr; exact hi k) hb

private theorem tendsto_left_one : Tendsto (fun s : ℝ ↦ s) (𝓝[<] 1) (𝓝 1) :=
  tendsto_id'.2 nhdsWithin_le_nhds

private theorem eventually_left_one : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ico (0 : ℝ) 1 :=
  Ico_mem_nhdsLT zero_lt_one

private theorem secondFactorial_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * (k - 1) := by
  cases k with
  | zero => simp
  | succ k => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity

/-- The nonnegative second derivative of a finite law's PGF tends to its extended second
factorial moment from the left at one, even when this moment is infinite. -/
theorem tendsto_ofReal_deriv_deriv_pgf_nhdsLT_one (ν : Measure ℕ) [IsFiniteMeasure ν] :
    Tendsto (fun s ↦ ENNReal.ofReal (deriv (deriv (pgf id ν)) s)) (𝓝[<] 1)
      (𝓝 (∫⁻ k, ENNReal.ofReal ((k : ℝ) * (k - 1)) ∂ν)) := by
  let w (k : ℕ) : ℝ := (k : ℝ) * (k - 1)
  have hlim : Tendsto (fun s ↦ ∫⁻ k, ENNReal.ofReal (w k * s ^ k) ∂ν) (𝓝[<] 1)
      (𝓝 (∫⁻ k, ENNReal.ofReal (w k) ∂ν)) := by
    refine tendsto_lintegral_nat_of_eventually_le ?_ fun k ↦ ?_
    · filter_upwards [eventually_left_one] with s hs k
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (secondFactorial_nonneg k)
        (pow_le_one₀ hs.1 hs.2.le))
    · simpa only [one_pow, mul_one] using ENNReal.tendsto_ofReal
        ((tendsto_left_one.pow k).const_mul (w k))
  have hden : Tendsto (fun s ↦ ENNReal.ofReal (s ^ 2)) (𝓝[<] 1) (𝓝 1) := by
    simpa only [one_pow, ENNReal.ofReal_one] using ENNReal.tendsto_ofReal (tendsto_left_one.pow 2)
  have hdiv := ENNReal.Tendsto.div hlim (Or.inr one_ne_zero) hden (Or.inl ENNReal.one_ne_top)
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  have hball : ‖s‖ₑ < (1 : ℝ≥0∞) := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs, abs_of_pos hs.1]
    exact hs.2
  have hseries := (hasFPowerSeriesOnBall_pgf ν).hasSum_sq_mul_deriv_deriv_ofScalars hball
  have hterms (k : ℕ) : 0 ≤ w k * ν.real {k} * s ^ k :=
    mul_nonneg (mul_nonneg (secondFactorial_nonneg k) measureReal_nonneg) (pow_nonneg hs.1.le _)
  have hval : ENNReal.ofReal (s ^ 2 * deriv (deriv (pgf id ν)) s) =
      ∫⁻ k, ENNReal.ofReal (w k * s ^ k) ∂ν := by
    rw [lintegral_countable', ← hseries.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg hterms hseries.summable]
    refine tsum_congr fun k ↦ ?_
    rw [mul_right_comm, ENNReal.ofReal_mul (mul_nonneg (secondFactorial_nonneg k)
      (pow_nonneg hs.1.le _)), ofReal_measureReal (measure_ne_top _ _)]
  rw [← hval, ENNReal.ofReal_mul (sq_nonneg _), mul_comm,
    ENNReal.mul_div_cancel_right ((ENNReal.ofReal_pos.mpr (pow_pos hs.1 _)).ne')
      ENNReal.ofReal_ne_top]

private def geometric (s : ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, s ^ j

private def quadraticGeometric (s : ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, geometric s j

private theorem geometric_mul_sub (s : ℝ) (k : ℕ) :
    (1 - s) * geometric s k = 1 - s ^ k := by
  rw [geometric, mul_comm, geom_sum_mul_neg]

private theorem quadraticGeometric_mul_sq (s : ℝ) (k : ℕ) :
    (1 - s) ^ 2 * quadraticGeometric s k = s ^ k - 1 + k * (1 - s) := by
  induction k with
  | zero => simp [quadraticGeometric]
  | succ k hk =>
    have he : (1 - s) ^ 2 * geometric s k = (1 - s) * (1 - s ^ k) := by
      rw [pow_two, mul_assoc, geometric_mul_sub]
    rw [quadraticGeometric, sum_range_succ, mul_add, ← quadraticGeometric, hk, he,
      Nat.cast_succ, pow_succ s k]
    ring

private theorem geometric_nonneg {s : ℝ} (hs : -1 ≤ s) (k : ℕ) : 0 ≤ geometric s k := by
  by_cases hn : 0 ≤ s
  · exact sum_nonneg fun _ _ ↦ pow_nonneg hn _
  · have hs' : s < 1 := (lt_of_not_ge hn).trans zero_lt_one
    have hp : s ^ k ≤ 1 := (le_abs_self _).trans (by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hs, hs'.le⟩))
    have hmul : 0 ≤ (1 - s) * geometric s k := by
      rw [geometric_mul_sub]
      exact sub_nonneg.mpr hp
    exact nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hs')

private theorem geometric_le {s : ℝ} (hs : |s| ≤ 1) (k : ℕ) :
    geometric s k ≤ k := by
  calc
    geometric s k ≤ ∑ _j ∈ range k, (1 : ℝ) :=
      sum_le_sum fun j _ ↦ (le_abs_self (s ^ j)).trans (by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hs)
    _ = k := by simp

private theorem quadraticGeometric_nonneg {s : ℝ} (hs : -1 ≤ s) (k : ℕ) :
    0 ≤ quadraticGeometric s k :=
  sum_nonneg fun j _ ↦ geometric_nonneg hs j

private theorem geometric_one (k : ℕ) : geometric 1 k = k := by simp [geometric]

private theorem quadraticGeometric_one (k : ℕ) :
    quadraticGeometric 1 k = (k : ℝ) * (k - 1) / 2 := by
  simp only [quadraticGeometric, geometric_one]
  induction k with
  | zero => simp
  | succ k hk => rw [sum_range_succ, hk, Nat.cast_succ]; ring

private theorem quadraticGeometric_le {s : ℝ} (hs : |s| ≤ 1) (k : ℕ) :
    quadraticGeometric s k ≤ quadraticGeometric 1 k := by
  exact sum_le_sum fun j _ ↦ geometric_one j ▸ geometric_le hs j

private theorem continuous_geometric (k : ℕ) : Continuous fun s ↦ geometric s k := by
  unfold geometric
  fun_prop

private theorem continuous_quadraticGeometric (k : ℕ) :
    Continuous fun s ↦ quadraticGeometric s k :=
  continuous_finsetSum _ fun j _ ↦ continuous_geometric j

private theorem geometric_le_inv_sub {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    geometric s k ≤ (1 - s)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hs.2), mul_comm, geometric_mul_sub]
  exact sub_le_self _ (pow_nonneg hs.1 _)

private theorem integrable_geometric (ν : Measure ℕ) [IsFiniteMeasure ν] {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : Integrable (geometric s) ν := by
  refine (integrable_const ((1 - s)⁻¹)).mono' (by fun_prop) (.of_forall fun k ↦ ?_)
  have hnonneg := geometric_nonneg (s := s) (by linarith [hs.1]) k
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using
    geometric_le_inv_sub hs k

private theorem integral_geometric_eq_secant (ν : Measure ℕ) [IsFiniteMeasure ν] {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) :
    (∫ k, geometric s k ∂ν) = (pgf id ν 1 - pgf id ν s) / (1 - s) := by
  have hp := integrable_pow_of_abs_le_one (μ := ν) (X := id) aemeasurable_id
    (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
  apply (eq_div_iff (sub_ne_zero.mpr hs.2.ne')).2
  rw [mul_comm, ← integral_const_mul]
  simp only [geometric_mul_sub, pgf_def, one_pow, id_eq]
  exact integral_sub (integrable_const _) hp

/-- The nonnegative left secants of the PGF of a finite law converge to its extended mean. -/
theorem tendsto_ofReal_pgf_secant_nhdsLT_one (ν : Measure ℕ) [IsFiniteMeasure ν] :
    Tendsto (fun s ↦ ENNReal.ofReal ((pgf id ν 1 - pgf id ν s) / (1 - s)))
      (𝓝[<] 1) (𝓝 (∫⁻ k, (k : ℝ≥0∞) ∂ν)) := by
  have hlim : Tendsto (fun s ↦ ∫⁻ k, ENNReal.ofReal (geometric s k) ∂ν) (𝓝[<] 1)
      (𝓝 (∫⁻ k, (k : ℝ≥0∞) ∂ν)) := by
    refine tendsto_lintegral_nat_of_eventually_le ?_ fun k ↦ ?_
    · filter_upwards [eventually_left_one] with s hs k
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (geometric_le ((abs_of_nonneg hs.1).trans_le hs.2.le) k)
    · simpa only [geometric_one, ENNReal.ofReal_natCast] using ENNReal.tendsto_ofReal
        (((continuous_geometric k).tendsto 1).mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  filter_upwards [eventually_left_one] with s hs
  have hint := integrable_geometric ν hs
  have hnonneg := geometric_nonneg (s := s) (by linarith [hs.1])
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnonneg),
    integral_geometric_eq_secant ν hs]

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
    rw [← integral_geometric_eq_secant ν hs]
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

private theorem integral_quadraticGeometric_eq {ν : Measure ℕ} [IsFiniteMeasure ν]
    (hk : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {s : ℝ} (hs : s ∈ Ico (-1 : ℝ) 1) :
    (∫ k, quadraticGeometric s k ∂ν) =
      (pgf id ν s - pgf id ν 1 + (∫ k : ℕ, (k : ℝ) ∂ν) * (1 - s)) / (1 - s) ^ 2 := by
  have hp : Integrable (fun k : ℕ ↦ s ^ k) ν :=
    integrable_pow_of_abs_le_one (μ := ν) (X := id) aemeasurable_id
      (abs_le.mpr ⟨hs.1, hs.2.le⟩)
  apply (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hs.2.ne'))).2
  rw [mul_comm, ← integral_const_mul]
  simp only [quadraticGeometric_mul_sq]
  have hsub : Integrable (fun k : ℕ ↦ s ^ k - 1) ν := hp.sub (integrable_const 1)
  rw [integral_add hsub (hk.mul_const _), integral_sub hp (integrable_const _),
    integral_mul_const]
  simp only [pgf_def, id_eq, one_pow]

/-- The probability-generating function lies above its tangent at one on `[-1, 1]`, when the
first moment is finite. -/
theorem pgf_tangent_one_le {ν : Measure ℕ}
    (hk : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    pgf id ν 1 + (∫ k : ℕ, (k : ℝ) ∂ν) * (s - 1) ≤ pgf id ν s := by
  by_cases hfin : IsFiniteMeasure ν
  · rcases hs.2.lt_or_eq with hs' | rfl
    · have hn := integral_nonneg (μ := ν) (f := quadraticGeometric s)
        (quadraticGeometric_nonneg hs.1)
      rw [integral_quadraticGeometric_eq hk ⟨hs.1, hs'⟩] at hn
      have hnum := (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hs'))).mp hn
      simp only [zero_mul] at hnum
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
      (𝓝[<] 1) (𝓝 ((∫⁻ k, ENNReal.ofReal ((k : ℝ) * (k - 1)) ∂ν) / 2)) := by
  have he : (∫⁻ k, ENNReal.ofReal (quadraticGeometric 1 k) ∂ν) =
      (∫⁻ k, ENNReal.ofReal ((k : ℝ) * (k - 1)) ∂ν) / 2 := by
    have hm : Measurable (fun k : ℕ ↦ ENNReal.ofReal ((k : ℝ) * (k - 1))) := by fun_prop
    simp only [quadraticGeometric_one, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat]
    simp only [div_eq_mul_inv, lintegral_mul_const _ hm]
  rw [← he]
  have hlim : Tendsto (fun s ↦ ∫⁻ k, ENNReal.ofReal (quadraticGeometric s k) ∂ν) (𝓝[<] 1)
      (𝓝 (∫⁻ k, ENNReal.ofReal (quadraticGeometric 1 k) ∂ν)) := by
    refine tendsto_lintegral_nat_of_eventually_le ?_ fun k ↦ ?_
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
    integral_quadraticGeometric_eq hk ⟨by linarith [hs.1], hs.2⟩]

end TauCeti.Probability
