/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Stable.TailAttraction
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Example: local limits for an integer law of index one

Let `Y` have the Pareto law `P(Y > x) = 1 / x`, `x ≥ 1`, and let `d ≥ 1` be an integer. The integer
variable `d ⌊Y⌋` takes the value `d k` with probability `1 / (k (k + 1))`, for `k ≥ 1`. Its law has
maximal span `d` and tails `x P(d ⌊Y⌋ > x) → d` and `P(d ⌊Y⌋ < 0) = 0`: the index is one, the
skewness is `1` and the scale is `π d / 2`. The truncated means are harmonic numbers up to a
constant, `E[⌊Y⌋; ⌊Y⌋ ≤ N] = 1 + 1 / 2 + ⋯ + 1 / (N + 1) - 1`.

The local limit theorem at index one then holds with the centering constants `d n log n`. Euler's
constant, which enters both the asymptotics of the harmonic numbers and the location of the limit in
the general theorem, cancels, and the limit location is `d log (π / 2)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Set TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.LocalLimitStableIndexOne

private instance : IsProbabilityMeasure (paretoMeasure 1 1) :=
  isProbabilityMeasure_paretoMeasure one_pos one_pos

/-- `P(Y ≥ x) = 1 / x` for `x ≥ 1`. -/
private theorem pareto_real_Ici {x : ℝ} (hx : 1 ≤ x) :
    (paretoMeasure 1 1).real (Ici x) = 1 / x := by
  have : NullSingletonClass (paretoMeasure 1 1) := by
    rw [paretoMeasure]
    infer_instance
  rw [← measureReal_congr Ioi_ae_eq_Ici, Measure.measureReal_Ioi_eq_one_sub_cdf,
    cdf_paretoMeasure_eq one_pos one_pos, ite_eq_right hx.not_gt, sub_sub_cancel, rpow_one]

/-- `P(⌊Y⌋ = k + 1) = 1 / ((k + 1) (k + 2))`. -/
private theorem pareto_real_floor_eq (k : ℕ) :
    (paretoMeasure 1 1).real {y | ⌊y⌋ = (k + 1 : ℕ)} = 1 / ((k + 1) * (k + 2)) := by
  have hset : {y : ℝ | ⌊y⌋ = (k + 1 : ℕ)} = Ici ((k : ℝ) + 1) \ Ici ((k : ℝ) + 2) := by
    ext y
    simp only [mem_ofPred_eq, Int.floor_eq_iff, Set.mem_sdiff, mem_Ici, not_le]
    push_cast
    rw [add_assoc, one_add_one_eq_two]
  rw [hset, measureReal_sdiff (Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
    pareto_real_Ici (by linarith [k.cast_nonneg (α := ℝ)]),
    pareto_real_Ici (by linarith [k.cast_nonneg (α := ℝ)])]
  field_simp
  ring

/-- The truncated means `E[⌊Y⌋; ⌊Y⌋ ≤ N] = 1 + 1 / 2 + ⋯ + 1 / (N + 1) - 1`. -/
private theorem integral_truncate_floor (N : ℕ) :
    ∫ y, truncate N (⌊y⌋ : ℝ) ∂paretoMeasure 1 1 = harmonic (N + 1) - 1 := by
  induction N with
  | zero => simp [harmonic_succ]
  | succ N ih =>
    have hm : MeasurableSet {y : ℝ | ⌊y⌋ = (N + 1 : ℕ)} :=
      Int.measurable_floor (measurableSet_singleton _)
    have hstep : (fun y : ℝ ↦ truncate ((N + 1 : ℕ) : ℝ) (⌊y⌋ : ℝ)) =ᵐ[paretoMeasure 1 1] fun y ↦
        truncate N (⌊y⌋ : ℝ) + {y : ℝ | ⌊y⌋ = (N + 1 : ℕ)}.indicator (fun _ ↦ (N + 1 : ℝ)) y := by
      filter_upwards [ae_paretoMeasure_mem_Ici 1 1] with y hy
      have h1 : 1 ≤ ⌊y⌋ := Int.le_floor.2 (by simpa using hy)
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans h1)
      simp only [truncate_apply, indicator_apply, mem_ofPred_eq, hk, Int.cast_natCast,
        Nat.abs_cast, Nat.cast_le, Nat.cast_inj]
      rcases lt_trichotomy k (N + 1) with h | rfl | h
      · simp [h.le, h.ne, Nat.lt_succ_iff.1 h]
      · simp
      · simp [h.not_ge, h.ne', (N.lt_succ_self.trans h).not_ge]
    have hint : Integrable (fun y : ℝ ↦ truncate N (⌊y⌋ : ℝ)) (paretoMeasure 1 1) :=
      .of_bound ((measurable_truncate _).comp (by fun_prop)).aestronglyMeasurable N
        (.of_forall fun y ↦ abs_truncate_le N.cast_nonneg _)
    rw [integral_congr_ae hstep, integral_add hint ((integrable_const _).indicator hm), ih,
      integral_indicator_const _ hm, pareto_real_floor_eq, harmonic_succ (N + 1)]
    push_cast
    rw [smul_eq_mul]
    field_simp
    ring

variable {d : ℕ}

/-- `x P(d ⌊Y⌋ > x) → d` as `x → ∞`. -/
private theorem tendsto_mul_pareto_real_lt (hd : 0 < d) :
    Tendsto (fun x : ℝ ↦ x * (paretoMeasure 1 1).real {y : ℝ | x < d * ⌊y⌋}) atTop (𝓝 d) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hlim : Tendsto (fun x : ℝ ↦ d * (1 - (x / d + 1)⁻¹)) atTop (𝓝 (d * (1 - 0))) :=
    ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      (tendsto_id.atTop_div_const hd'))).const_sub 1).const_mul _
  rw [sub_zero, mul_one] at hlim
  have htail : ∀ x : ℝ, 0 ≤ x → x * (paretoMeasure 1 1).real {y : ℝ | x < d * ⌊y⌋} =
      d * (x / d / (⌊x / d⌋ + 1)) := by
    intro x hx
    have hfloor : (0 : ℝ) ≤ ⌊x / d⌋ := Int.cast_nonneg (Int.floor_nonneg.2 (by positivity))
    have hset : {y : ℝ | x < d * ⌊y⌋} = Ici ((⌊x / d⌋ : ℝ) + 1) := by
      ext y
      rw [mem_ofPred_eq, ← div_lt_iff₀' hd', ← Int.floor_lt, ← Int.add_one_le_iff, Int.le_floor,
        mem_Ici, Int.cast_add, Int.cast_one]
    rw [hset, pareto_real_Ici (by linarith)]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [htail x hx]
    gcongr
    calc 1 - (x / d + 1)⁻¹ = x / d / (x / d + 1) := by field_simp; ring
      _ ≤ _ := by gcongr; exact Int.floor_le _
  · filter_upwards [eventually_ge_atTop 0] with x hx
    have hu : 0 ≤ x / d := by positivity
    have hfloor : (0 : ℝ) ≤ ⌊x / d⌋ := Int.cast_nonneg (Int.floor_nonneg.2 hu)
    rw [htail x hx]
    exact mul_le_of_le_one_right hd'.le ((div_le_one (by linarith)).2 (Int.lt_floor_add_one _).le)

/-- The law of `d ⌊Y⌋` has maximal span `d`. -/
private theorem hasMaximalSpan_floor (hd : 0 < d) :
    ((paretoMeasure 1 1).map fun y ↦ (d : ℤ) * ⌊y⌋).HasMaximalSpan 0 d := by
  have hm : Measurable fun y : ℝ ↦ (d : ℤ) * ⌊y⌋ := by fun_prop
  have hatom (k : ℕ) :
      ((paretoMeasure 1 1).map fun y ↦ (d : ℤ) * ⌊y⌋) {(d : ℤ) * (k + 1 : ℕ)} ≠ 0 := by
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    have hset : (fun y : ℝ ↦ (d : ℤ) * ⌊y⌋) ⁻¹' {(d : ℤ) * (k + 1 : ℕ)} =
        {y | ⌊y⌋ = (k + 1 : ℕ)} := by
      ext y
      simp [hd.ne']
    rw [hset, ← measureReal_ne_zero_iff, pareto_real_floor_eq]
    positivity
  refine Measure.hasMaximalSpan_iff_exists_measure_singleton_ne_zero.2 ⟨hd, fun k hk ↦ ?_,
    fun b h hh ↦ ?_⟩
  · by_contra hdvd
    refine hk ?_
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    convert measure_empty (μ := paretoMeasure 1 1)
    refine eq_empty_of_forall_notMem fun y hy ↦ hdvd ?_
    rw [sub_zero, ← mem_singleton_iff.1 hy]
    exact dvd_mul_right _ _
  · by_contra! H
    have h1 := H _ (hatom 0)
    have h2 := H _ (hatom 1)
    have h3 : (h : ℤ) ∣ d := by
      convert dvd_sub h2 h1 using 1
      push_cast
      ring
    exact hh.not_ge (Nat.le_of_dvd hd (Int.natCast_dvd_natCast.1 h3))

/-- `E[d ⌊Y⌋; d ⌊Y⌋ ≤ n] - d log n → d (γ - 1 - log d)`. -/
private theorem tendsto_integral_truncate_sub (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ ∫ y, truncate n (d * ⌊y⌋ : ℝ) ∂paretoMeasure 1 1 - d * n * log n / n) atTop
      (𝓝 (d * (eulerMascheroniConstant - 1 - log d))) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hint (n : ℕ) : ∫ y, truncate n (d * ⌊y⌋ : ℝ) ∂paretoMeasure 1 1 =
      d * (harmonic (n / d + 1) - 1) := by
    simp only [truncate_mul, abs_of_pos hd', integral_const_mul, ← integral_truncate_floor (n / d)]
    congr 2
    ext y
    have : (|(⌊y⌋ : ℝ)| ≤ (n : ℝ) / d) ↔ |(⌊y⌋ : ℝ)| ≤ ((n / d : ℕ) : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Nat.cast_le,
        Nat.le_div_iff_mul_le hd, le_div_iff₀ hd']
      norm_cast
    simp only [truncate_apply, this]
  have hN : Tendsto (fun n : ℕ ↦ n / d + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop hd.ne')
  have hratio : Tendsto (fun n : ℕ ↦ ((n / d + 1 : ℕ) : ℝ) / n) atTop (𝓝 (d : ℝ)⁻¹) := by
    have h := ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (inv_pos.2 hd').le).comp
      tendsto_natCast_atTop_atTop).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h
    refine h.congr fun n ↦ ?_
    rw [Function.comp_apply, inv_mul_eq_div, Nat.floor_div_eq_div, Nat.cast_add_one, add_div,
      one_div]
  have hlog := (continuousAt_log (inv_pos.2 hd').ne').tendsto.comp hratio
  rw [log_inv] at hlog
  have h := ((((tendsto_harmonic_sub_log.comp hN).add hlog).sub_const 1).const_mul (d : ℝ))
  refine (h.congr' ?_).trans_eq (congrArg 𝓝 (by ring))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [hint]
  simp only [Function.comp_apply]
  rw [log_div (by positivity) hn']
  field_simp
  ring

/-- The left tail of `d ⌊Y⌋` is zero. -/
private theorem pareto_real_lt_neg {x : ℝ} (hx : 0 ≤ x) :
    (paretoMeasure 1 1).real {y : ℝ | d * ⌊y⌋ < -x} = 0 := by
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null ?_ (ae_iff.1 (ae_paretoMeasure_mem_Ici 1 1))
  intro y (hy : d * (⌊y⌋ : ℝ) < -x) hy1
  have : (0 : ℝ) ≤ ⌊y⌋ := Int.cast_nonneg (Int.floor_nonneg.2 (zero_le_one.trans hy1))
  exact hy.not_ge ((neg_nonpos.2 hx).trans (by positivity))

/-- **An integer law of index one, for every span `d`.** Let `X 0, X 1, …` be independent, each with
the law of `d ⌊Y⌋`, where `P(Y > x) = 1 / x` for `x ≥ 1`. For `d ≥ 1`,
`P(X 0 = d k) = 1 / (k (k + 1))` for `k ≥ 1`, so `X 0` has no mean, and its left tail is zero. With
`Sₙ = X 0 + ⋯ + X (n - 1)`, uniformly over the integers `k`,
`n / d · P(Sₙ = d k) - f((d k - d n log n) / n) → 0`, where `f` is the density of the stable law of
index one, skewness `1`, scale `π d / 2` and location `d log (π / 2)`. For `d = 0` both terms are
zero by convention. -/
theorem localLimit_mul_floor_pareto (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hX : ∀ i, IdentDistrib (X i) (fun y : ℝ ↦ (d : ℤ) * ⌊y⌋) P (paretoMeasure 1 1)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = d * k} -
        stablePDFReal 1 1 (π * d / 2).toNNReal (d * log (π / 2)) ((d * k - d * n * log n) / n)| ≤
          ε := by
  rcases d.eq_zero_or_pos with rfl | hd
  · exact fun ε hε ↦ .of_forall fun n k ↦ by simpa [stablePDFReal_zero_scale] using hε.le
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hs : 0 < π * d / 2 := by positivity
  -- Tails and truncated means of `X 0` are those of `d ⌊Y⌋`.
  have hX0 : IdentDistrib (fun ω ↦ (X 0 ω : ℝ)) (fun y : ℝ ↦ (d * ⌊y⌋ : ℝ)) P
      (paretoMeasure 1 1) := by
    simpa [Function.comp_def] using (hX 0).comp (u := (Int.cast : ℤ → ℝ)) (by fun_prop)
  have hR (x : ℝ) : P.real {ω | x < X 0 ω} = (paretoMeasure 1 1).real {y : ℝ | x < d * ⌊y⌋} := by
    simpa only [measureReal_def, preimage, mem_Ioi] using
      congrArg ENNReal.toReal (hX0.measure_mem_eq (measurableSet_Ioi (a := x)))
  have hL (x : ℝ) : P.real {ω | X 0 ω < -x} = (paretoMeasure 1 1).real {y : ℝ | d * ⌊y⌋ < -x} := by
    simpa only [measureReal_def, preimage, mem_Iio] using
      congrArg ENNReal.toReal (hX0.measure_mem_eq (measurableSet_Iio (a := -x)))
  have hintegral (n : ℕ) := (hX0.comp (measurable_truncate n)).integral_eq
  simp only [Function.comp_apply] at hintegral
  have h := hindep.localLimit_lattice_of_tendsto_tails_one (fun i ↦ (hX i).trans (hX 0).symm)
    (c := 0) (d := d) (β := 1) (s := (π * d / 2).toNNReal)
    (κ := d * (eulerMascheroniConstant - 1 - log d)) (b := fun n ↦ d * n * log n)
    (by rw [(hX 0).map_eq]; exact hasMaximalSpan_floor hd) (by simpa using hs) ?_ ?_
    (by simpa only [hintegral] using tendsto_integral_truncate_sub hd)
  · -- Euler's constant and `log d` cancel in the location of the limit.
    have hloc : d * (eulerMascheroniConstant - 1 - log d) + 2 / π * 1 * (π * d / 2).toNNReal *
        (1 - eulerMascheroniConstant + log (π * d / 2).toNNReal) = d * log (π / 2) := by
      rw [coe_toNNReal _ hs.le, mul_div_right_comm, log_mul (by positivity) hd'.ne']
      field_simp
      ring
    rw [hloc] at h
    intro ε hε
    filter_upwards [h ε hε] with n hn k
    simpa using hn (d * k) (by simp)
  · rw [coe_toNNReal _ hs.le]
    refine ((tendsto_mul_pareto_real_lt hd).congr fun x ↦ ?_).trans_eq
      (congrArg 𝓝 (by field_simp; ring))
    rw [hR]
  · rw [sub_self, mul_zero, zero_div]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [hL, pareto_real_lt_neg hx, mul_zero]

end TauCeti.Examples.LocalLimitStableIndexOne
