/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Stable.TailAttraction
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.Examples.Probability.LocalLimit.Stable.PowerTail
import TauCeti.Probability.Distributions.Stable.Support

/-!
# Examples: local limits for laws of index one

Let `Y` have the Pareto law `P(Y > x) = 1 / x`, `x ≥ 1`. Neither `Y` nor its integer part has a
mean, and the local limit theorems need centering constants of order `n log n`.

## The integer part

Let `d ≥ 1` be an integer. The integer variable `d ⌊Y⌋` takes the value `d k` with probability
`1 / (k (k + 1))`, for `k ≥ 1`. Its law has maximal span `d` and tails `x P(d ⌊Y⌋ > x) → d` and
`P(d ⌊Y⌋ < 0) = 0`: the index is one, the skewness is `1` and the scale is `π d / 2`. The truncated
means are harmonic numbers up to a constant, `E[⌊Y⌋; ⌊Y⌋ ≤ N] = 1 + 1 / 2 + ⋯ + 1 / (N + 1) - 1`.

The local limit theorem at index one then holds with the centering constants `d n log n`. Euler's
constant, which enters both the asymptotics of the harmonic numbers and the location of the limit in
the general theorem, cancels, and the limit location is `d log (π / 2)`.

## The Pareto law

The law of `Y` has a density, so it is not a lattice law. Its tails satisfy `x P(Y > x) = 1` for
`x ≥ 1` and `P(Y < 0) = 0`, and its truncated means are `E[Y; Y ≤ n] = log n`. Stone's theorem holds
with the centering constants `n log n`, the skewness `1`, the scale `π / 2` and the location
`1 - γ + log (π / 2)`, where `γ` is Euler's constant. The intervals of a fixed positive length that
start at `n log n + n y` have probability of exact order `1 / n`, for every real `y`, and those that
start at `c n` have probability `o(1 / n)`, for every real `c`: with the norming constants `n`, the
centering constants cannot be linear in `n`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Set TauCeti TauCeti.Probability
open TauCeti.Examples.LocalLimitPowerTail
open scoped NNReal Topology

namespace TauCeti.Examples.LocalLimitStableIndexOne

private instance : IsProbabilityMeasure (paretoMeasure 1 1) :=
  isProbabilityMeasure_paretoMeasure one_pos one_pos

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
    have hatom : (paretoMeasure 1 1).real {y | ⌊y⌋ = (N + 1 : ℕ)} = 1 / ((N + 1) * (N + 2)) := by
      rw [measureReal_paretoMeasure_floor_eq zero_le_one one_pos (by simp), rpow_one, rpow_one]
      push_cast
      field_simp
      ring
    rw [integral_congr_ae hstep, integral_add hint ((integrable_const _).indicator hm), ih,
      integral_indicator_const _ hm, hatom, harmonic_succ (N + 1)]
    push_cast
    rw [smul_eq_mul]
    field_simp
    ring

variable {d : ℕ}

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
    simpa only [inv_mul_eq_div, Nat.floor_div_eq_div] using
      tendsto_nat_floor_mul_add_one_div_atTop (inv_pos.2 hd').le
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
  have hlaw : HasLaw (X 0) (latticePareto 1 0 d) P :=
    ⟨(hX 0).aemeasurable_fst, by simp [(hX 0).map_eq, latticePareto_def]⟩
  -- The truncated means of `X 0` are those of `d ⌊Y⌋`.
  have hX0 : IdentDistrib (fun ω ↦ (X 0 ω : ℝ)) (fun y : ℝ ↦ (d * ⌊y⌋ : ℝ)) P
      (paretoMeasure 1 1) := by
    simpa [Function.comp_def] using (hX 0).comp (u := (Int.cast : ℤ → ℝ)) (by fun_prop)
  have hintegral (n : ℕ) := (hX0.comp (measurable_truncate n)).integral_eq
  simp only [Function.comp_apply] at hintegral
  have h := hindep.localLimit_lattice_of_tendsto_tails_one (fun i ↦ (hX i).trans (hX 0).symm)
    (c := 0) (d := d) (β := 1) (s := (π * d / 2).toNNReal)
    (κ := d * (eulerMascheroniConstant - 1 - log d)) (b := fun n ↦ d * n * log n)
    (hlaw.map_eq ▸ hasMaximalSpan_latticePareto one_pos hd) (by simpa using hs) ?_ ?_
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
    refine ((tendsto_rpow_mul_latticePareto_real (c := 0) (d := d) one_pos).congr
      fun x ↦ ?_).trans_eq (congrArg 𝓝 (by rw [rpow_one]; field_simp; ring))
    rw [hlaw.measureReal_eq (p := fun k : ℤ ↦ x < k) .of_discrete, rpow_one]
  · rw [sub_self, mul_zero, zero_div]
    refine (tendsto_rpow_mul_latticePareto_real_neg (α := 1) (c := 0) (d := d)).congr fun x ↦ ?_
    rw [hlaw.measureReal_eq (p := fun k : ℤ ↦ (k : ℝ) < -x) .of_discrete, rpow_one]

/-! ### The Pareto law -/

section Pareto

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Pareto summands of index one.** Let `X 0, X 1, …` be independent with `P(X i > x) = 1 / x` for
`x ≥ 1`, so that they have no mean, and let `Sₙ = X 0 + ⋯ + X (n - 1)`. Then, uniformly in the real
`x` and in `h ∈ [0, H]`, `n · P(Sₙ ∈ [x, x + h]) - h f((x - n log n) / n) → 0`, where `f` is the
density of the stable law of index one, skewness `1`, scale `π / 2` and location
`1 - γ + log (π / 2)`, and `γ` is Euler's constant. -/
theorem localLimit_paretoMeasure_one (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (paretoMeasure 1 1) P) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * stablePDFReal 1 1 (NNReal.pi / 2) (1 - eulerMascheroniConstant + log (π / 2))
          ((x - n * log n) / n)| ≤ ε := by
  have hs : ((NNReal.pi / 2 : ℝ≥0) : ℝ) = π / 2 := by simp
  have hright : Tendsto (fun x : ℝ ↦ x * P.real {ω | x < X 0 ω}) atTop
      (𝓝 ((NNReal.pi / 2 : ℝ≥0) * (1 + 1) / π)) := by
    have h1 : (NNReal.pi / 2 : ℝ≥0) * (1 + 1) / π = 1 := by
      rw [hs]
      field_simp
      norm_num
    rw [h1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [(hlaw 0).measureReal_eq (p := fun y ↦ x < y) measurableSet_Ioi, Ioi_def,
      measureReal_paretoMeasure_Ioi zero_le_one one_pos hx, rpow_one,
      mul_one_div_cancel (by positivity)]
  have hleft : Tendsto (fun x : ℝ ↦ x * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 ((NNReal.pi / 2 : ℝ≥0) * (1 - 1) / π)) := by
    rw [sub_self, mul_zero, zero_div]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    have h0 : paretoMeasure 1 1 {y | y < -x} = 0 :=
      measure_eq_zero_iff_ae_notMem.2 <| (ae_paretoMeasure_mem_Ici 1 1).mono
        fun y (hy : 1 ≤ y) (hyx : y < -x) ↦ by linarith
    rw [(hlaw 0).measureReal_eq (p := fun y ↦ y < -x) measurableSet_Iio, measureReal_def, h0,
      ENNReal.toReal_zero, mul_zero]
  -- The truncated means are `log n`, so the centering constants `n log n` leave no remainder.
  have hb : Tendsto (fun n : ℕ ↦ ∫ ω, truncate n (X 0 ω) ∂P - n * log n / n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [(hlaw 0).integral_truncate_paretoMeasure_one zero_le_one (Nat.one_le_cast.2 hn), div_one,
      one_mul, mul_div_cancel_left₀ _ (by positivity), sub_self]
  have hloc : 0 + 2 / π * 1 * (NNReal.pi / 2 : ℝ≥0) *
      (1 - eulerMascheroniConstant + log (NNReal.pi / 2 : ℝ≥0)) =
        1 - eulerMascheroniConstant + log (π / 2) := by
    rw [hs]
    field_simp
    ring
  rw [← hloc]
  exact hindep.localLimit_nonlattice_of_tendsto_tails_one
    (fun i ↦ (hlaw i).identDistrib (hlaw 0))
    ((hlaw 0).map_eq ▸ Measure.not_isLatticeLaw (IsProbabilityMeasure.ne_zero _))
    (half_pos NNReal.pi_pos) hright hleft hb H

/-- For Pareto summands of index one and intervals of a fixed length `h` starting at `x n`, the
limit of `n · P(Sₙ ∈ [x n, x n + h])` is `h` times the limit of the stable density at
`(x n - n log n) / n`. -/
private theorem tendsto_mul_measureReal_Icc (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (paretoMeasure 1 1) P) {h : ℝ} (hh : 0 ≤ h) {x : ℕ → ℝ} {L : ℝ}
    (hx : Tendsto (fun n : ℕ ↦ stablePDFReal 1 1 (NNReal.pi / 2)
      (1 - eulerMascheroniConstant + log (π / 2)) ((x n - n * log n) / n)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc (x n) (x n + h)}) atTop
      (𝓝 (h * L)) := by
  refine (hx.const_mul h).congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2
    fun ε hε ↦ ?_)
  filter_upwards [localLimit_paretoMeasure_one hindep hlaw h ε hε] with n hn
  rw [Metric.mem_closedBall, dist_zero_right, norm_eq_abs, abs_dist, dist_comm, Real.dist_eq]
  exact hn (x n) h ⟨hh, le_rfl⟩

/-- For Pareto summands of index one, the intervals of length `h` that start at `n log n + n y` have
probability of exact order `1 / n` if `h > 0`, for every real `y`. -/
example (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (paretoMeasure 1 1) P) (y : ℝ) {h : ℝ}
    (hh : 0 < h) :
    ∃ L > 0, Tendsto (fun n : ℕ ↦ n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈
      Icc (n * log n + n * y) (n * log n + n * y + h)}) atTop (𝓝 L) := by
  refine ⟨_, mul_pos hh (stablePDFReal_pos_of_one_le (α := 1) (β := 1) (by norm_num) (by simp)
    (half_pos NNReal.pi_pos) (1 - eulerMascheroniConstant + log (π / 2)) y),
    tendsto_mul_measureReal_Icc hindep hlaw hh.le (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]

/-- **Centering linear in `n` fails.** For Pareto summands of index one and every real `c`, the
intervals of a fixed length `h` that start at `c n` have probability `o(1 / n)`. If the local limit
theorem held with the norming constants `n`, the centering constants `c n` and a stable limit of
index one and positive scale, this probability would be of exact order `1 / n` for `h > 0`, since
the density of the limit has no zeros. For `h < 0` the intervals are empty. -/
example (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (paretoMeasure 1 1) P) (c h : ℝ) :
    Tendsto (fun n : ℕ ↦ n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc (c * n) (c * n + h)})
      atTop (𝓝 0) := by
  rcases lt_or_ge h 0 with hh | hh
  · simp [Icc_eq_empty, hh]
  rw [← mul_zero h]
  refine tendsto_mul_measureReal_Icc hindep hlaw hh ?_
  have hbot : Tendsto (fun n : ℕ ↦ (c * n - n * log n) / n) atTop atBot := by
    refine (tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [Function.comp_apply]
    field_simp
    ring
  exact (tendsto_stablePDFReal_cocompact _ _ _ _).comp (hbot.mono_right atBot_le_cocompact)

end Pareto

end TauCeti.Examples.LocalLimitStableIndexOne
