/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Stable.TailAttraction
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Examples.Probability.LocalLimit.Stable.PowerTail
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
open TauCeti.Examples.LocalLimitPowerTail
open scoped NNReal Topology

namespace TauCeti.Examples.LocalLimitStableIndexOne

private instance : IsProbabilityMeasure (paretoMeasure 1 1) :=
  isProbabilityMeasure_paretoMeasure one_pos one_pos

/-- `P(Y ≥ x) = 1 / x` for `x ≥ 1`. -/
private theorem pareto_real_Ici {x : ℝ} (hx : 1 ≤ x) :
    (paretoMeasure 1 1).real (Ici x) = 1 / x := by
  rw [← measureReal_congr Ioi_ae_eq_Ici, measureReal_paretoMeasure_Ioi zero_le_one one_pos hx,
    rpow_one]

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

end TauCeti.Examples.LocalLimitStableIndexOne
