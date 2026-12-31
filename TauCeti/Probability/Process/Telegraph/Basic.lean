/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Count
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The random telegraph process

A particle moves on the line at speed `|c|` and reverses its direction at the switching times of
a renewal sequence. Let `T 0, T 1, …` be the holding times between switches and
`N_t = renewalCountNat T t` the number of switches up to time `t`. With initial sign `σ`, the
velocity of the particle is `V_t = c σ (-1)^(N_t)` (`TauCeti.Probability.telegraphVelocity`) and
its position is `X_t = ∫₀ᵗ V_s ds` (`TauCeti.Probability.telegraphPosition`). Real times are passed
to the count through `Real.toNNReal`, so the velocity at a negative time is the velocity at `0`.
For holding times that are independent and exponential of a common rate, and a sign `±1`, this is
the random telegraph process of Goldstein and Kac; its moments are computed in
`TauCeti.Probability.Process.Telegraph.Moments`, its first-switch equation is proved in
`TauCeti.Probability.Process.Telegraph.FirstSwitch`, and Kac's first-order system in
`TauCeti.Probability.Process.Telegraph.KacSystem`.

This file records the pathwise facts. The velocity and the position are the speed times the sign
times those of the unit-speed process with sign `1`; the position vanishes at time `0`, is Lipschitz
in time with constant `|c σ|` and has derivative `V_t` at a time `t` without a switch; up to the
first switch, at time `T 0`, the particle moves at velocity `c σ`, and after it the particle moves
as the telegraph process with speed `-c` driven by the holding times `T 1, T 2, …`; and, for
measurable holding times and sign, the velocity and the position are jointly measurable in time and
the sample point.

## Main definitions

* `TauCeti.Probability.telegraphVelocity c σ T t ω`: the velocity `c σ (-1)^(N_t)`.
* `TauCeti.Probability.telegraphPosition c σ T t ω`: the position `∫₀ᵗ V_s ds`.

## Main statements

* `TauCeti.Probability.telegraphPosition_eq_mul`: `X_t = c σ X¹_t` for the unit-speed position
  `X¹` with sign `1`.
* `TauCeti.Probability.abs_telegraphPosition_sub_le`: `|X_t - X_s| ≤ |c σ| |t - s|`.
* `TauCeti.Probability.hasDerivAt_telegraphPosition`: the derivative of a path at a time without a
  switch.
* `TauCeti.Probability.telegraphPosition_eq_add_telegraphPosition_sub`: the first-switch
  decomposition `X_t = c σ T 0 + X'_(t - T 0)` for `T 0 ≤ t`, where `X'` has speed `-c` and holding
  times `T 1, T 2, …`.
* `TauCeti.Probability.telegraphPosition_eq_sum_of_renewalCountNat_eq`: the affine formula
  for the position given the number of switches.
* `TauCeti.Probability.measurable_uncurry_telegraphVelocity`,
  `TauCeti.Probability.measurable_uncurry_telegraphPosition`: joint measurability.

## References

* Mark Kac, *A stochastic model related to the telegrapher's equation*, Rocky Mountain J. Math.
  4 (1974), no. 3, 497–510.
* S. Goldstein, *On diffusion by discontinuous movements, and on the telegraph equation*, Quart.
  J. Mech. Appl. Math. 4 (1951), no. 2, 129–156.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal Interval

namespace TauCeti.Probability

variable {Ω : Type*}

/-- The velocity `c σ (-1)^(N_t)` of the telegraph process with speed `c`, initial sign `σ` and
holding times `T`, where `N_t` is the number of switches up to time `t`. The real time `t` is
passed to the count through `Real.toNNReal`. -/
def telegraphVelocity (c : ℝ) (σ : Ω → ℝ) (T : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) : ℝ :=
  c * σ ω * (-1) ^ renewalCountNat T t.toNNReal ω

/-- The position `∫₀ᵗ V_s ds` of the telegraph process with speed `c`, initial sign `σ` and
holding times `T`, started at `0`. -/
def telegraphPosition (c : ℝ) (σ : Ω → ℝ) (T : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..t, telegraphVelocity c σ T s ω

variable (c : ℝ) (σ : Ω → ℝ) (T : ℕ → Ω → ℝ≥0)

theorem telegraphVelocity_def (t : ℝ) (ω : Ω) :
    telegraphVelocity c σ T t ω = c * σ ω * (-1) ^ renewalCountNat T t.toNNReal ω :=
  (rfl)

theorem telegraphPosition_def (t : ℝ) (ω : Ω) :
    telegraphPosition c σ T t ω = ∫ s in (0 : ℝ)..t, telegraphVelocity c σ T s ω :=
  (rfl)

/-- The velocity is the speed times the sign times the unit-speed velocity with sign `1`. -/
theorem telegraphVelocity_eq_mul (t : ℝ) (ω : Ω) :
    telegraphVelocity c σ T t ω = c * σ ω * telegraphVelocity 1 (fun _ ↦ 1) T t ω := by
  simp [telegraphVelocity_def]

/-- The particle moves at speed `|c σ|`. -/
@[simp]
theorem abs_telegraphVelocity (t : ℝ) (ω : Ω) : |telegraphVelocity c σ T t ω| = |c * σ ω| := by
  simp [telegraphVelocity_def, abs_mul]

/-- Changing the sample space along a map changes the velocity accordingly. -/
@[simp]
theorem telegraphVelocity_comp {Ω' : Type*} (f : Ω' → Ω) (t : ℝ) (ω : Ω') :
    telegraphVelocity c (fun ω ↦ σ (f ω)) (fun n ω ↦ T n (f ω)) t ω =
      telegraphVelocity c σ T t (f ω) := by
  simp [telegraphVelocity_def]

/-- For a fixed sample point the velocity is a measurable function of time: it is a function of
the count, which is monotone in time. -/
theorem measurable_telegraphVelocity_apply (ω : Ω) :
    Measurable fun t ↦ telegraphVelocity c σ T t ω := by
  have hN : Monotone fun t : ℝ ↦ renewalCountNat T t.toNNReal ω :=
    (monotone_renewalCountNat T ω).comp fun _ _ h ↦ Real.toNNReal_le_toNNReal h
  exact (measurable_from_nat (f := fun n ↦ c * σ ω * (-1 : ℝ) ^ n)).comp hN.measurable

/-- For a fixed sample point the velocity is integrable over every bounded interval of time. -/
theorem intervalIntegrable_telegraphVelocity (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ telegraphVelocity c σ T t ω) volume a b := by
  refine (intervalIntegrable_const (c := |c * σ ω|)).mono_fun
    (measurable_telegraphVelocity_apply c σ T ω).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  simp

/-- The position is the speed times the sign times the unit-speed position with sign `1`. -/
theorem telegraphPosition_eq_mul (t : ℝ) (ω : Ω) :
    telegraphPosition c σ T t ω = c * σ ω * telegraphPosition 1 (fun _ ↦ 1) T t ω := by
  simp only [telegraphPosition_def, telegraphVelocity_eq_mul c σ T _ ω,
    intervalIntegral.integral_const_mul]

/-- Changing the sample space along a map changes the position accordingly. -/
@[simp]
theorem telegraphPosition_comp {Ω' : Type*} (f : Ω' → Ω) (t : ℝ) (ω : Ω') :
    telegraphPosition c (fun ω ↦ σ (f ω)) (fun n ω ↦ T n (f ω)) t ω =
      telegraphPosition c σ T t (f ω) := by
  simp [telegraphPosition_def]

@[simp]
theorem telegraphPosition_zero (ω : Ω) : telegraphPosition c σ T 0 ω = 0 := by
  simp [telegraphPosition_def]

/-- The position is Lipschitz in time with constant `|c σ|`. -/
theorem abs_telegraphPosition_sub_le (s t : ℝ) (ω : Ω) :
    |telegraphPosition c σ T t ω - telegraphPosition c σ T s ω| ≤ |c * σ ω| * |t - s| := by
  rw [telegraphPosition_def, telegraphPosition_def, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_telegraphVelocity c σ T ω 0 t)
    (intervalIntegrable_telegraphVelocity c σ T ω 0 s)]
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r ↦ telegraphVelocity c σ T r ω) (a := s) (b := t) fun r _ ↦
      (abs_telegraphVelocity c σ T r ω).le

/-- The particle stays within distance `|c σ| |t|` of its starting point. -/
theorem abs_telegraphPosition_le (t : ℝ) (ω : Ω) :
    |telegraphPosition c σ T t ω| ≤ |c * σ ω| * |t| := by
  simpa using abs_telegraphPosition_sub_le c σ T 0 t ω

/-- The particle started at `y` stays within distance `|y| + |c σ| |t|` of `0`. -/
theorem abs_add_telegraphPosition_le (y t : ℝ) (ω : Ω) :
    |y + telegraphPosition c σ T t ω| ≤ |y| + |c * σ ω| * |t| :=
  (abs_add_le _ _).trans (add_le_add_right (abs_telegraphPosition_le c σ T t ω) _)

/-- A continuous function is bounded on the values `y + X_s` of the shifted telegraph position for
`|y| ≤ R`, `|s| ≤ R` and an initial sign of absolute value at most `C`. -/
theorem exists_bound_comp_add_telegraphPosition {g : ℝ → ℝ} (hg : Continuous g)
    (C R : ℝ) : ∃ M, ∀ y s ω, |y| ≤ R → |s| ≤ R → |σ ω| ≤ C →
      |g (y + telegraphPosition c σ T s ω)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (R + |c| * C * R)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨M, fun y s ω hy hs hω ↦ hM _ (mem_closedBall_zero_iff.2 ?_)⟩
  rw [Real.norm_eq_abs]
  refine (abs_add_telegraphPosition_le c σ T y s ω).trans (add_le_add hy ?_)
  rw [abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hω (abs_nonneg c)) hs (abs_nonneg s)
    (mul_nonneg (abs_nonneg c) ((abs_nonneg _).trans hω))

/-- For a fixed sample point the position is continuous in time. -/
theorem continuous_telegraphPosition (ω : Ω) : Continuous fun t ↦ telegraphPosition c σ T t ω :=
  (LipschitzWith.of_dist_le_mul (K := ‖c * σ ω‖₊) fun t s ↦ by
    simpa [Real.dist_eq] using abs_telegraphPosition_sub_le c σ T s t ω).continuous

/-- **The derivative of a path.** The position is differentiable, with derivative `V_t`, at every
time `t` that is not the time of a switch. The path may be explosive, and `t` may be negative. -/
theorem hasDerivAt_telegraphPosition {ω : Ω} {t : ℝ}
    (ht : ∀ n, (arrival T (n + 1) ω : ℝ) ≠ t) :
    HasDerivAt (fun s ↦ telegraphPosition c σ T s ω) (telegraphVelocity c σ T t ω) t := by
  -- The number of switches is constant near `t`.
  have hev : (fun s ↦ telegraphVelocity c σ T s ω) =ᶠ[𝓝 t]
      fun _ ↦ telegraphVelocity c σ T t ω := by
    rcases lt_or_ge t 0 with ht₀ | ht₀
    · filter_upwards [gt_mem_nhds ht₀] with s hs
      simp only [telegraphVelocity_def, Real.toNNReal_of_nonpos hs.le,
        Real.toNNReal_of_nonpos ht₀.le]
    by_cases hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop
    swap
    · simp only [telegraphVelocity_def, renewalCountNat_eq_zero_of_not_tendsto T hω]
      exact EventuallyEq.rfl
    have ht' (n : ℕ) : arrival T (n + 1) ω ≠ t.toNNReal := fun h ↦
      ht n (by rw [h, Real.coe_toNNReal t ht₀])
    obtain ⟨h₁, h₂⟩ := (renewalCountNat_eq_iff hω).1 (rfl : renewalCountNat T t.toNNReal ω = _)
    have h₁' : ∀ᶠ s : ℝ in 𝓝 t, arrival T (renewalCountNat T t.toNNReal ω) ω ≤ s.toNNReal := by
      cases hn : renewalCountNat T t.toNNReal ω with
      | zero => simp
      | succ n =>
        rw [hn] at h₁
        exact ((continuous_real_toNNReal.tendsto t).eventually
          (lt_mem_nhds (h₁.lt_of_ne (ht' n)))).mono fun _ hs ↦ hs.le
    filter_upwards [h₁', (continuous_real_toNNReal.tendsto t).eventually (gt_mem_nhds h₂)]
      with s hs hs'
    rw [telegraphVelocity_def, telegraphVelocity_def, (renewalCountNat_eq_iff hω).2 ⟨hs, hs'⟩]
  simp only [telegraphPosition_def]
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_telegraphVelocity c σ T ω 0 t)
    (measurable_telegraphVelocity_apply c σ T ω).stronglyMeasurable.stronglyMeasurableAtFilter
    (tendsto_const_nhds.congr' hev.symm)

/-! ### The first switch -/

/-- Up to the first switch, at time `T 0`, the particle moves at the constant velocity `c σ`. -/
theorem telegraphPosition_of_nonneg_of_le {t : ℝ} {ω : Ω} (ht₀ : 0 ≤ t) (ht : t ≤ T 0 ω) :
    telegraphPosition c σ T t ω = c * σ ω * t := by
  have hV : EqOn (fun s ↦ telegraphVelocity c σ T s ω) (fun _ ↦ c * σ ω) (Ioo 0 t) :=
    fun s hs ↦ by
      simp only [telegraphVelocity_def, renewalCountNat_eq_zero_of_lt
        ((Real.toNNReal_lt_iff_lt_coe hs.1.le).2 (hs.2.trans_le ht)), pow_zero, mul_one]
  rw [telegraphPosition_def, intervalIntegral.integral_of_le ht₀, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hV, setIntegral_const]
  simp [ht₀, mul_comm]

/-- **First-switch decomposition.** On a nonexplosive path, after the first switch at time `T 0`
the particle has covered `c σ T 0` and continues as the telegraph process with speed `-c`
driven by the remaining holding times `T 1, T 2, …`. -/
theorem telegraphPosition_eq_add_telegraphPosition_sub {ω : Ω}
    (hω : Filter.Tendsto (fun n ↦ arrival T n ω) Filter.atTop Filter.atTop) {t : ℝ}
    (ht : (T 0 ω : ℝ) ≤ t) :
    telegraphPosition c σ T t ω =
      c * σ ω * T 0 ω + telegraphPosition (-c) σ (fun n ↦ T (n + 1)) (t - T 0 ω) ω := by
  have h₀ : (0 : ℝ) ≤ T 0 ω := (T 0 ω).coe_nonneg
  -- After the first switch, the velocity is that of the process driven by `T 1, T 2, …`.
  have hV : ∀ s ∈ uIcc 0 (t - T 0 ω), telegraphVelocity c σ T (s + T 0 ω) ω =
      telegraphVelocity (-c) σ (fun n ↦ T (n + 1)) s ω := by
    intro s hs
    rw [uIcc_of_le (sub_nonneg.2 ht)] at hs
    have hle : T 0 ω ≤ (s + T 0 ω).toNNReal := by
      rw [Real.toNNReal_add hs.1 h₀, Real.toNNReal_coe]
      exact le_add_self
    rw [telegraphVelocity_def, telegraphVelocity_def,
      renewalCountNat_eq_renewalCountNat_sub_add_one hω hle, Real.toNNReal_add hs.1 h₀,
      Real.toNNReal_coe, add_tsub_cancel_right, pow_succ]
    ring
  -- Split the integral of the velocity at the first switch.
  have hsplit : telegraphPosition c σ T t ω = telegraphPosition c σ T (T 0 ω) ω +
      ∫ s in (T 0 ω : ℝ)..t, telegraphVelocity c σ T s ω := by
    rw [telegraphPosition_def, telegraphPosition_def,
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_telegraphVelocity c σ T ω 0 (T 0 ω))
        (intervalIntegrable_telegraphVelocity c σ T ω (T 0 ω) t)]
  -- Shift the second interval back to start at time `0`.
  have htail : ∫ s in (T 0 ω : ℝ)..t, telegraphVelocity c σ T s ω =
      telegraphPosition (-c) σ (fun n ↦ T (n + 1)) (t - T 0 ω) ω := by
    rw [telegraphPosition_def, ← intervalIntegral.integral_congr hV,
      intervalIntegral.integral_comp_add_right (fun s ↦ telegraphVelocity c σ T s ω), zero_add,
      sub_add_cancel]
  rw [hsplit, telegraphPosition_of_nonneg_of_le c σ T h₀ le_rfl, htail]

section

open Filter

variable {c σ T} {t : ℝ}

private theorem integral_telegraphVelocity_of_le_arrival {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (n : ℕ)
    (hl : (arrival T n ω : ℝ) ≤ t) (hu : t ≤ arrival T (n + 1) ω) :
    ∫ s in (arrival T n ω : ℝ)..t, telegraphVelocity c σ T s ω =
      c * σ ω * (-1) ^ n * (t - arrival T n ω) := by
  rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ c * σ ω * (-1) ^ n),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [uIoo_of_le hl]
  intro s hs
  have hs₀ := (arrival T n ω).coe_nonneg.trans hs.1.le
  have hN : renewalCountNat T s.toNNReal ω = n := by
    rw [renewalCountNat_eq_iff hω, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe,
      Real.coe_toNNReal s hs₀]
    exact ⟨hs.1.le, hs.2.trans_le hu⟩
  simp only [telegraphVelocity_def, hN]

/-- On the segment after switch `n`, the position is affine in the first `n` holding times.
The coefficient of each holding time is the difference of its velocity and the current one.
On explosive paths the count is identically zero and the sum is empty. -/
theorem telegraphPosition_eq_sum_of_renewalCountNat_eq {ω : Ω}
    (ht : 0 ≤ t) {n : ℕ}
    (hn : renewalCountNat T t.toNNReal ω = n) :
    telegraphPosition c σ T t ω =
      (∑ k ∈ Finset.range n, c * σ ω * ((-1) ^ k - (-1) ^ n) * T k ω) +
        c * σ ω * (-1) ^ n * t := by
  by_cases hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop
  case neg =>
    rw [renewalCountNat_eq_zero_of_not_tendsto T hω] at hn
    subst n
    simp [telegraphPosition_def, telegraphVelocity_def,
      renewalCountNat_eq_zero_of_not_tendsto T hω, mul_comm, mul_assoc, mul_left_comm]
  obtain ⟨hl, hu⟩ := (renewalCountNat_eq_iff hω).1 hn
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht] at hl
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht] at hu
  let S (k : ℕ) := (arrival T k ω : ℝ)
  let V (s : ℝ) := telegraphVelocity c σ T s ω
  have hint := intervalIntegrable_telegraphVelocity c σ T ω
  have hsum : ∑ k ∈ Finset.range n, (∫ s in S k..S (k + 1), V s) =
      ∫ s in (0 : ℝ)..S n, V s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦ hint (S k) (S (k + 1)))]
    simp [S, V]
  have hseg (k : ℕ) : (∫ s in S k..S (k + 1), V s) =
      c * σ ω * (-1) ^ k * T k ω := by
    have hle : S k ≤ S (k + 1) := NNReal.coe_le_coe.mpr (monotone_arrival T ω k.le_succ)
    rw [integral_telegraphVelocity_of_le_arrival hω k hle le_rfl]
    simp [S, arrival_succ]
  rw [telegraphPosition_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (S n)) (hint (S n) t), ← hsum,
    integral_telegraphVelocity_of_le_arrival hω n hl hu.le]
  simp_rw [hseg, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, arrival_def, NNReal.coe_sum]
  ring

end

/-! ### Measurability -/

variable [MeasurableSpace Ω] {c σ T}

/-- For measurable holding times and sign, the velocity is jointly measurable in time and the
sample point. -/
@[fun_prop]
theorem measurable_uncurry_telegraphVelocity (hT : ∀ n, Measurable (T n)) (hσ : Measurable σ) :
    Measurable (Function.uncurry (telegraphVelocity c σ T)) := by
  have hN : Measurable fun p : ℝ × Ω ↦ renewalCountNat T p.1.toNNReal p.2 :=
    (measurable_uncurry_renewalCountNat hT).comp
      (measurable_real_toNNReal.prodMap measurable_id)
  have h : Function.uncurry (telegraphVelocity c σ T) =
      fun p : ℝ × Ω ↦ c * σ p.2 * (-1) ^ renewalCountNat T p.1.toNNReal p.2 :=
    funext fun p ↦ telegraphVelocity_def c σ T p.1 p.2
  rw [h]
  exact (measurable_const.mul (hσ.comp measurable_snd)).mul
    ((measurable_from_nat (f := fun n ↦ (-1 : ℝ) ^ n)).comp hN)

/-- For measurable holding times and sign, the velocity at each time is measurable. -/
@[fun_prop]
theorem measurable_telegraphVelocity (hT : ∀ n, Measurable (T n)) (hσ : Measurable σ) (t : ℝ) :
    Measurable (telegraphVelocity c σ T t) :=
  (measurable_uncurry_telegraphVelocity hT hσ).comp measurable_prodMk_left

/-- For measurable holding times and sign, the position at each time is measurable. -/
@[fun_prop]
theorem measurable_telegraphPosition (hT : ∀ n, Measurable (T n)) (hσ : Measurable σ) (t : ℝ) :
    Measurable (telegraphPosition c σ T t) := by
  have h : telegraphPosition c σ T t = fun ω ↦
      (if (0 : ℝ) ≤ t then (1 : ℝ) else -1) • ∫ s in Ι 0 t, telegraphVelocity c σ T s ω :=
    funext fun ω ↦ intervalIntegral.intervalIntegral_eq_integral_uIoc _ _ _ _
  rw [h]
  have hI : StronglyMeasurable fun ω ↦ ∫ s in Ι 0 t, telegraphVelocity c σ T s ω :=
    (measurable_uncurry_telegraphVelocity hT hσ).stronglyMeasurable.integral_prod_left
  exact (hI.const_smul (if (0 : ℝ) ≤ t then (1 : ℝ) else -1)).measurable

/-- For measurable holding times and sign, the position is jointly measurable in time and the
sample point. -/
@[fun_prop]
theorem measurable_uncurry_telegraphPosition (hT : ∀ n, Measurable (T n)) (hσ : Measurable σ) :
    Measurable (Function.uncurry (telegraphPosition c σ T)) :=
  measurable_uncurry_of_continuous_of_measurable (continuous_telegraphPosition c σ T)
    (measurable_telegraphPosition hT hσ)

variable {P : Measure Ω} {σ' : Ω → ℝ} {T' : ℕ → Ω → ℝ≥0}

/-- If the holding times and the signs agree almost everywhere, then almost everywhere the
velocities agree at all times. -/
theorem telegraphVelocity_congr_ae (hT : ∀ n, T n =ᵐ[P] T' n) (hσ : σ =ᵐ[P] σ') (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, telegraphVelocity c σ T t ω = telegraphVelocity c σ' T' t ω := by
  filter_upwards [renewalCountNat_congr_ae hT, hσ] with ω hω hs t
  simp only [telegraphVelocity_def, hω, hs]

/-- If the holding times and the signs agree almost everywhere, then almost everywhere the
positions agree at all times. -/
theorem telegraphPosition_congr_ae (hT : ∀ n, T n =ᵐ[P] T' n) (hσ : σ =ᵐ[P] σ') (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, telegraphPosition c σ T t ω = telegraphPosition c σ' T' t ω := by
  filter_upwards [telegraphVelocity_congr_ae hT hσ c] with ω hω t
  simp only [telegraphPosition_def, hω]

/-- For almost everywhere measurable holding times and sign, the velocity at each time is almost
everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_telegraphVelocity (hT : ∀ n, AEMeasurable (T n) P) (hσ : AEMeasurable σ P)
    (t : ℝ) : AEMeasurable (telegraphVelocity c σ T t) P :=
  (measurable_telegraphVelocity (fun n ↦ (hT n).measurable_mk) hσ.measurable_mk t).aemeasurable
    |>.congr <| (telegraphVelocity_congr_ae (fun n ↦ (hT n).ae_eq_mk.symm)
      hσ.ae_eq_mk.symm c).mono fun _ h ↦ h t

/-- For almost everywhere measurable holding times and sign, the position at each time is almost
everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_telegraphPosition (hT : ∀ n, AEMeasurable (T n) P) (hσ : AEMeasurable σ P)
    (t : ℝ) : AEMeasurable (telegraphPosition c σ T t) P :=
  (measurable_telegraphPosition (fun n ↦ (hT n).measurable_mk) hσ.measurable_mk t).aemeasurable
    |>.congr <| (telegraphPosition_congr_ae (fun n ↦ (hT n).ae_eq_mk.symm)
      hσ.ae_eq_mk.symm c).mono fun _ h ↦ h t

end TauCeti.Probability
