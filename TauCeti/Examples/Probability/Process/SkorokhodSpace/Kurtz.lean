/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
public import TauCeti.Probability.Process.Poisson.Filtered
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.BoundedInProbability
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Tight
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Process.Poisson.Martingale
import TauCeti.Probability.Process.SkorokhodSpace.Kurtz

/-!
# Examples: Kurtz's condition for Poisson processes, single jumps and spikes

Write `q = min (dist · ·) 1`. Kurtz's condition for random càdlàg paths `X i` bounds
`E[q (X i (t + u)) (X i t) ^ β * q (X i t) (X i (t - v)) ^ β | F i t]` by `E[γ δ i | F i t]`, for
`u ≤ δ` and `v ≤ min δ t`, where the `γ δ i` have small integrals for small `δ`. The one-sided
condition bounds `E[q (X i (t + u)) (X i t) ^ β | F i t]` in the same way.

* For a Poisson process `N` of rate `α` relative to a filtration `ℱ` and `β > 0`,
  `E[q (N (t + u)) (N t) ^ β | ℱ t] = 1 - exp (-α u)`. So Poisson processes with bounded rates
  satisfy the one-sided condition, with constant `γ δ i`, and their laws are tight.
* The paths `1_{[a, ∞)}` with one jump move by `1` between `t` and `t + u` if `t < a ≤ t + u`, but
  their products of a forward and a backward increment all vanish, for `β > 0`. So Kurtz's condition
  holds with `γ = 0`, and the point masses at these paths, with `a` bounded away from `0`, are
  tight.
* For the spikes `1_{[1, 1 + 1 / (n + 1))}` the product is `1` at `t = 1`, `u = v = 1 / (n + 1)`, so
  in Kurtz's condition for a horizon `T ≥ 1` the integral of the positive part of `γ δ n` is at
  least `1` as soon as `1 / (n + 1) ≤ δ`. The condition fails, in accordance with the fact that the
  point masses at the spikes are not tight.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Cadlag TauCeti.Probability TauCeti.Examples.SkorokhodFiniteDimensional
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.Kurtz

section Poisson

/-- For a Poisson process `N` of rate `α` relative to `ℱ` and `β > 0`, the conditional expectation
of `min (dist (N (t + u)) (N t)) 1 ^ β` given `ℱ t` is the probability `1 - exp (-α u)` that `N`
jumps in `(t, t + u]`. -/
theorem condExp_min_dist_rpow_of_isFilteredPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 m} {α : ℝ≥0} {N : ℝ≥0 → Ω → ℝ}
    (hN : IsFilteredPoissonProcess ℱ α N P) {β : ℝ} (hβ : 0 < β) (t u : ℝ≥0) :
    P[fun ω ↦ min (dist (N (t + u) ω) (N t ω)) 1 ^ β | ℱ t] =ᵐ[P]
      fun _ ↦ 1 - Real.exp (-(α * u)) := by
  simp only [Real.dist_eq]
  have hφ : Measurable fun x : ℝ ↦ min |x| 1 ^ β :=
    (continuous_abs.measurable.min measurable_const).pow_const β
  refine (hN.condExp_comp_sub_eq_integral le_self_add hφ.stronglyMeasurable).trans
    (.of_forall fun _ ↦ ?_)
  -- The increment is a natural number, so its truncation is the indicator of a jump.
  have hind : (fun ω ↦ min |N (t + u) ω - N t ω| 1 ^ β) =ᵐ[P]
      {ω | 1 ≤ N (t + u) ω - N t ω}.indicator 1 := by
    filter_upwards [(hN.hasLaw_sub (le_self_add : t ≤ t + u)).ae_exists_nat_eq_of_map_natCast]
      with ω ⟨k, hk⟩
    rw [Pi.sub_apply] at hk
    rcases k.eq_zero_or_pos with rfl | hpos
    · simp [hk, hβ.ne']
    · have h1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hpos
      simp [hk, h1]
  have hset : MeasurableSet {ω | 1 ≤ N (t + u) ω - N t ω} :=
    measurableSet_le measurable_const ((hN.measurable _).sub (hN.measurable _))
  rw [integral_congr_ae hind, integral_indicator_one hset, hN.measureReal_one_le_sub le_self_add,
    NNReal.coe_add, add_sub_cancel_left]

-- **Poisson processes with bounded rates have tight laws**, by the one-sided form of Kurtz's
-- criterion with the constant functions `γ δ i = 1 - exp (-R δ)`. The filtrations are arbitrary.
example {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    {ℱ : ∀ i, Filtration ℝ≥0 (m i)} {α : ι → ℝ≥0} {R : ℝ≥0} (hα : ∀ i, α i ≤ R)
    {X : ∀ i, Ω i → Cadlag ℝ}
    (hX : ∀ i, IsFilteredPoissonProcess (ℱ i) (α i) (fun t ω ↦ X i ω t) (P i)) :
    IsTightMeasureSet (range fun i ↦ (P i).map (X i)) := by
  have (i : ι) := (hX i).isProbabilityMeasure
  refine isTightMeasureSet_of_kurtz_forward (fun i ↦ (hX i).adapted) dense_univ (fun t _ ↦ ?_)
    fun T ↦ ⟨1, zero_le_one, fun δ _ _ ↦ 1 - Real.exp (-(R * δ)), .of_forall fun δ ↦
      .of_forall fun i t _ u hu ↦ ?_, ?_⟩
  -- The values at time `t` have means `α i t ≤ R t`.
  · refine (isBoundedInProbabilityAlong_of_eLpNorm_le (p := 1) (C := ENNReal.ofReal (R * t))
      one_ne_zero ENNReal.one_ne_top ENNReal.ofReal_ne_top <| .of_forall fun i ↦ ?_)
      |>.isTightMeasureSet_range_map
    have hint : Integrable (fun ω ↦ X i ω t) (P i) :=
      memLp_one_iff_integrable.1 (by simpa using (hX i).memLp_eval t 1)
    have h0 : 0 ≤ᵐ[P i] fun ω ↦ X i ω t := by
      filter_upwards [(hX i).ae_exists_nat_eq t] with ω ⟨k, hk⟩
      simp [hk]
    rw [eLpNorm_one_eq_lintegral_eNorm hint.1, lintegral_congr_ae (h0.mono fun ω hω ↦
      Real.eNorm_of_nonneg hω), ← ofReal_integral_eq_lintegral_ofReal hint h0,
      (hX i).integral_eval t]
    gcongr
    exact hα i
  · refine (condExp_min_dist_rpow_of_isFilteredPoissonProcess (hX i) one_pos t u).trans_le ?_
    rw [condExp_const ((ℱ i).le t)]
    refine .of_forall fun _ ↦ ?_
    dsimp only
    gcongr
    exact hα i
  · have hlim : Tendsto (fun δ : ℝ≥0 ↦ ENNReal.ofReal (1 - Real.exp (-(R * δ)))) (𝓝[>] 0)
        (𝓝 0) := by
      have hcont : Continuous fun δ : ℝ≥0 ↦ ENNReal.ofReal (1 - Real.exp (-(R * δ))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun δ ↦ limsup_le_of_le (by isBoundedDefault) (.of_forall fun i ↦ ?_)
    simp

end Poisson

/-- A path `1_{[a, ∞)}` with one jump does not move both between `t - v` and `t` and between `t` and
`t + u`. -/
theorem min_dist_unitStep_rpow_mul_eq_zero (a t u v : ℝ≥0) {β : ℝ} (hβ : 0 < β) :
    min (dist (unitStep a (t + u)) (unitStep a t)) 1 ^ β *
      min (dist (unitStep a t) (unitStep a (t - v))) 1 ^ β = 0 := by
  rcases le_or_gt a t with h | h
  · simp [unitStep_apply, h, h.trans le_self_add, hβ.ne']
  · simp [unitStep_apply, h.not_ge, (tsub_le_self.trans_lt h).not_ge, hβ.ne']

-- The forward increment alone is `1` if the jump comes in `(t, t + u]`.
example {a t u : ℝ≥0} (hta : t < a) (hau : a ≤ t + u) (β : ℝ) :
    min (dist (unitStep a (t + u)) (unitStep a t)) 1 ^ β = 1 := by
  simp [unitStep_apply, hta.not_ge, hau]

-- Kurtz's criterion with `γ = 0`: the point masses at the paths `1_{[a i, ∞)}` are tight if the
-- jump times `a i` are bounded away from `0`.
example {ι : Type*} {a : ι → ℝ≥0} {c : ℝ≥0} (hc : 0 < c) (ha : ∀ i, c ≤ a i) :
    IsTightMeasureSet (range fun i ↦ Measure.dirac (unitStep (a i))) := by
  have h := isTightMeasureSet_of_kurtz (μ := fun _ : ι ↦ Measure.dirac ())
    (F := fun _ ↦ (⊤ : Filtration ℝ≥0 inferInstance)) (X := fun i _ ↦ unitStep (a i))
    (fun _ _ ↦ measurable_const) dense_univ (fun t _ ↦ ?_)
    (fun T ↦ ⟨1, zero_le_one, fun _ _ _ ↦ 0, .of_forall fun δ ↦ .of_forall fun i t _ u _ v _ ↦ ?_,
      ?_⟩) (β₀ := 1) ?_
  · simpa only [Measure.map_dirac] using h
  · refine (isBoundedInProbabilityAlong_of_norm_le (C := 1) <| .of_forall fun i ↦
      .of_forall fun _ ↦ ?_).isTightMeasureSet_range_map
    rw [unitStep_apply]
    split_ifs <;> simp
  · simp only [min_dist_unitStep_rpow_mul_eq_zero _ _ _ _ one_pos]
    rfl
  · simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hc] with δ hδ
    have hstep (i : ι) : unitStep (a i) δ = unitStep (a i) 0 := by
      simp [unitStep_apply, (hδ.2.trans_le (ha i)).not_ge, (hc.trans_le (ha i)).ne']
    simp [hstep]

/-- The spike `1_{[1, 1 + 1 / (n + 1))}` moves by `1` within time `1 / (n + 1)` both before and
after time `1`. -/
theorem min_dist_spike_rpow_mul_eq_one (n : ℕ) (β : ℝ) :
    min (dist (spike n (1 + 1 / (n + 1))) (spike n 1)) 1 ^ β *
      min (dist (spike n 1) (spike n (1 - 1 / (n + 1)))) 1 ^ β = 1 := by
  have h : ¬ (1 : ℝ≥0) ≤ 1 - 1 / (n + 1) := (tsub_lt_self one_pos (by positivity)).not_ge
  have h' : (1 : ℝ≥0) - 1 / (n + 1) < 1 + 1 / (n + 1) := tsub_le_self.trans_lt (by simp)
  simp only [spike_apply, unitStep_apply, h, h', lt_self_iff_false]
  simp

-- So a `γ δ n` as in Kurtz's condition for the spikes, at the horizon `1`, has a positive part of
-- integral at least `1` if `1 / (n + 1) ≤ δ`, whatever the filtration and the exponent.
example {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {β : ℝ} {γ : Ω → ℝ} {δ : ℝ≥0} {n : ℕ} (hn : 1 / ((n : ℝ≥0) + 1) ≤ δ)
    (h : ∀ t ≤ (1 : ℝ≥0), ∀ u ≤ δ, ∀ v ≤ min δ t,
      P[fun _ ↦ min (dist (spike n (t + u)) (spike n t)) 1 ^ β *
        min (dist (spike n t) (spike n (t - v))) 1 ^ β | F t] ≤ᵐ[P] P[γ | F t]) :
    1 ≤ ∫⁻ ω, ENNReal.ofReal (γ ω) ∂P := by
  have h1 : 1 / ((n : ℝ≥0) + 1) ≤ 1 := div_le_one_of_le₀ le_add_self zero_le
  have hle := TauCeti.MeasureTheory.setLIntegral_ofReal_le_of_condExp_le_condExp (F.le 1)
    (integrable_const _) (.of_forall fun _ ↦ by positivity) (h 1 le_rfl _ hn _ (le_min hn h1)) .univ
  simpa only [min_dist_spike_rpow_mul_eq_one, ENNReal.ofReal_one, Measure.restrict_univ,
    lintegral_one, measure_univ] using hle

end TauCeti.Examples.Kurtz
