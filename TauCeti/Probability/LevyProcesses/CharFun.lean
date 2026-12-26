/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Analysis.Complex.ContinuousLog.DistLog
public import TauCeti.Probability.LevyProcesses.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Topology.Instances.NNRat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# The law at time `t` of a Lévy process in law

Let `X` be a Lévy process in law and `φ t = charFun (P.map (X t))` the characteristic function of
`X t`. We show that `φ (s + t) = φ s * φ t`, that `t ↦ φ t u` is continuous, that `φ t` has no
zeros, and that `φ t u = exp (t * distLog (φ 1) u)`, with `TauCeti.distLog` the distinguished
logarithm. So the law of `X 1` determines the law of every `X t`. When the law of `X 1` has a
Lévy–Khintchine exponent `ψ`, that is a continuous `ψ` with `ψ 0 = 0` and `φ 1 = exp ∘ ψ`, then
`distLog (φ 1) = ψ` (`TauCeti.distLog_cexp`) and `φ t = exp (t ψ)`.

The proof follows Sato: `φ (1 / n)` is a continuous `n`-th root of `φ 1` with value `1` at `0`, so
it is `exp (distLog (φ 1) / n)` (`TauCeti.eq_cexp_distLog_div`); this gives the formula at rational
times, and continuity in probability extends it to all times.

## Main results

* `TauCeti.IsLevyProcessInLaw.charFun_map_add`: `φ (s + t) = φ s * φ t`.
* `TauCeti.IsLevyProcessInLaw.continuous_charFun_map`: `t ↦ φ t u` is continuous.
* `TauCeti.IsLevyProcessInLaw.charFun_map_ne_zero`: `φ t u ≠ 0`.
* `TauCeti.IsLevyProcessInLaw.charFun_map_eq_cexp_mul_distLog`:
  `φ t u = exp (t * distLog (φ 1) u)`.
* `TauCeti.IsLevyProcessInLaw.map_eval_eq`: two Lévy processes in law whose values at time `1`
  have the same law have the same law at every time.
* `TauCeti.tendstoInMeasure_of_charFun_map_sub`: a process is continuous in probability if the
  characteristic functions of its increments tend to `1` with the length of the interval.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 7.10.
-/

public section

open MeasureTheory ProbabilityTheory Filter Complex BoundedContinuousFunction
open scoped NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- **Continuity in probability from characteristic functions.** Let `φ r` be the characteristic
function of the increments of `X` over all intervals of length `r`. If `φ r → 1` pointwise as
`r → 0`, then `X` is continuous in probability. -/
theorem tendstoInMeasure_of_charFun_map_sub {φ : ℝ≥0 → ℝ → ℂ}
    (hm : ∀ t, AEMeasurable (X t) P)
    (h : ∀ s t, s ≤ t → charFun (P.map fun ω ↦ X t ω - X s ω) = φ (t - s))
    (hφ : ∀ u, Tendsto (φ · u) (𝓝 0) (𝓝 1)) (t : ℝ≥0) :
    TendstoInMeasure P X (𝓝 t) (X t) := by
  -- At the frequency `0` the hypotheses say that `P` has total mass `1`.
  have hone : P.real Set.univ = 1 := by
    have hmass (r : ℝ≥0) : φ r 0 = (P.real Set.univ : ℂ) := by
      have hsub : AEMeasurable (fun ω ↦ X r ω - X 0 ω) P := (hm r).sub (hm 0)
      rw [← tsub_zero r, ← h 0 r zero_le, charFun_zero,
        map_measureReal_apply_of_aemeasurable hsub .univ, Set.preimage_univ]
    have hlim := hφ 0
    simp only [hmass] at hlim
    exact_mod_cast tendsto_nhds_unique tendsto_const_nhds hlim
  have : IsProbabilityMeasure P := isProbabilityMeasure_iff_real.2 hone
  -- Ordered endpoints handle the approach to `t` from either side.
  let D (s : ℝ≥0) (ω : Ω) := X (max s t) ω - X (min s t) ω
  have hD (s) : AEMeasurable (D s) P := (hm _).sub (hm _)
  have hweak : TendstoInDistribution D (𝓝 t) (D t) (fun _ ↦ P) P := by
    refine (tendstoInDistribution_iff_forall_seq_tendsto hD (hD t)).mpr fun u hu ↦
      .of_tendsto_charFun (fun n ↦ hD (u n)) (hD t) fun v ↦ ?_
    have hgap : Tendsto (fun s ↦ max s t - min s t) (𝓝 t) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun s : ℝ≥0 ↦ max s t - min s t).tendsto t
    have hDt : charFun (P.map (D t)) v = 1 := by simp [D, charFun_dirac]
    rw [hDt]
    exact (((hφ v).comp hgap).comp hu).congr fun n ↦
      (congrFun (h _ _ min_le_max) v).symm
  refine tendstoInMeasure_iff_norm.mpr fun ε hε ↦ ?_
  let A := {x : ℝ | ε ≤ ‖x‖}
  have hA : IsClosed A := isClosed_le continuous_const continuous_norm
  have hzero : P (D t ⁻¹' A) = 0 := by simp [D, A, Set.preimage, hε.not_ge]
  have hlim := hweak.tendsto_measure_preimage_of_null_frontier (s := A)
    (measure_mono_null (Set.preimage_mono hA.frontier_subset) hzero)
  rw [hzero] at hlim
  refine hlim.congr fun s ↦ congrArg P ?_
  ext ω
  rcases le_total s t with hst | hts
  · simp [D, A, max_eq_right hst, min_eq_left hst, norm_sub_rev]
  · simp [D, A, max_eq_left hts, min_eq_right hts]

namespace IsLevyProcessInLaw

/-- The characteristic function of `X 0` is `1`. -/
lemma charFun_map_zero (hX : IsLevyProcessInLaw X P) : charFun (P.map (X 0)) = 1 := by
  ext u
  simp [hX.map_eval_zero, charFun_dirac]

/-- The characteristic function of `X (s + t)` is the product of those of `X s` and `X t`. -/
lemma charFun_map_add (hX : IsLevyProcessInLaw X P) (s t : ℝ≥0) :
    charFun (P.map (X (s + t))) = charFun (P.map (X s)) * charFun (P.map (X t)) := by
  have := hX.isProbabilityMeasure
  -- `X (s + t)` is the sum of `X s` and the independent increment `X (s + t) - X s`, which has
  -- the law of `X t`.
  have h := (hX.indepFun_eval_sub (le_self_add : s ≤ s + t)).charFun_map_add_eq_mul
    (hX.aemeasurable s) ((hX.measurable _).sub (hX.measurable s)).aemeasurable
  rwa [add_sub_cancel, hX.map_eval_add_sub] at h

/-- The characteristic function of `X (n • t)` is the `n`-th power of that of `X t`. -/
lemma charFun_map_nsmul (hX : IsLevyProcessInLaw X P) (n : ℕ) (t : ℝ≥0) :
    charFun (P.map (X (n • t))) = charFun (P.map (X t)) ^ n := by
  induction n with
  | zero => simp [hX.charFun_map_zero]
  | succ n ih => rw [succ_nsmul, hX.charFun_map_add, ih, pow_succ]

/-- For fixed `u`, the characteristic function of `X t` at `u` depends continuously on `t`. -/
lemma continuous_charFun_map (hX : IsLevyProcessInLaw X P) (u : ℝ) :
    Continuous fun t ↦ charFun (P.map (X t)) u := by
  have := hX.isProbabilityMeasure
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  -- `X` is continuous in probability, hence in distribution.
  have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ hX.aemeasurable
    (hX.aemeasurable t)).1 ((hX.tendstoInMeasure t).tendstoInDistribution hX.aemeasurable)
    (innerProbChar u)
  simpa only [ContinuousAt, charFun_eq_integral_innerProbChar,
    integral_map (hX.aemeasurable _) (innerProbChar u).continuous.aestronglyMeasurable] using h

/-- The characteristic function of `X t` has no zeros. -/
lemma charFun_map_ne_zero (hX : IsLevyProcessInLaw X P) (t : ℝ≥0) (u : ℝ) :
    charFun (P.map (X t)) u ≠ 0 := by
  -- `φ (t / n) u → φ 0 u = 1`, so `φ (t / n) u ≠ 0` for some `n ≠ 0`, and
  -- `φ t u = φ (t / n) u ^ n`.
  have h : Tendsto (fun n : ℕ ↦ charFun (P.map (X (t / n))) u) atTop (𝓝 1) := by
    simpa [hX.charFun_map_zero, Function.comp_def] using
      ((hX.continuous_charFun_map u).tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat t)
  obtain ⟨n, hn, hne⟩ := ((eventually_ne_atTop 0).and (h.eventually_ne one_ne_zero)).exists
  have ht : n • (t / n) = t := by rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
  rw [← ht, hX.charFun_map_nsmul, Pi.pow_apply]
  exact pow_ne_zero n hne

/-- **The law at time `t`.** For a Lévy process in law, the characteristic function of `X t` is
`exp (t * distLog φ)`, where `distLog φ` is the distinguished logarithm of the characteristic
function `φ` of `X 1`. -/
theorem charFun_map_eq_cexp_mul_distLog (hX : IsLevyProcessInLaw X P) (t : ℝ≥0) (u : ℝ) :
    charFun (P.map (X t)) u = cexp (t * distLog (charFun (P.map (X 1))) u) := by
  have := hX.isProbabilityMeasure
  set L := distLog (charFun (P.map (X 1)))
  -- `φ (1 / n)` is a continuous `n`-th root of `φ 1` with value `1` at `0`.
  have hroot (n : ℕ) (hn : n ≠ 0) : charFun (P.map (X (1 / n))) = fun u ↦ cexp (L u / n) := by
    refine eq_cexp_distLog_div (hX.charFun_map_ne_zero 1) continuous_charFun (by simp) hn
      fun u ↦ ?_
    rw [← Pi.pow_apply, ← hX.charFun_map_nsmul, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.2 hn)]
  -- Hence the formula holds at rational times, and by continuity at all times.
  have hrat (q : ℚ≥0) : charFun (P.map (X q)) u = cexp ((q : ℝ≥0) * L u) := by
    have hq : (q : ℝ≥0) = q.num • (1 / q.den : ℝ≥0) := by
      rw [NNRat.cast_def, nsmul_eq_mul, mul_one_div]
    rw [hq, hX.charFun_map_nsmul, Pi.pow_apply, hroot _ q.den_ne_zero, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hcont : Continuous fun t : ℝ≥0 ↦ cexp (t * L u) := by fun_prop
  refine congrFun ((hX.continuous_charFun_map u).ext_on NNRat.denseRange_cast_nnreal hcont ?_) t
  rintro _ ⟨q, rfl⟩
  exact hrat q

/-- **The law of `X 1` determines the law of `X t`.** Two Lévy processes in law, on any two
measure spaces, whose values at time `1` have the same law have the same law at every time. -/
theorem map_eval_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {X' : ℝ≥0 → Ω' → ℝ} (hX : IsLevyProcessInLaw X P) (hX' : IsLevyProcessInLaw X' P')
    (h1 : P.map (X 1) = P'.map (X' 1)) (t : ℝ≥0) : P.map (X t) = P'.map (X' t) := by
  have := hX.isProbabilityMeasure
  have := hX'.isProbabilityMeasure
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [hX.charFun_map_eq_cexp_mul_distLog, hX'.charFun_map_eq_cexp_mul_distLog, h1]

end IsLevyProcessInLaw

end TauCeti
