/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Basic.NNReal.MonotoneAdditive
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.InfinitelyDivisible.SubmultiplicativeMoment
import TauCeti.Probability.LevyProcesses.CharFun
import TauCeti.Probability.LevyProcesses.Triplet

/-!
# Moments of a Lévy process

Let `X` be a Lévy process in law. Its moments propagate from any positive time to every time:
if some `X s`, `s ≠ 0`, is in `Lᵖ`, so is every `X t`. The mean and the variance are linear in
time: `E[X t] = t E[X 1]` and `Var[X t] = t Var[X 1]`. These identities hold for the totalized
integral and variance of Mathlib, with no moment hypothesis: without a first (second) moment at
time `1` there is none at any time `t ≠ 0`, and both sides vanish.

The mean is identified through characteristic functions: `charFun (X t) = exp (t L)` with
`L = distLog (charFun (X 1))`, and differentiating at `0` gives `i E[X t] = t L'(0) = t i E[X 1]`.
The variance is additive along time by independence of increments and nonnegative, hence
monotone and linear in `t` (`Monotone.apply_eq_mul_of_map_add`).

Whether `X t`, `t ≠ 0`, has a given moment is decided by the large jumps, uniformly in `t`. Let `ν`
be the Lévy measure of a triplet of the law of `X 1`. For `f ≥ 0` measurable with
`f (x + y) ≤ K * f x * f y`, `E[f (X t)] < ∞` if and only if `∫_{|x| > 1} f dν < ∞`. The functions
`exp (θ * x)` and `max 1 |x| ^ p` give the exponential moments and the moments of order `p`.

## Main results

* `TauCeti.IsLevyProcessInLaw.memLp_eval`: if `X s` is in `Lᵖ` for some `s ≠ 0`, so is every
  `X t`.
* `TauCeti.IsLevyProcessInLaw.integrable_eval`: if `X 1` is integrable, so is every `X t`.
* `TauCeti.IsLevyProcessInLaw.integral_eval`: `E[X t] = t E[X 1]`.
* `TauCeti.IsLevyProcessInLaw.variance_eval`: `Var[X t] = t Var[X 1]`.
* `TauCeti.IsLevyProcessInLaw.integrable_comp_eval_iff_of_le_mul`: the criterion for the
  integrability of `f (X t)`, `f` submultiplicative.
* `TauCeti.IsLevyProcessInLaw.integrable_exp_mul_eval_iff`,
  `TauCeti.IsLevyProcessInLaw.memLp_eval_iff`: exponential moments and `p`-th moments of `X t`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 25.3 and Example 25.12.
-/

public section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal ENNReal Topology
open Set (Icc)

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- If `X s` is in `Lᵖ` for some `s ≠ 0`, then so is every `X t`. -/
theorem memLp_eval (hX : IsLevyProcessInLaw X P) {p : ℝ≥0∞} {s : ℝ≥0} (hs : s ≠ 0)
    (hXs : MemLp (X s) p P) (t : ℝ≥0) : MemLp (X t) p P := by
  have := hX.isProbabilityMeasure
  -- For `t ≤ s`, `X s = X t + (X s - X t)` with independent summands.
  have hle (t : ℝ≥0) (ht : t ≤ s) : MemLp (X t) p P :=
    (hX.indepFun_eval_sub ht).memLp_left_of_memLp_add (hX.aemeasurable t).aestronglyMeasurable
      ((hX.measurable s).sub (hX.measurable t)).aestronglyMeasurable (by simpa using hXs)
  -- An increment over an interval of length `s` has the law of `X s`.
  have hstep (r : ℝ≥0) (hr : MemLp (X r) p P) : MemLp (X (r + s)) p P := by
    have hinc : MemLp (fun ω ↦ X (r + s) ω - X r ω) p P :=
      (hX.identDistrib_eval_add_sub r s).memLp_iff.2 hXs
    convert hr.add hinc using 1
    ext ω
    simp
  obtain ⟨n, hn⟩ := Archimedean.arch t (pos_iff_ne_zero.2 hs)
  rw [nsmul_eq_mul] at hn
  induction n generalizing t with
  | zero => exact hle t (by simp_all)
  | succ n ih =>
    rcases le_total t s with ht | ht
    · exact hle t ht
    · have := hstep (t - s) (ih (t - s) (tsub_le_iff_right.2 (by simpa [add_one_mul] using hn)))
      rwa [tsub_add_cancel_of_le ht] at this

/-- If `X 1` is integrable, then so is every `X t`. -/
theorem integrable_eval (hX : IsLevyProcessInLaw X P) (h1 : Integrable (X 1) P) (t : ℝ≥0) :
    Integrable (X t) P := by
  rw [← memLp_one_iff_integrable] at h1 ⊢
  exact hX.memLp_eval one_ne_zero h1 t

/-- **The mean of a Lévy process.** `E[X t] = t E[X 1]`. Without a first moment both sides are
`0` (Mathlib's integral convention). -/
theorem integral_eval (hX : IsLevyProcessInLaw X P) (t : ℝ≥0) :
    ∫ ω, X t ω ∂P = t * ∫ ω, X 1 ω ∂P := by
  have := hX.isProbabilityMeasure
  by_cases h1 : Integrable (X 1) P
  swap
  · -- `X 0 = 0` almost surely, and for `t ≠ 0` the variable `X t` is not integrable either.
    rcases eq_or_ne t 0 with rfl | ht
    · rw [integral_congr_ae hX.ae_eval_zero, NNReal.coe_zero, zero_mul]
      exact integral_zero _ _
    · rw [integral_undef h1, mul_zero, integral_undef]
      rw [← memLp_one_iff_integrable] at h1 ⊢
      exact fun ht1 ↦ h1 (hX.memLp_eval ht ht1 1)
  -- The characteristic function of `X s` has derivative `I * E[X s]` at `0`.
  have hderiv (s : ℝ≥0) : HasDerivAt (charFun (P.map (X s))) (I * ∫ ω, X s ω ∂P) 0 := by
    have hd := hasDerivAt_charFun_zero ((integrable_map_measure aestronglyMeasurable_id
      (hX.aemeasurable s)).2 (hX.integrable_eval h1 s))
    rwa [integral_map (f := fun x : ℝ ↦ x) (hX.aemeasurable s) aestronglyMeasurable_id] at hd
  -- The distinguished logarithm `L` of `charFun (X 1)` is `log ∘ charFun (X 1)` near `0`, so it
  -- has derivative `I * E[X 1]` at `0`.
  set L := distLog (charFun (P.map (X 1)))
  have hL0 : L 0 = 0 := distLog_apply_zero _
  have hLc : Continuous L :=
    continuous_distLog continuous_charFun (by simp) (hX.charFun_map_ne_zero 1)
  have hφ (s : ℝ≥0) : charFun (P.map (X s)) = fun u ↦ cexp (s * L u) :=
    funext (hX.charFun_map_eq_cexp_mul_distLog s)
  have hLlog : (fun u ↦ log (charFun (P.map (X 1)) u)) =ᶠ[𝓝 0] L := by
    have hopen : IsOpen {z : ℂ | -Real.pi < z.im ∧ z.im < Real.pi} :=
      (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
    filter_upwards [hLc.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds (by simp [hL0, Real.pi_pos]))] with u hu
    simp only [hφ 1, NNReal.coe_one, ofReal_one, one_mul]
    exact log_exp hu.1 hu.2.le
  have hL : HasDerivAt L (I * ∫ ω, X 1 ω ∂P) 0 := by
    have h0 : charFun (P.map (X 1)) 0 = 1 := by simp
    have h := (hderiv 1).clog_real (by simp [h0])
    rw [h0, div_one] at h
    exact h.congr_of_eventuallyEq hLlog.symm
  -- Hence `charFun (X t) = exp (t * L)` has derivative `t * I * E[X 1]` at `0`.
  have ht := (hL.const_mul (t : ℂ)).cexp
  rw [hL0, mul_zero, exp_zero, one_mul, ← hφ] at ht
  have h := (hderiv t).unique ht
  have h' : I * ((∫ ω, X t ω ∂P : ℝ) : ℂ) = I * ((t * ∫ ω, X 1 ω ∂P : ℝ) : ℂ) := by
    rw [h]; push_cast; ring
  exact_mod_cast mul_left_cancel₀ I_ne_zero h'

/-- **The variance of a Lévy process.** `Var[X t] = t Var[X 1]`. Without a second moment both
sides are `0` (Mathlib's variance convention). -/
theorem variance_eval (hX : IsLevyProcessInLaw X P) (t : ℝ≥0) :
    variance (X t) P = t * variance (X 1) P := by
  have := hX.isProbabilityMeasure
  by_cases h1 : MemLp (X 1) 2 P
  swap
  · -- `X 0 = 0` almost surely, and for `t ≠ 0` the variable `X t` has no second moment either.
    rcases eq_or_ne t 0 with rfl | ht
    · rw [variance_congr (Y := 0) hX.ae_eval_zero, variance_zero, NNReal.coe_zero, zero_mul]
    · rw [variance_of_not_memLp (hX.aemeasurable 1).aestronglyMeasurable h1, mul_zero,
        variance_of_not_memLp (hX.aemeasurable t).aestronglyMeasurable
          fun ht2 ↦ h1 (hX.memLp_eval ht ht2 1)]
  have hmem (s : ℝ≥0) : MemLp (X s) 2 P := hX.memLp_eval one_ne_zero h1 s
  -- Variances of independent increments add up.
  have hadd (s t : ℝ≥0) : variance (X (s + t)) P = variance (X s) P + variance (X t) P := by
    have hid : IdentDistrib (X (s + t) - X s) (X t) P P := hX.identDistrib_eval_add_sub s t
    have h := IndepFun.variance_add (hmem s) (hid.memLp_iff.2 (hmem t))
      (hX.indepFun_eval_sub le_self_add)
    rwa [add_sub_cancel, hid.variance_eq] at h
  refine Monotone.apply_eq_mul_of_map_add (f := fun s ↦ variance (X s) P) ?_ hadd t
  intro s t hst
  simp only
  rw [← add_tsub_cancel_of_le hst, hadd]
  exact le_add_of_nonneg_right (variance_nonneg _ _)

section LevyMeasure

variable {T : LevyTriplet} {t : ℝ≥0}

/-- **Submultiplicative moments of a Lévy process.** Let `f ≥ 0` be measurable with
`f (x + y) ≤ K * f x * f y`, and let the law of `X 1` have the triplet `T`, with Lévy measure `ν`.
At every time `t ≠ 0`, `f (X t)` is integrable if and only if `∫_{|x| > 1} f dν < ∞`. -/
theorem integrable_comp_eval_iff_of_le_mul (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (ht : t ≠ 0) {f : ℝ → ℝ} {K : ℝ} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x y, f (x + y) ≤ K * f x * f y) :
    Integrable (fun ω ↦ f (X t ω)) P ↔ IntegrableOn f (Icc (-1) 1)ᶜ T.levyMeasure := by
  rw [← Function.comp_def, ← integrable_map_measure hfm.aestronglyMeasurable (hX.aemeasurable t),
    (hX.hasLevyTriplet_map hT t).integrable_iff_of_le_mul hfm hf0 hf, LevyTriplet.smul_levyMeasure,
    IntegrableOn, Measure.restrict_smul]
  exact integrable_smul_measure (ENNReal.coe_ne_zero.2 ht) ENNReal.coe_ne_top

/-- **Exponential moments of a Lévy process.** If the law of `X 1` has the triplet `T`, with Lévy
measure `ν`, then at every time `t ≠ 0` and for every real `θ`, `exp (θ * X t)` is integrable if and
only if `∫_{|x| > 1} e^{θ x} dν < ∞`. -/
theorem integrable_exp_mul_eval_iff (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (ht : t ≠ 0) (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * X t ω)) P ↔
      IntegrableOn (fun x ↦ Real.exp (θ * x)) (Icc (-1) 1)ᶜ T.levyMeasure :=
  hX.integrable_comp_eval_iff_of_le_mul hT ht (f := fun x ↦ Real.exp (θ * x)) (K := 1)
    (by fun_prop) (fun _ ↦ (Real.exp_pos _).le) fun x y ↦ by rw [one_mul, mul_add, Real.exp_add]

/-- **Moments of a Lévy process.** If the law of `X 1` has the triplet `T`, with Lévy measure `ν`,
then at every time `t ≠ 0` and for `p < ∞`, `X t` has a finite `p`-th moment if and only if
`∫_{|x| > 1} |x| ^ p dν < ∞`. -/
theorem memLp_eval_iff (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T)
    (ht : t ≠ 0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (X t) p P ↔ MemLp id p (T.levyMeasure.restrict (Icc (-1) 1)ᶜ) := by
  rw [← Function.id_comp (X t), ← memLp_map_measure_iff aestronglyMeasurable_id (hX.aemeasurable t),
    ← hT.memLp_id_iff hp, memLp_map_measure_iff aestronglyMeasurable_id (hX.aemeasurable t),
    memLp_map_measure_iff aestronglyMeasurable_id (hX.aemeasurable 1)]
  exact ⟨fun h ↦ hX.memLp_eval ht h 1, fun h ↦ hX.memLp_eval one_ne_zero h t⟩

end LevyMeasure

end TauCeti.IsLevyProcessInLaw
