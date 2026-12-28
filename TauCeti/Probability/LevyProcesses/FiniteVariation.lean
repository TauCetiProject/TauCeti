/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.LevyProcesses.Triplet
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.ExpNegBounds
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecificLimits.ENNReal
import TauCeti.MeasureTheory.Function.BoundedVariation
import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.Probability.InfinitelyDivisible.FiniteVariation
import TauCeti.Probability.LevyProcesses.SmallTime
import TauCeti.Topology.EMetricSpace.BoundedVariation.RightContinuous

/-!
# Lévy processes with paths of finite variation

Let `X` be a Lévy process whose law at time `1` has the triplet `(b, σ², ν)`. Almost every path of
`X` has bounded variation on every bounded time interval if and only if `σ² = 0` and
`∫ min (1, |x|) dν < ∞` (`TauCeti.IsLevyProcess.ae_boundedVariationOn_iff`).

The proof reads the variation `V` of the path on `[0, t]` off the uniform grids. Almost every path
is right-continuous, so almost surely the sums of the absolute increments along the grid of mesh
`t / n` tend to `V`, finite or not. The increments are independent with the law of `X (t / n)`,
hence for `0 ≤ c ≤ ∞`

`E e^{-c V} = lim (E e^{-c |X_{t/n}|})ⁿ`,  with `e^{-c ∞} = 0` for `c > 0` and `e^{-∞ 0} = 1`

(`TauCeti.IsLevyProcess.tendsto_lintegral_expNeg_pow`). Neither direction uses the Lévy–Itô
decomposition.

* If `t > 0` and `V < ∞` with positive probability, the limit for `c = 1` is positive, so
  `E min (|X_s|, 1) = O(s)` along `s = t / n`. The small-time behaviour of `X` away from the origin
  then bounds `∫ min (1, |x|) dν`, and the characteristic function of `X_s` shows that the exponent
  `ψ` grows at most linearly, while `σ² u² / 2 ≤ -Re ψ(u)`; so `σ² = 0`
  (`TauCeti.IsLevyProcessInLaw.lintegral_min_one_abs_le_of_frequently` and
  `TauCeti.IsLevyProcessInLaw.gaussVar_eq_zero_of_frequently`).
* If `σ² = 0` and `∫ min (1, |x|) dν < ∞`, the law of `X_s` is that of a drift plus the sum of the
  points of a Poisson random measure of intensity `s ν`, which bounds `E e^{-c |X_s|}` from below
  (`TauCeti.HasLevyTriplet.expNeg_le_lintegral_expNeg`). With `d = b - ∫ x 1_{|x| ≤ 1} dν` this
  gives `E e^{-c V} ≥ exp (-t (c |d| + ∫ (1 - e^{-c |x|}) dν))`, which tends to `1` as `c → 0`.

So either almost every path has bounded variation on every bounded interval, or almost every path
has unbounded variation on every interval `[s, t]`, `s < t`
(`TauCeti.IsLevyProcess.ae_forall_not_boundedVariationOn`). Both conditions are needed: Brownian
motion has the triplet `(0, 1, 0)`, and the Cauchy process, with `ν(dx) = dx / (π x²)`, has `σ² = 0`
and `∫ min (1, |x|) dν = ∞`.

## Main results

* `TauCeti.IsLevyProcess.tendsto_lintegral_expNeg_pow`: the Laplace transform of the variation.
* `TauCeti.IsLevyProcess.expNeg_le_lintegral_expNeg_eVariationOn`: its lower bound.
* `TauCeti.IsLevyProcess.ae_boundedVariationOn` and
  `TauCeti.IsLevyProcess.gaussVar_eq_zero_and_lintegral_lt_top_of_frequently_boundedVariationOn`:
  the two directions of the criterion.
* `TauCeti.IsLevyProcess.ae_boundedVariationOn_iff`: the criterion.
* `TauCeti.IsLevyProcess.ae_forall_not_boundedVariationOn`: when the criterion fails, almost every
  path has unbounded variation on every interval.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 21.9.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : TauCeti.LevyTriplet}

namespace TauCeti

/-! ### The Laplace transform of the variation -/

/-- The increments of `X` over the first `n` cells of the grid of mesh `h` are independent with the
law of `X h`, so the Laplace transform of the sum of their absolute values is an `n`-th power. -/
private theorem IsLevyProcessInLaw.lintegral_expNeg_mul_sum_edist (hX : IsLevyProcessInLaw X P)
    (c : ℝ≥0∞) (h : ℝ≥0) (n : ℕ) :
    ∫⁻ ω, (ENNReal.expNeg
        (c * ∑ i ∈ Finset.range n, edist (X (i * h) ω) (X ((i + 1) * h) ω)) : ℝ≥0∞) ∂P =
      (∫⁻ ω, (ENNReal.expNeg (c * ‖X h ω‖ₑ) : ℝ≥0∞) ∂P) ^ n := by
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.expNeg (c * ‖x‖ₑ)
  have hg : Measurable g := by fun_prop
  have hind := (hX.hasIndepIncrements.nat (t := fun i : ℕ ↦ i * h)
    fun i j hij ↦ by dsimp only; gcongr).comp (fun _ ↦ g) fun _ ↦ hg
  have hprod (ω : Ω) : (ENNReal.expNeg
      (c * ∑ i ∈ Finset.range n, edist (X (i * h) ω) (X ((i + 1) * h) ω)) : ℝ≥0∞) =
        ∏ i ∈ Finset.range n, g (X ((i + 1 : ℕ) * h) ω - X (i * h) ω) := by
    rw [Finset.mul_sum, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [edist_comm, eDist_eq_eNorm_sub, Nat.cast_add_one]
  simp_rw [hprod]
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _ hind fun i ↦
    hg.comp ((hX.measurable _).sub (hX.measurable _))).trans ?_
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans (by
    rw [Finset.prod_const, Finset.card_range])
  have hid := (hX.identDistrib_eval_add_sub (i * h) h).comp hg
  simpa [g, Function.comp_def, add_mul] using hid.lintegral_eq

/-- **The Laplace transform of the variation of a Lévy process.** For `0 ≤ c ≤ ∞`, the powers
`(E e^{-c |X_{t/n}|})ⁿ` tend to `E e^{-c V}`, where `V` is the variation of the path of `X` on
`[0, t]`, with `e^{-c ∞} = 0` for `c > 0` and `e^{-∞ 0} = 1`: almost every path is right-continuous,
so the sums of the absolute increments along the uniform grids tend to `V` almost surely. For
`c = ∞` the limit is the probability that `V = 0`. -/
theorem IsLevyProcess.tendsto_lintegral_expNeg_pow (hX : IsLevyProcess X P) (t : ℝ≥0) (c : ℝ≥0∞) :
    Tendsto (fun n : ℕ ↦ (∫⁻ ω, (ENNReal.expNeg (c * ‖X (t / n) ω‖ₑ) : ℝ≥0∞) ∂P) ^ n) atTop
      (𝓝 (∫⁻ ω, (ENNReal.expNeg (c * eVariationOn (X · ω) (Icc 0 t)) : ℝ≥0∞) ∂P)) := by
  have := hX.isProbabilityMeasure
  simp_rw [← hX.lintegral_expNeg_mul_sum_edist]
  refine tendsto_lintegral_of_dominated_convergence 1 (fun n ↦ ?_)
    (fun n ↦ ae_of_all _ fun ω ↦ ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)) (by simp) ?_
  · have hm := hX.measurable
    fun_prop
  · filter_upwards [hX.ae_isCadlag] with ω hω
    refine ENNReal.tendsto_coe.2 ((ENNReal.continuous_expNeg.tendsto _).comp ?_)
    by_cases hV : eVariationOn (X · ω) (Icc 0 t) = 0
    · -- A path without variation has no increments along the grids.
      have hmem (n i : ℕ) (hi : i ≤ n) : (i * (t / n) : ℝ≥0) ∈ Icc 0 t := by
        refine ⟨zero_le, ?_⟩
        rw [mul_div_left_comm]
        exact mul_le_of_le_one_right' (div_le_one_of_le₀ (Nat.cast_le.2 hi) zero_le)
      have hsum (n : ℕ) :
          ∑ i ∈ Finset.range n, edist (X (i * (t / n)) ω) (X ((i + 1) * (t / n)) ω) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ (eVariationOn.eq_zero_iff _).1 hV _
          (hmem n i (Finset.mem_range.1 hi).le) _
          (by exact_mod_cast hmem n (i + 1) (Finset.mem_range.1 hi))
      simp [hsum, hV]
    · have h := (hω.isRightContinuous.isRightContinuousOn (s := Icc 0 t)).tendsto_sum_edist_grid
      simp only [zero_add, tsub_zero] at h
      exact ENNReal.Tendsto.const_mul h (Or.inl hV)

/-- The variation of a Lévy process on a set of times is almost everywhere measurable. -/
theorem IsLevyProcess.aemeasurable_eVariationOn (hX : IsLevyProcess X P) (s : Set ℝ≥0) :
    AEMeasurable (fun ω ↦ eVariationOn (X · ω) s) P :=
  aemeasurable_eVariationOn_of_ae_isRightContinuousOn
    (fun t _ ↦ (hX.measurable t).aestronglyMeasurable)
    (hX.ae_isCadlag.mono fun _ hω ↦ hω.isRightContinuous.isRightContinuousOn)

/-! ### Finite variation of the triplet from finite variation of the paths -/

/-- **Finite variation of the paths forces finite variation of the triplet.** Let `X` be a Lévy
process and `(b, σ², ν)` the triplet of the law of `X 1`. If with positive probability the path of
`X` has bounded variation on `[0, t]`, for some `t > 0`, then `σ² = 0` and
`∫ min (1, |x|) dν < ∞`. -/
theorem IsLevyProcess.gaussVar_eq_zero_and_lintegral_lt_top_of_frequently_boundedVariationOn
    (hX : IsLevyProcess X P) (hT : HasLevyTriplet (P.map (X 1)) T) {t : ℝ≥0} (ht : 0 < t)
    (h : ∃ᶠ ω in ae P, BoundedVariationOn (X · ω) (Icc 0 t)) :
    T.gaussVar = 0 ∧ ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞ := by
  have := hX.isProbabilityMeasure
  have hlim := hX.tendsto_lintegral_expNeg_pow t 1
  simp only [one_mul] at hlim
  -- The Laplace transform of the variation is nonzero, as the variation is not a.s. infinite.
  have hL : ∫⁻ ω, (ENNReal.expNeg (eVariationOn (X · ω) (Icc 0 t)) : ℝ≥0∞) ∂P ≠ 0 := by
    have hm : AEMeasurable (fun ω ↦
        (ENNReal.expNeg (eVariationOn (X · ω) (Icc 0 t)) : ℝ≥0∞)) P :=
      ENNReal.measurable_expNeg.coe_nnreal_ennreal.comp_aemeasurable
        (hX.aemeasurable_eVariationOn _)
    exact fun h0 ↦ h (((lintegral_eq_zero_iff' hm).1 h0).mono fun ω hω ↦ by
      simpa [BoundedVariationOn] using hω)
  obtain ⟨K, hK⟩ := ENNReal.exists_eventually_one_sub_le_div_of_liminf_pow_pos
    (hlim.liminf_eq.symm ▸ pos_iff_ne_zero.2 hL)
  have hsmall : ∃ᶠ s : ℝ≥0 in 𝓝[>] 0,
      ∫⁻ ω, min ‖X s ω‖ₑ 1 ∂P ≤ (2 * K / t : ℝ≥0) * s := by
    refine (tendsto_const_div_atTop_nhdsGT_zero_nat ht).frequently
      ((hK.and (eventually_gt_atTop 0)).mono fun n ⟨hn, hn0⟩ ↦ ?_).frequently
    have hm : Measurable fun ω ↦ (ENNReal.expNeg ‖X (t / n) ω‖ₑ : ℝ≥0∞) := by
      have := hX.measurable (t / n)
      fun_prop
    calc ∫⁻ ω, min ‖X (t / n) ω‖ₑ 1 ∂P
        ≤ ∫⁻ ω, 2 * (1 - (ENNReal.expNeg ‖X (t / n) ω‖ₑ : ℝ≥0∞)) ∂P :=
          lintegral_mono fun ω ↦ ENNReal.min_le_two_mul_one_sub_expNeg _
      _ = 2 * (1 - ∫⁻ ω, (ENNReal.expNeg ‖X (t / n) ω‖ₑ : ℝ≥0∞) ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_sub hm
            (ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_coe_expNeg_le_one _))
            (ae_of_all _ fun ω ↦ ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _))]
          simp
      _ ≤ 2 * (K / n) := by gcongr
      _ = (2 * K / t : ℝ≥0) * (t / n : ℝ≥0) := by
          have hn0' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
          rw [← ENNReal.coe_natCast, ← ENNReal.coe_div hn0', ← ENNReal.coe_ofNat,
            ← ENNReal.coe_mul, ← ENNReal.coe_mul]
          congr 1
          field_simp
  exact ⟨hX.gaussVar_eq_zero_of_frequently hT hsmall,
    (hX.lintegral_min_one_abs_le_of_frequently hT hsmall).trans_lt ENNReal.coe_lt_top⟩

/-- **Infinite variation on every interval.** Let `X` be a Lévy process such that the law of `X 1`
has a triplet `(b, σ², ν)` with `σ² ≠ 0` or `∫ min (1, |x|) dν = ∞`. Then almost every path of `X`
has unbounded variation on every interval `[s, t]`, `s < t`. -/
theorem IsLevyProcess.ae_forall_not_boundedVariationOn (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T)
    (h : ¬ (T.gaussVar = 0 ∧ ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞)) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s < t → ¬ BoundedVariationOn (X · ω) (Icc s t) := by
  -- For fixed `s < t`, restart the process at `s`.
  have hfix (s t : ℝ≥0) (hst : s < t) : ∀ᵐ ω ∂P, ¬ BoundedVariationOn (X · ω) (Icc s t) := by
    have hY : HasLevyTriplet (P.map fun ω ↦ X (s + 1) ω - X s ω) T :=
      (hX.map_eval_add_sub s 1).symm ▸ hT
    refine not_frequently.1 fun hf ↦ h <|
      (hX.shift s).gaussVar_eq_zero_and_lintegral_lt_top_of_frequently_boundedVariationOn hY
        (tsub_pos_of_lt hst) (hf.mono fun ω hω ↦ ?_)
    have hshift : BoundedVariationOn (fun u ↦ X (s + u) ω) (Icc 0 (t - s)) :=
      ne_top_of_le_ne_top hω <| eVariationOn.comp_le_of_monotoneOn (X · ω) (s + ·)
        (add_right_mono.monotoneOn _) fun u hu ↦
          ⟨le_self_add, (le_tsub_iff_left hst.le).1 hu.2⟩
    exact (IsometryEquiv.subRight (X s ω)).isometry.lipschitzWith.comp_boundedVariationOn hshift
  -- Every interval contains one with endpoints in a countable dense set.
  let d := TopologicalSpace.denseSeq ℝ≥0
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hall : ∀ᵐ ω ∂P, ∀ m n, d m < d n → ¬ BoundedVariationOn (X · ω) (Icc (d m) (d n)) :=
    ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ ae_all_iff.2 (hfix _ _)
  filter_upwards [hall] with ω hω s t hst hbv
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hd.exists_between hst
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hd.exists_between hm.2
  exact hω m n hn.1 (hbv.mono (Icc_subset_Icc hm.1.le hn.2.le))

/-! ### Finite variation of the paths from finite variation of the triplet -/

/-- **The Laplace transform of the variation, from below.** Let `X` be a Lévy process such that the
law of `X 1` has a triplet `(b, 0, ν)` with `∫ min (1, |x|) dν < ∞`, let
`d = b - ∫ x 1_{|x| ≤ 1} dν`, and let `V` be the variation of the path of `X` on `[0, t]`. Then
`exp (-t (c |d| + ∫ (1 - e^{-c |x|}) dν)) ≤ E e^{-c V}` for `0 ≤ c ≤ ∞`. -/
theorem IsLevyProcess.expNeg_le_lintegral_expNeg_eVariationOn (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hσ : T.gaussVar = 0)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞) (t : ℝ≥0) (c : ℝ≥0∞) :
    (ENNReal.expNeg (t * (c * ‖T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure‖ₑ +
        ∫⁻ x, 1 - (ENNReal.expNeg (c * ‖x‖ₑ) : ℝ≥0∞) ∂T.levyMeasure)) : ℝ≥0∞) ≤
      ∫⁻ ω, (ENNReal.expNeg (c * eVariationOn (X · ω) (Icc 0 t)) : ℝ≥0∞) ∂P := by
  refine ge_of_tendsto (hX.tendsto_lintegral_expNeg_pow t c) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  -- The law of `X (t / n)` has the triplet `r • T` with `r = t / n`, and `r n = t`.
  set r : ℝ≥0 := t / n
  have hr : (r : ℝ≥0∞) * n = t := by
    exact_mod_cast div_mul_cancel₀ t (Nat.cast_ne_zero.2 hn.ne')
  -- The drift without compensation and the integral over the jumps are linear in the triplet.
  have hdrift : (r • T).drift - ∫ x, Real.truncate 1 x ∂(r • T).levyMeasure =
      r * (T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure) := by
    simp only [LevyTriplet.smul_drift, LevyTriplet.smul_levyMeasure, integral_smul_nnreal_measure,
      NNReal.smul_def, smul_eq_mul, mul_sub]
  have hjump (f : ℝ → ℝ≥0∞) :
      ∫⁻ x, f x ∂(r • T).levyMeasure = r * ∫⁻ x, f x ∂T.levyMeasure := by
    simp only [LevyTriplet.smul_levyMeasure, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  have h := (hX.hasLevyTriplet_map hT r).expNeg_le_lintegral_expNeg (by simp [hσ])
    (by rw [hjump]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hν) c
  rw [lintegral_map (by fun_prop) (hX.measurable _), hdrift, hjump, eNorm_mul, NNReal.eNorm_eq] at h
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ zero_le h n)
  rw [← ENNReal.coe_pow, ← ENNReal.expNeg_mul_natCast, ← hr]
  congr 2
  ring

/-- **Lévy processes of finite variation.** If the law of `X 1` has a triplet `(b, 0, ν)` with
`∫ min (1, |x|) dν < ∞`, then almost every path of the Lévy process `X` has bounded variation on
`[0, t]`. -/
theorem IsLevyProcess.ae_boundedVariationOn (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hσ : T.gaussVar = 0)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, BoundedVariationOn (X · ω) (Icc 0 t) := by
  have := hX.isProbabilityMeasure
  have hκ : Tendsto (fun c : ℝ≥0∞ ↦
      t * (c * ‖T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure‖ₑ +
        ∫⁻ x, 1 - (ENNReal.expNeg (c * ‖x‖ₑ) : ℝ≥0∞) ∂T.levyMeasure)) (𝓝 0) (𝓝 0) := by
    have hν' : ∫⁻ x, min ‖x‖ₑ 1 ∂T.levyMeasure ≠ ∞ := by
      simpa only [min_comm (1 : ℝ), ENNReal.ofReal_min, ENNReal.ofReal_one,
        ← Real.eNorm_eq_ofReal_abs] using hν.ne
    have h := (ENNReal.Tendsto.mul_const (tendsto_id (x := 𝓝 0)) (Or.inr
      (eNorm_ne_top (x := T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure)))).add
      (AEMeasurable.tendsto_lintegral_one_sub_expNeg_mul (by fun_prop)
        (ae_of_all _ fun x ↦ eNorm_ne_top) hν')
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := t)))
  exact ((hκ.mono_left nhdsWithin_le_nhds).ae_lt_top_of_frequently_expNeg_le_lintegral
    (Frequently.of_forall fun c ↦ hX.expNeg_le_lintegral_expNeg_eVariationOn hT hσ hν t c)).mono
      fun ω hω ↦ hω.ne

/-- **Lévy processes with paths of finite variation.** Let `X` be a Lévy process and `(b, σ², ν)`
the triplet of the law of `X 1`. Almost every path of `X` has bounded variation on every `[0, t]` if
and only if `σ² = 0` and `∫ min (1, |x|) dν < ∞`. -/
theorem IsLevyProcess.ae_boundedVariationOn_iff (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, BoundedVariationOn (X · ω) (Icc 0 t)) ↔
      T.gaussVar = 0 ∧ ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞ := by
  have := hX.isProbabilityMeasure
  refine ⟨fun h ↦ hX.gaussVar_eq_zero_and_lintegral_lt_top_of_frequently_boundedVariationOn hT
    one_pos (h.mono fun ω hω ↦ hω 1).frequently, fun ⟨hσ, hν⟩ ↦ ?_⟩
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ hX.ae_boundedVariationOn hT hσ hν n] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (hω n).mono (Icc_subset_Icc_right hn)

end TauCeti
