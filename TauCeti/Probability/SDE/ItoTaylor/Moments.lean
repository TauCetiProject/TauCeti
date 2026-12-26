/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SDE.ItoTaylor.MultipleIntegral
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.Probability.BrownianMotion.Integral.Ito.L2
import TauCeti.Probability.Process.Version

/-!
# Moments of multiple Itô integrals

Let `J` be a multiple Itô integral `I_α[g]` against processes `W j` that are pre-Brownian motions
relative to the filtration, of an integrand with `|g t ω| ≤ C` for all times outside one null set.
No adaptedness or measurability of `g` is assumed. Write `l(α)` for the length of the multi-index
`α` and `n(α)` for the number of its time components `0`.

* If every component of `α` is `0`, then `|J t ω| ≤ C t ^ l(α)` for all times, almost surely.
* `E[J t ^ 2] ≤ C ^ 2 t ^ (l(α) + n(α))` at every time `t`.
* If some component of `α` is a noise component `j.succ`, then `J t` is square integrable and has
  mean zero at every time `t`. Without a noise component this fails: `I_(0,0)[1] t = t ^ 2 / 2`.

The proof is an induction on the last integration. An Itô integral of a predictable integrand with
finite expected square energy has mean zero, and its second moment is the expected square energy
of the integrand (the Itô isometry). A time integral `∫_(0,t] K s ds` has second moment at most
`t ∫_(0,t] E[K s ^ 2] ds` by the Cauchy–Schwarz inequality, and mean `∫_(0,t] E[K s] ds` by Fubini's
theorem. Up to the first noise integration the integral is bounded pointwise, which is what makes
measurability of `g` unnecessary.

## Main results

* `TauCeti.Probability.IsMultipleItoIntegral.ae_abs_le_of_forall_eq_zero`: the pointwise bound
  for a multi-index without noise components.
* `TauCeti.Probability.IsMultipleItoIntegral.lintegral_sq_le`,
  `TauCeti.Probability.IsMultipleItoIntegral.integral_sq_le`: the second-moment bound.
* `TauCeti.Probability.IsMultipleItoIntegral.memLp`: square integrability when `α` has a noise
  component.
* `TauCeti.Probability.integral_isMultipleItoIntegral_eq_zero`: a multiple Itô integral with a
  noise component has mean zero (Kloeden–Platen, Lemma 5.7.1).

## References

* P. E. Kloeden, E. Platen, *Numerical Solution of Stochastic Differential Equations*, Springer,
  1992, §5.7, Lemma 5.7.1, p. 190.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ}
  {W : Fin m → ℝ≥0 → Ω → ℝ} {g J : ℝ≥0 → Ω → ℝ} {α : List (Fin (m + 1))} {C : ℝ}

/-- The expected square energy on `(0, t] × Ω` of a process `K` with `E[K s ^ 2] ≤ c * s ^ k` is
at most `c * t ^ (k + 1)`. Both moments are lower Lebesgue integrals. -/
private theorem lintegral_prod_sq_le {K : ℝ≥0 → Ω → ℝ} {c : ℝ≥0∞} {k : ℕ} {t : ℝ≥0}
    (hK : ∀ s, ∫⁻ ω, ‖K s ω‖ₑ ^ 2 ∂P ≤ c * (s : ℝ≥0∞) ^ k) :
    ∫⁻ p, ‖K p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P ≤ c * (t : ℝ≥0∞) ^ (k + 1) := by
  calc ∫⁻ p, ‖K p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P
      ≤ ∫⁻ s, ∫⁻ ω, ‖K s ω‖ₑ ^ 2 ∂P ∂timeMeasure t := lintegral_prod_le _
    _ ≤ ∫⁻ _, c * (t : ℝ≥0∞) ^ k ∂timeMeasure t := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_mem_Ioc_timeMeasure t] with s hs
        exact (hK s).trans (by gcongr; exact_mod_cast hs.2)
    _ = c * (t : ℝ≥0∞) ^ (k + 1) := by rw [lintegral_const, timeMeasure_univ, pow_succ, mul_assoc]

/-- An Itô integral `J` against a pre-Brownian motion relative to the filtration of a predictable
process `H` that agrees almost everywhere on each `(0, T] × Ω` with a process `K` satisfying
`E[K s ^ 2] ≤ c * s ^ k`, `c < ∞`, is almost everywhere strongly measurable, satisfies
`E[J t ^ 2] ≤ c * t ^ (k + 1)` and has mean zero, at every time `t`. -/
private theorem moments_of_isItoIntegral {B K H J : ℝ≥0 → Ω → ℝ} {c : ℝ≥0∞} {k : ℕ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hK : ∀ s, ∫⁻ ω, ‖K s ω‖ₑ ^ 2 ∂P ≤ c * (s : ℝ≥0∞) ^ k)
    (hKH : ∀ T, Function.uncurry K =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    (hJ : IsItoIntegral ℱ P B H J) (hc : c ≠ ∞) :
    (∀ t, AEStronglyMeasurable (J t) P) ∧
      (∀ t : ℝ≥0, ∫⁻ ω, ‖J t ω‖ₑ ^ 2 ∂P ≤ c * (t : ℝ≥0∞) ^ (k + 1)) ∧
      ∀ t, ∫ ω, J t ω ∂P = 0 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hHm (T : ℝ≥0) : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure T).prod P) :=
    (hJ.isStronglyPredictable.stronglyMeasurable_uncurry.mono
      ℱ.predictable_le_prod).aestronglyMeasurable
  have hHL (t : ℝ≥0) : ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P ≤ c * t ^ (k + 1) :=
    (lintegral_congr_ae ((hKH t).mono fun p h ↦ congrArg (‖·‖ₑ ^ 2) h.symm)).trans_le
      (lintegral_prod_sq_le hK)
  have hHB : BrownianIntegrable ℱ P H := by
    refine ⟨hJ.isStronglyPredictable, fun T ↦ ?_⟩
    have h : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) :=
      (hHm T).memLp_two_iff_lintegral_enorm_sq_lt_top.2 ((hHL T).trans_lt (by finiteness))
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, timeMeasure_def]
      using h
  refine ⟨fun t ↦ (hJ.memLp hB hHB t).aestronglyMeasurable, fun t ↦ ?_,
    fun t ↦ IsItoIntegral.integral_eq_zero hB hHB hJ t⟩
  rw [← eLpNorm_two_sq_eq_lintegral (hJ.memLp hB hHB t).aestronglyMeasurable,
    hJ.eLpNorm_eq hB hHB t, eLpNorm_two_sq_eq_lintegral (hHm t)]
  exact hHL t

namespace IsMultipleItoIntegral

/-- A multiple Itô integral for a multi-index whose components are all `0` (iterated time
integrals) of an integrand bounded by `C` satisfies `|J t ω| ≤ C t ^ l(α)` for all times, almost
surely. -/
theorem ae_abs_le_of_forall_eq_zero (hJ : IsMultipleItoIntegral ℱ P W g α J)
    (hα : ∀ i ∈ α, i = 0) (hgC : ∀ᵐ ω ∂P, ∀ t, |g t ω| ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, |J t ω| ≤ C * (t : ℝ) ^ α.length := by
  induction hJ with
  | nil J hJ =>
    filter_upwards [hJ, hgC] with ω hJω hgω t
    simpa [hJω t] using hgω t
  | time α K J _ _ hJ ih =>
    filter_upwards [hJ, ih fun i hi ↦ hα i (List.mem_append_left _ hi), hgC] with ω hJω hKω hgω t
    have hC : 0 ≤ C := (abs_nonneg _).trans (hgω 0)
    rw [hJω t, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := C * (t : ℝ) ^ α.length) ?_).trans_eq ?_
    · filter_upwards [ae_mem_Ioc_timeMeasure t] with s hs
      exact (hKω s).trans (by gcongr; exact_mod_cast hs.2)
    · simp [Measure.real, timeMeasure_univ, pow_succ, mul_assoc]
  | noise α j => exact absurd (hα _ (by simp)) (Fin.succ_ne_zero j)

/-- The second-moment bound for a multi-index without noise components, from the pointwise bound
`TauCeti.Probability.IsMultipleItoIntegral.ae_abs_le_of_forall_eq_zero`. -/
private theorem lintegral_sq_le_of_forall_eq_zero [IsZeroOrProbabilityMeasure P]
    (hJ : IsMultipleItoIntegral ℱ P W g α J) (hα : ∀ i ∈ α, i = 0)
    (hgC : ∀ᵐ ω ∂P, ∀ t, |g t ω| ≤ C) (t : ℝ≥0) :
    ∫⁻ ω, ‖J t ω‖ₑ ^ 2 ∂P ≤ ‖C‖ₑ ^ 2 * (t : ℝ≥0∞) ^ (α.length + α.count 0) := by
  have hcount : α.count 0 = α.length := List.count_eq_length.2 fun i hi ↦ (hα i hi).symm
  calc ∫⁻ ω, ‖J t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ _, (‖C‖ₑ * (t : ℝ≥0∞) ^ α.length) ^ 2 ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hJ.ae_abs_le_of_forall_eq_zero hα hgC] with ω hω
        gcongr
        calc ‖J t ω‖ₑ ≤ ‖C * (t : ℝ) ^ α.length‖ₑ := by
              rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal ((hω t).trans (le_abs_self _))
          _ = ‖C‖ₑ * (t : ℝ≥0∞) ^ α.length := by
              rw [eNorm_mul, eNorm_pow, Real.eNorm_of_nonneg t.coe_nonneg]; simp
    _ ≤ ‖C‖ₑ ^ 2 * (t : ℝ≥0∞) ^ (α.length + α.count 0) := by
        rw [lintegral_const, hcount, mul_pow, ← pow_mul, mul_two]
        exact mul_le_of_le_one_right' prob_le_one

/-- Against processes `W j` that are pre-Brownian motions relative to the filtration, a multi-index
with a noise component forces the measure to be a probability measure. -/
private theorem isProbabilityMeasure_of_exists_ne_zero
    (hW : ∀ j, j.succ ∈ α → IsFilteredPreBrownianReal ℱ (W j) P) (hα : ∃ i ∈ α, i ≠ 0) :
    IsProbabilityMeasure P := by
  obtain ⟨i, hi, hi0⟩ := hα
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi0
  exact ((hW j hi).hasLaw_eval 0).isProbabilityMeasure

/-- The induction behind the moments of a multiple Itô integral with a noise component: at every
time it is almost everywhere strongly measurable, satisfies the second-moment bound, and has mean
zero. -/
private theorem moments_of_exists_ne_zero
    (hW : ∀ j, j.succ ∈ α → IsFilteredPreBrownianReal ℱ (W j) P)
    (hgC : ∀ᵐ ω ∂P, ∀ t, |g t ω| ≤ C) (hJ : IsMultipleItoIntegral ℱ P W g α J)
    (hα : ∃ i ∈ α, i ≠ 0) :
    (∀ t, AEStronglyMeasurable (J t) P) ∧
      (∀ t : ℝ≥0, ∫⁻ ω, ‖J t ω‖ₑ ^ 2 ∂P ≤ ‖C‖ₑ ^ 2 * (t : ℝ≥0∞) ^ (α.length + α.count 0)) ∧
      ∀ t, ∫ ω, J t ω ∂P = 0 := by
  have := isProbabilityMeasure_of_exists_ne_zero hW hα
  induction hJ with
  | nil => simp at hα
  | time α K J hK _ hJ ih =>
    have hα' : ∃ i ∈ α, i ≠ 0 := by simpa using hα
    obtain ⟨hKm, hKmom, hKmean⟩ := ih (fun j hj ↦ hW j (List.mem_append_left _ hj)) hα'
    have hKu (T : ℝ≥0) : AEStronglyMeasurable (Function.uncurry K) ((timeMeasure T).prod P) :=
      aestronglyMeasurable_uncurry_of_ae_continuous hKm
        (hK.ae_continuous_of_ne_nil (List.ne_nil_of_mem hα'.choose_spec.1)) _
    have hKL (t : ℝ≥0) := lintegral_prod_sq_le (t := t) hKmom
    have hJt (t : ℝ≥0) : J t =ᵐ[P] fun ω ↦ ∫ s, K s ω ∂timeMeasure t := hJ.mono fun ω h ↦ h t
    refine ⟨fun t ↦ ((hKu t).prod_swap.integral_prod_right').congr (hJt t).symm, fun t ↦ ?_,
      fun t ↦ ?_⟩
    · calc ∫⁻ ω, ‖J t ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖∫ s, K s ω ∂timeMeasure t‖ₑ ^ 2 ∂P :=
            lintegral_congr_ae ((hJt t).mono fun ω h ↦ congrArg (‖·‖ₑ ^ 2) h)
        _ ≤ ∫⁻ ω, t * ∫⁻ s, ‖K s ω‖ₑ ^ 2 ∂timeMeasure t ∂P := lintegral_mono fun ω ↦ by
            have h := enorm_integral_rpow_le_measure_univ_rpow_mul (μ := timeMeasure t)
              (fun s ↦ K s ω) one_le_two
            rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, timeMeasure_univ] at h
            simpa only [ENNReal.rpow_two] using h
        _ = t * ∫⁻ ω, ∫⁻ s, ‖K s ω‖ₑ ^ 2 ∂timeMeasure t ∂P :=
            lintegral_const_mul' _ _ ENNReal.coe_ne_top
        _ ≤ t * (‖C‖ₑ ^ 2 * (t : ℝ≥0∞) ^ (α.length + α.count 0 + 1)) := by
            gcongr
            exact (lintegral_prod_symm _ ((hKu t).eNorm.pow_const 2)).symm.trans_le (hKL t)
        _ = _ := by
            simp only [List.length_append, List.count_append, List.length_singleton,
              List.count_singleton_self]
            ring
    · have hint : Integrable (Function.uncurry K) ((timeMeasure t).prod P) :=
        ((hKu t).memLp_two_iff_lintegral_enorm_sq_lt_top.2
          ((hKL t).trans_lt (by finiteness))).integrable one_le_two
      calc ∫ ω, J t ω ∂P = ∫ ω, ∫ s, K s ω ∂timeMeasure t ∂P := integral_congr_ae (hJt t)
        _ = ∫ s, ∫ ω, K s ω ∂P ∂timeMeasure t := (integral_integral_swap hint).symm
        _ = 0 := by simp [hKmean]
  | noise α j K H J hK hH hJ ih =>
    have hKmom (s : ℝ≥0) :
        ∫⁻ ω, ‖K s ω‖ₑ ^ 2 ∂P ≤ ‖C‖ₑ ^ 2 * (s : ℝ≥0∞) ^ (α.length + α.count 0) := by
      by_cases hα' : ∃ i ∈ α, i ≠ 0
      · exact (ih (fun i hi ↦ hW i (List.mem_append_left _ hi)) hα').2.1 s
      · push Not at hα'
        exact hK.lintegral_sq_le_of_forall_eq_zero hα' hgC s
    obtain ⟨hm, hmom, hmean⟩ :=
      moments_of_isItoIntegral (hW j (by simp)) hKmom hH hJ (by finiteness)
    exact ⟨hm, fun t ↦ (hmom t).trans_eq (by simp [Fin.succ_ne_zero, add_right_comm]), hmean⟩

/-- **Second moments of multiple Itô integrals.** Let `W j` be a pre-Brownian motion relative to
the filtration for every `j` whose component `j.succ` occurs in `α`, and let `|g t ω| ≤ C` for all
times, almost surely. Then a multiple Itô integral `J` of `g` for `α` satisfies
`E[J t ^ 2] ≤ C ^ 2 t ^ (l(α) + n(α))`, where `n(α)` is the number of time components `0` of `α`.
The square moment is a lower Lebesgue integral. -/
theorem lintegral_sq_le [IsZeroOrProbabilityMeasure P] (hJ : IsMultipleItoIntegral ℱ P W g α J)
    (hW : ∀ j, j.succ ∈ α → IsFilteredPreBrownianReal ℱ (W j) P)
    (hgC : ∀ᵐ ω ∂P, ∀ t, |g t ω| ≤ C) (t : ℝ≥0) :
    ∫⁻ ω, ‖J t ω‖ₑ ^ 2 ∂P ≤ ‖C‖ₑ ^ 2 * (t : ℝ≥0∞) ^ (α.length + α.count 0) := by
  by_cases hα : ∃ i ∈ α, i ≠ 0
  · exact (moments_of_exists_ne_zero hW hgC hJ hα).2.1 t
  · push Not at hα
    exact hJ.lintegral_sq_le_of_forall_eq_zero hα hgC t

/-- **Second moments of multiple Itô integrals**, as a Bochner integral: under the hypotheses of
`TauCeti.Probability.IsMultipleItoIntegral.lintegral_sq_le`,
`E[J t ^ 2] ≤ C ^ 2 t ^ (l(α) + n(α))`. -/
theorem integral_sq_le [IsZeroOrProbabilityMeasure P] (hJ : IsMultipleItoIntegral ℱ P W g α J)
    (hW : ∀ j, j.succ ∈ α → IsFilteredPreBrownianReal ℱ (W j) P)
    (hgC : ∀ᵐ ω ∂P, ∀ t, |g t ω| ≤ C) (t : ℝ≥0) :
    ∫ ω, J t ω ^ 2 ∂P ≤ C ^ 2 * (t : ℝ) ^ (α.length + α.count 0) := by
  by_cases hi : Integrable (fun ω ↦ J t ω ^ 2) P
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hi.1]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    convert hJ.lintegral_sq_le hW hgC t using 1
    · refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    · rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
        ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow t.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]
  · rw [integral_undef hi]
    positivity

/-- A multiple Itô integral for a multi-index with a noise component, against pre-Brownian motions
relative to the filtration, of an integrand with `|g t ω| ≤ C` for all times outside one null set,
is square integrable at every time. -/
theorem memLp (hJ : IsMultipleItoIntegral ℱ P W g α J)
    (hW : ∀ j, j.succ ∈ α → IsFilteredPreBrownianReal ℱ (W j) P)
    (hgC : ∀ᵐ ω ∂P, ∀ t, |g t ω| ≤ C) (hα : ∃ i ∈ α, i ≠ 0) (t : ℝ≥0) : MemLp (J t) 2 P := by
  obtain ⟨hm, hmom, -⟩ := moments_of_exists_ne_zero hW hgC hJ hα
  exact (hm t).memLp_two_iff_lintegral_enorm_sq_lt_top.2 ((hmom t).trans_lt (by finiteness))

end IsMultipleItoIntegral

/-- **Multiple Itô integrals with a noise component have mean zero** (Kloeden–Platen,
Lemma 5.7.1). Let `W j` be a pre-Brownian motion relative to the filtration for every `j` whose
component `j.succ` occurs in `α`, and let `|g t ω| ≤ C` for all times, almost surely. If `α` has a
noise component, then every multiple Itô integral `J` of `g` for `α` satisfies `E[J t] = 0` at every
time `t`. -/
theorem integral_isMultipleItoIntegral_eq_zero
    (hW : ∀ j, j.succ ∈ α → IsFilteredPreBrownianReal ℱ (W j) P)
    (hgC : ∀ᵐ ω ∂P, ∀ t, |g t ω| ≤ C) (hα : ∃ i ∈ α, i ≠ 0)
    (hJ : IsMultipleItoIntegral ℱ P W g α J) (t : ℝ≥0) : ∫ ω, J t ω ∂P = 0 :=
  (IsMultipleItoIntegral.moments_of_exists_ne_zero hW hgC hJ hα).2.2 t

end TauCeti.Probability
