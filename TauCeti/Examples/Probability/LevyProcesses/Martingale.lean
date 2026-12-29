/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.LevyProcesses.Poisson.Basic
import TauCeti.Probability.Process.Poisson.Existence

/-!
# Revealing a future Poisson event at time zero

Let `N` be a Poisson process of positive rate `r`. Suppose the observer knows at time zero
whether `N 1 = 0`. The process is still a Lévy process in law, but its increment from zero to
one is no longer independent of the initial information.

All three Lévy martingale conclusions can fail for this observer. On the event of no arrivals
by time one, a martingale of the form `f t (N t)` must have `f t 0 = f 0 0` throughout the unit
interval. The compensated count, its compensated square and the exponential at frequency `π`
all violate this identity. For the square at rate one it is essential to look inside the
interval, since its values at both endpoints are zero on this event.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.LevyMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ 𝒢 : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ} {r : ℝ≥0}

/-- The intersection of the no-arrival event and the zero-increment event has probability
`exp (-r)`, while independence would give `exp (-r) ^ 2`. -/
theorem measureReal_noArrival_inter (h : IsFilteredPoissonProcess ℱ r N P) :
    P.real ({ω | N 1 ω = 0} ∩ {ω | N 1 ω - N 0 ω = 0}) = exp (-r) ∧
      P.real {ω | N 1 ω = 0} * P.real {ω | N 1 ω - N 0 ω = 0} = exp (-r) ^ 2 := by
  constructor
  · refine (measureReal_congr (t := {ω | N 1 ω = 0}) ?_).trans (by
      simp [h.measureReal_eval_eq_zero])
    filter_upwards [h.eval_zero_ae_eq_zero] with ω hω
    simp [hω]
  · rw [h.measureReal_eval_eq_zero, h.measureReal_sub_eq_zero zero_le]
    simp [pow_two]

/-- Revealing whether there are arrivals by time one destroys independence of the first
unit increment from the past. -/
theorem not_indep_sub (h : IsFilteredPoissonProcess ℱ r N P) (hr : 0 < r)
    (hA : MeasurableSet[𝒢 0] {ω | N 1 ω = 0}) :
    ¬ Indep (.comap (N 1 - N 0) inferInstance) (𝒢 0) P := by
  intro hi
  have hD : MeasurableSet[.comap (N 1 - N 0) inferInstance] {ω | N 1 ω - N 0 ω = 0} :=
    ⟨{0}, measurableSet_singleton _, rfl⟩
  have he := congrArg ENNReal.toReal ((Indep_iff _ _ _).1 hi.symm _ _ hA hD)
  obtain ⟨hinter, hprod⟩ := measureReal_noArrival_inter h
  simp only [ENNReal.toReal_mul, ← measureReal_def] at he
  rw [hinter, hprod, pow_two] at he
  exact (mul_lt_of_lt_one_right (exp_pos _) (exp_lt_one_iff.mpr
    (neg_neg_of_pos (NNReal.coe_pos.2 hr)))).ne he.symm

private theorem eq_of_martingale_on_noArrival (h : IsFilteredPoissonProcess ℱ r N P)
    (hA : MeasurableSet[𝒢 0] {ω | N 1 ω = 0})
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ≥0 → ℝ → E) (hm : Martingale (fun t ω ↦ f t (N t ω)) 𝒢 P)
    {t : ℝ≥0} (ht : t ≤ 1) : f 0 0 = f t 0 := by
  have := h.isProbabilityMeasure
  have hconst (s : ℝ≥0) (hs : s ≤ 1) :
      ∫ ω in {ω | N 1 ω = 0}, f s (N s ω) ∂P = exp (-r) • f s 0 := by
    calc
      _ = ∫ _ in {ω | N 1 ω = 0}, f s 0 ∂P := by
        refine setIntegral_congr_ae (𝒢.le 0 _ hA) ?_
        filter_upwards [h.ae_le hs, h.ae_le (zero_le : 0 ≤ s), h.eval_zero_ae_eq_zero]
          with ω hu hl h0 h1
        exact congrArg (f s) (le_antisymm (hu.trans_eq h1) (h0 ▸ hl))
      _ = _ := by simp [h.measureReal_eval_eq_zero]
  have he := hm.setIntegral_eq (zero_le : 0 ≤ t) hA
  rw [hconst 0 zero_le, hconst t ht] at he
  exact smul_right_injective E (exp_pos _).ne' he

/-- The compensated count loses the martingale property when the no-arrival event is known. -/
theorem not_martingale_compensated (h : IsFilteredPoissonProcess ℱ r N P) (hr : 0 < r)
    (hA : MeasurableSet[𝒢 0] {ω | N 1 ω = 0}) :
    ¬ Martingale (fun t ω ↦ N t ω - (r : ℝ) * t) 𝒢 P := by
  intro hm
  have he := eq_of_martingale_on_noArrival h hA (fun t x ↦ x - (r : ℝ) * t) hm le_rfl
  simp [hr.ne'] at he

/-- The compensated square also loses the martingale property, even at rate one. -/
theorem not_martingale_compensated_sq_sub (h : IsFilteredPoissonProcess ℱ r N P) (hr : 0 < r)
    (hA : MeasurableSet[𝒢 0] {ω | N 1 ω = 0}) :
    ¬ Martingale (fun t ω ↦ (N t ω - (r : ℝ) * t) ^ 2 - (r : ℝ) * t) 𝒢 P := by
  intro hm
  have he {t : ℝ≥0} (ht : t ≤ 1) :=
    eq_of_martingale_on_noArrival h hA (fun t x ↦ (x - (r : ℝ) * t) ^ 2 - (r : ℝ) * t) hm ht
  have h1 := he le_rfl
  have hhalf := he (t := 1 / 2) (by norm_num)
  norm_num at h1 hhalf
  linarith [NNReal.coe_pos.2 hr]

/-- The normalized complex exponential at frequency `π` loses the martingale property. -/
theorem not_martingale_cexp_div_charFun (h : IsFilteredPoissonProcess ℱ r N P) (hr : 0 < r)
    (hA : MeasurableSet[𝒢 0] {ω | N 1 ω = 0}) :
    ¬ Martingale (fun t ω ↦ Complex.exp (π * N t ω * Complex.I) /
      charFun (P.map (N t)) π) 𝒢 P := by
  intro hm
  have he := eq_of_martingale_on_noArrival h hA
    (fun t x ↦ Complex.exp (π * x * Complex.I) / charFun (P.map (N t)) π) hm le_rfl
  have hφ : charFun (P.map (N 1)) π = Complex.exp (r * (-2 : ℂ)) := by
    rw [(h.hasLaw_eval 1).map_eq, charFun_map_cast_poissonMeasure, Complex.exp_pi_mul_I]
    norm_num
  apply hr.ne'
  simpa [h.isLevyProcessInLaw.charFun_map_zero, hφ, Complex.norm_exp] using congrArg norm he

/-- A rate-one Poisson process with an enlarged filtration witnessing failure of all three
martingale conclusions under strong adaptedness alone. The process has finite second moment
at time one, and the enlarged filtration reveals the no-arrival event at time zero. -/
theorem exists_not_martingale :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ≥0 → Ω → ℝ)
      (ℱ 𝒢 : Filtration ℝ≥0 mΩ),
      IsFilteredPoissonProcess ℱ 1 N P ∧ IsLevyProcessInLaw N P ∧ MemLp (N 1) 2 P ∧
      ℱ ≤ 𝒢 ∧ StronglyAdapted 𝒢 N ∧ MeasurableSet[𝒢 0] {ω | N 1 ω = 0} ∧
      ¬ Indep (.comap (N 1 - N 0) inferInstance) (𝒢 0) P ∧
      ¬ Martingale (fun t ω ↦ N t ω - t) 𝒢 P ∧
      ¬ Martingale (fun t ω ↦ (N t ω - t) ^ 2 - t) 𝒢 P ∧
      ¬ Martingale (fun t ω ↦ Complex.exp (π * N t ω * Complex.I) /
        charFun (P.map (N t)) π) 𝒢 P := by
  obtain ⟨Ω, m, P, K, hK, h, -⟩ := exists_isFilteredPoissonProcess 1
  let N (t : ℝ≥0) (ω : Ω) : ℝ := K t ω
  let ℱ := Filtration.natural N hK
  let A := {ω | N 1 ω = 0}
  have hA : MeasurableSet A := (h.measurable 1) (measurableSet_singleton 0)
  let ℋ : Filtration ℝ≥0 m := .const ℝ≥0 (.generateFrom {A})
    (MeasurableSpace.generateFrom_singleton_le hA)
  have hA' : MeasurableSet[(ℱ ⊔ ℋ) 0] A := by
    apply (le_sup_right : ℋ ≤ ℱ ⊔ ℋ) 0 A
    -- The constant filtration has σ-algebra generated by A at every time.
    exact MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)
  have had : StronglyAdapted (ℱ ⊔ ℋ) N :=
    fun t ↦ (h.stronglyAdapted t).mono ((le_sup_left : ℱ ≤ ℱ ⊔ ℋ) t)
  refine ⟨Ω, m, P, N, ℱ, ℱ ⊔ ℋ, h, h.isLevyProcessInLaw, ?_, le_sup_left, had, hA',
    not_indep_sub h one_pos hA', ?_, ?_, not_martingale_cexp_div_charFun h one_pos hA'⟩
  · simpa using h.memLp_eval 1 2
  · simpa using not_martingale_compensated h one_pos hA'
  · simpa using not_martingale_compensated_sq_sub h one_pos hA'

end TauCeti.Examples.LevyMartingale
