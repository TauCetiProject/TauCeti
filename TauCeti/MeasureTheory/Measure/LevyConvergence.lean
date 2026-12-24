/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.Bochner.CharFun.Basic

/-!
# Existence of a law from convergent characteristic functions

A pointwise limit of characteristic functions of probability measures on a finite-dimensional
real inner product space is itself a characteristic function, provided it is continuous at zero.
The representing probability measure is unique, and the original sequence converges weakly to it.
In particular, constructing approximating laws and computing their characteristic-function limit
suffices to construct a limiting law; a candidate measure need not be supplied in advance.

`exists_probabilityMeasure_of_tendsto_charFun` supplies this existence form of Lévy's continuity
theorem. It complements Mathlib's `ProbabilityMeasure.tendsto_of_tendsto_charFun`, whose input
already includes a limiting probability measure. The proof uses Mathlib's
`isTightMeasureSet_of_tendsto_charFun` and `isCompact_closure_of_isTightMeasureSet` to obtain a
weak cluster limit, identifies its characteristic function by bounded-continuous integration,
and then applies Mathlib's convergence and characteristic-function uniqueness theorems.

`exists_finiteMeasure_of_tendsto_charFun` is the same statement for finite measures. The masses
are the values of the characteristic functions at zero, so they converge; when the limit mass is
positive, the normalized measures converge by the probability case, and otherwise the measures
tend to zero.

## References

* P. Billingsley, *Probability and Measure*, third edition, Wiley, 1995, section 29
  (the continuity theorem for characteristic functions).
-/

public section

open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lévy's continuity theorem, including existence.** If the characteristic functions of a
sequence of probability measures converge pointwise to a function continuous at zero, there is
a unique probability measure with that characteristic function, and the sequence converges
weakly to it. Continuity is required only at zero; normalization of the limit follows from the
probability measures in the sequence. -/
theorem exists_probabilityMeasure_of_tendsto_charFun {μ : ℕ → ProbabilityMeasure E}
    {f : E → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (f t))) :
    ∃! μ₀ : ProbabilityMeasure E, charFun μ₀ = f ∧ Tendsto μ atTop (𝓝 μ₀) := by
  have htight : IsTightMeasureSet (range (fun n ↦ (μ n : Measure E))) :=
    isTightMeasureSet_of_tendsto_charFun hf h
  have hcompact : IsCompact (closure (range μ)) :=
    isCompact_closure_of_isTightMeasureSet (htight.subset (by
      rintro - ⟨ν, ⟨n, rfl⟩, rfl⟩
      exact mem_range_self n))
  obtain ⟨μ₀, -, hcluster⟩ := hcompact (f := map μ atTop)
    (tendsto_principal.mpr (.of_forall fun n ↦ subset_closure (mem_range_self n)))
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hchar : charFun μ₀ = f := by
    funext t
    have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim
      (innerProbChar t)
    simp only [← charFun_eq_integral_innerProbChar] at hint
    exact tendsto_nhds_unique hint ((h t).mono_left hU)
  refine ⟨μ₀, ⟨hchar, ProbabilityMeasure.tendsto_of_tendsto_charFun ?_⟩, ?_⟩
  · simpa only [hchar] using h
  · intro ν hν
    exact ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun (hν.1.trans hchar.symm))

/-- The case of positive limit mass in `exists_finiteMeasure_of_tendsto_charFun`: the normalized
measures converge by the probability case. -/
private theorem exists_finiteMeasure_of_tendsto_charFun_of_pos {μ : ℕ → FiniteMeasure E}
    {f : E → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (f t))) {m : NNReal} (hm : 0 < m)
    (hmass : Tendsto (fun n ↦ (μ n).mass) atTop (𝓝 m)) :
    ∃ μ₀ : FiniteMeasure E, charFun μ₀ = f ∧ Tendsto μ atTop (𝓝 μ₀) := by
  have hne : ∀ᶠ n in atTop, μ n ≠ 0 := by
    filter_upwards [hmass.eventually (lt_mem_nhds hm)] with n hn h0
    simp [h0] at hn
  have hnorm {n : ℕ} (hn : μ n ≠ 0) (t : E) :
      charFun ((μ n).normalize : Measure E) t = ((μ n).mass : ℂ)⁻¹ * charFun (μ n) t := by
    rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hn, charFun_smul_nnreal_measure,
      NNReal.coe_inv, Complex.ofReal_inv]
  obtain ⟨P, ⟨hP, hlim⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun
    (μ := fun n ↦ (μ n).normalize) (f := fun t ↦ (m : ℂ)⁻¹ * f t)
    (continuousAt_const.mul hf) fun t ↦ by
      refine (((((Complex.continuous_ofReal.comp NNReal.continuous_coe).tendsto _).comp
        hmass).inv₀ (by simpa using hm.ne')).mul (h t)).congr' ?_
      filter_upwards [hne] with n hn
      rw [hnorm hn t, Function.comp_apply, Function.comp_apply]
  have hmassm : (m • P.toFiniteMeasure).mass = m := by
    apply ENNReal.coe_injective
    simp [FiniteMeasure.ennreal_mass]
  have hm0 : m • P.toFiniteMeasure ≠ 0 := by
    rw [ne_eq, ← FiniteMeasure.mass_zero_iff, hmassm]
    exact hm.ne'
  refine ⟨m • P.toFiniteMeasure, funext fun t ↦ ?_, ?_⟩
  · rw [FiniteMeasure.toMeasure_smul, charFun_smul_nnreal_measure,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hP]
    field_simp [(by exact_mod_cast hm.ne' : (m : ℂ) ≠ 0)]
  · refine FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass ?_
      (by rw [hmassm]; exact hmass)
    convert hlim using 2
    apply ProbabilityMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hm0, hmassm,
      FiniteMeasure.toMeasure_smul, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      smul_smul, inv_mul_cancel₀ hm.ne', one_smul]

/-- **Lévy's continuity theorem for finite measures, including existence.** If the
characteristic functions of a sequence of finite measures converge pointwise to a function
continuous at zero, there is a unique finite measure with that characteristic function, and the
sequence converges weakly to it. -/
theorem exists_finiteMeasure_of_tendsto_charFun {μ : ℕ → FiniteMeasure E}
    {f : E → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (f t))) :
    ∃! μ₀ : FiniteMeasure E, charFun μ₀ = f ∧ Tendsto μ atTop (𝓝 μ₀) := by
  have hreal (ν : FiniteMeasure E) : (ν : Measure E).real univ = ν.mass := by
    simp [measureReal_def, ← FiniteMeasure.ennreal_mass]
  -- The masses are the values at zero of the characteristic functions.
  set m := (f 0).re with hm_def
  have hmass : Tendsto (fun n ↦ ((μ n).mass : ℝ)) atTop (𝓝 m) := by
    have := (Complex.continuous_re.tendsto _).comp (h 0)
    simpa [charFun_zero, hreal, Function.comp_def, ← hm_def] using this
  have hm0 : 0 ≤ m := ge_of_tendsto' hmass fun n ↦ NNReal.coe_nonneg _
  refine existsUnique_of_exists_of_unique ?_ fun ν ν' hν hν' ↦
    FiniteMeasure.toMeasure_injective (Measure.ext_of_charFun (hν.1.trans hν'.1.symm))
  rcases hm0.eq_or_lt with hm | hm
  · -- If the masses tend to zero, so do the measures and their characteristic functions.
    have hmass0 : Tendsto (fun n ↦ ((μ n).mass : ℝ)) atTop (𝓝 0) := by rw [hm]; exact hmass
    refine ⟨0, funext fun t ↦ ?_,
      FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (NNReal.tendsto_coe.1 hmass0)⟩
    have h0 : Tendsto (fun n ↦ charFun (μ n : Measure E) t) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (norm_charFun_le t).trans_eq (hreal (μ n))) hmass0)
    rw [FiniteMeasure.toMeasure_zero, charFun_zero_measure]
    exact tendsto_nhds_unique h0 (h t)
  · exact exists_finiteMeasure_of_tendsto_charFun_of_pos hf h (m := ⟨m, hm0⟩)
      (NNReal.coe_pos.1 hm) (NNReal.tendsto_coe.1 hmass)

end TauCeti
