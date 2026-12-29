/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.IntegerValued.Configuration
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# The binomial form of a Poisson random measure in a window

Let `N` be a Poisson random measure with intensity `Λ`, and let `W` be a measurable set with
`Λ(W) < ∞`. Conditionally on `N(W) = m`, the restriction of `N` to `W` is distributed as the
configuration `∑_{i < m} δ_{x i}` of `m` independent points with law `Λ|_W / Λ(W)`.

A Poisson random measure of finite intensity `Λ` has the law `Λ.finitePoissonLawOf` of a Poisson
number of independent points, so the statement follows by conditioning this law on the number of
points. No topology on the space is required, and atoms of `Λ` are allowed.

## Main results

* `TauCeti.Probability.cond_finitePoissonLaw_mass_eq`: given that a Poisson number of
  independent points is `m`, they form the configuration of `m` independent points.
* `TauCeti.Probability.IsPoissonRandomMeasure.map_eq_finitePoissonLawOf`: the law of a Poisson
  random measure of finite intensity.
* `TauCeti.Probability.IsPoissonRandomMeasure.map_cond_eq`: the binomial form for finite intensity.
* `TauCeti.Probability.IsPoissonRandomMeasure.map_restrict_cond_eq`: the binomial form in a window.

## References

* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University
  Press, 2018, Proposition 3.8, p. 23.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The event that a measure has total mass `n` is measurable. -/
private theorem measurableSet_mass_eq (n : ℕ) : MeasurableSet {ξ : Measure X | ξ univ = n} :=
  Measure.measurable_coe .univ (measurableSet_singleton _)

/-- **The law of the points given their number.** Given that it is `m`, a Poisson number with
nonzero mean of independent points with law `Q` is the configuration of `m` independent points with
law `Q`. -/
theorem cond_finitePoissonLaw_mass_eq {r : ℝ≥0} (hr : r ≠ 0) (Q : Measure X)
    [IsProbabilityMeasure Q] (m : ℕ) :
    (finitePoissonLaw r Q)[|{ξ | ξ univ = m}] =
      (Measure.pi fun _ : Fin m ↦ Q).map fun x ↦ configurationMeasure ⟨m, x⟩ := by
  set ρ := (Measure.pi fun _ : Fin m ↦ Q).map fun x ↦ configurationMeasure ⟨m, x⟩ with hρ
  have hconf := measurable_configurationMeasure_mk (X := X) m
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hconf.aemeasurable).2 inferInstance
  -- the first `m` points of an independent sequence are `m` independent points
  have hpi : (Measure.infinitePi fun _ : ℕ ↦ Q).map (fun x (i : Fin m) ↦ x i) =
      Measure.pi fun _ : Fin m ↦ Q := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  have hsum (x : ℕ → X) : ∑ i ∈ Finset.range m, Measure.dirac (x i) =
      configurationMeasure ⟨m, fun i : Fin m ↦ x i⟩ := by
    rw [configurationMeasure_def, Finset.sum_range]
  -- on the event of `m` points, the law is the probability of `m` points times `ρ`
  have hres : (finitePoissonLaw r Q).restrict {ξ | ξ univ = m} = poissonMeasure r {m} • ρ := by
    ext s hs
    have hint (k : ℕ) : Measure.infinitePi (fun _ : ℕ ↦ Q)
        {x | ∑ i ∈ Finset.range k, Measure.dirac (x i) ∈ s ∩ {ξ | ξ univ = m}} =
        ({m} : Set ℕ).indicator (fun _ ↦ ρ s) k := by
      rcases eq_or_ne k m with rfl | hk
      · rw [indicator_of_mem (mem_singleton k), hρ, Measure.map_apply hconf hs, ← hpi,
          Measure.map_apply (by fun_prop) (hconf hs)]
        simp [hsum, preimage]
      · simp [hk]
    rw [Measure.restrict_apply hs, finitePoissonLaw_apply r Q (hs.inter (measurableSet_mass_eq m)),
      smul_apply, smul_eq_mul]
    simp only [hint, lintegral_indicator_const (measurableSet_singleton m), mul_comm]
  have hm : poissonMeasure r {m} ≠ 0 := by
    have h := poissonMeasure_real_singleton_pos m (pos_iff_ne_zero.2 hr)
    exact fun h0 ↦ h.ne' (by rw [measureReal_def, h0, ENNReal.toReal_zero])
  rw [ProbabilityTheory.cond, ← Measure.restrict_apply_univ, hres, smul_apply, measure_univ,
    smul_eq_mul, mul_one, smul_smul, ENNReal.inv_mul_cancel hm (measure_ne_top _ _), one_smul]

/-- A Poisson random measure of finite intensity `Λ` has the law of a Poisson number of independent
points, with mean number `Λ(X)` and location law `Λ / Λ(X)`. -/
theorem IsPoissonRandomMeasure.map_eq_finitePoissonLawOf {P : Measure Ω} {N : Ω → Measure X}
    {Λ : Measure X} [IsFiniteMeasure Λ] (h : IsPoissonRandomMeasure P N Λ) :
    P.map N = Λ.finitePoissonLawOf := by
  let := h.isProbabilityMeasure
  rcases eq_or_ne Λ 0 with rfl | hΛ
  · rw [Measure.finitePoissonLawOf_zero, Measure.map_congr h.ae_eq_zero_measure, Measure.map_const,
      measure_univ, one_smul]
  · let : NeZero Λ := ⟨hΛ⟩
    have h' := isPoissonRandomMeasure_finitePoissonLaw (Λ univ).toNNReal ((Λ univ)⁻¹ • Λ)
    rw [← join_finitePoissonLaw, ← Measure.finitePoissonLawOf_def,
      Measure.join_finitePoissonLawOf] at h'
    rw [(h.identDistrib h').map_eq, Measure.map_id]

/-- **The binomial form of a Poisson random measure of finite intensity.** Given that it has `m`
points, a Poisson random measure of finite intensity `Λ` is the configuration of `m` independent
points with law `Λ / Λ(X)`. For `Λ = 0` and `m ≠ 0` both sides are `0`. -/
theorem IsPoissonRandomMeasure.map_cond_eq {P : Measure Ω} {N : Ω → Measure X}
    {Λ : Measure X} [IsFiniteMeasure Λ] (h : IsPoissonRandomMeasure P N Λ) (m : ℕ) :
    (P[|{ω | N ω univ = m}]).map N =
      (Measure.pi fun _ : Fin m ↦ (Λ univ)⁻¹ • Λ).map fun x ↦ configurationMeasure ⟨m, x⟩ := by
  have hS := measurableSet_mass_eq (X := X) m
  have hcond : (P[|{ω | N ω univ = m}]).map N = (P.map N)[|{ξ | ξ univ = m}] :=
    map_cond_preimage h.measurable.aemeasurable hS.nullMeasurableSet
  rw [hcond, h.map_eq_finitePoissonLawOf]
  rcases eq_or_ne Λ 0 with rfl | hΛ
  · rw [Measure.finitePoissonLawOf_zero]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [ProbabilityTheory.cond]
    · have hpi : (Measure.pi fun _ : Fin m ↦ (0 : Measure X)) = 0 := by
        rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
        simp [hm]
      have h0 : (Measure.dirac (0 : Measure X)) {ξ | ξ univ = m} = 0 := by
        simpa [Measure.dirac_apply' _ hS] using (Nat.cast_ne_zero.2 hm).symm
      rw [cond_eq_zero_of_meas_eq_zero h0, smul_zero, hpi, Measure.map_zero]
  · let : NeZero Λ := ⟨hΛ⟩
    rw [Measure.finitePoissonLawOf_def, cond_finitePoissonLaw_mass_eq
      (ENNReal.toNNReal_pos (NeZero.ne _) (measure_ne_top _ _)).ne']

/-- **The binomial form of a Poisson random measure in a window.** Let `Λ(W) < ∞`. Given that it
has `m` points in `W`, the restriction to `W` of a Poisson random measure with intensity `Λ` is the
configuration of `m` independent points with law `Λ|_W / Λ(W)`. For `Λ(W) = 0` and `m ≠ 0` both
sides are `0`. -/
theorem IsPoissonRandomMeasure.map_restrict_cond_eq {P : Measure Ω} {N : Ω → Measure X}
    {Λ : Measure X} (h : IsPoissonRandomMeasure P N Λ) {W : Set X} (hW : MeasurableSet W)
    (hΛW : Λ W ≠ ∞) (m : ℕ) :
    (ProbabilityTheory.cond P {ω | N ω W = m}).map (fun ω ↦ (N ω).restrict W) =
      (Measure.pi fun _ : Fin m ↦ (Λ W)⁻¹ • Λ.restrict W).map
        fun x ↦ configurationMeasure ⟨m, x⟩ := by
  have : IsFiniteMeasure (Λ.restrict W) := isFiniteMeasure_restrict.2 hΛW
  simpa only [Measure.restrict_apply_univ] using (h.restrict hW).map_cond_eq m

end TauCeti.Probability
