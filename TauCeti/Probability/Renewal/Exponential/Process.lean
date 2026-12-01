/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Exponential.Independence
public import TauCeti.Probability.Renewal.Restart.Exponential
public import TauCeti.Probability.Independence.Process.HasIndepIncrements
public import TauCeti.Probability.Process.Poisson.Filtered
import TauCeti.Probability.Independence.Filtration

/-!
# The Poisson count-process law of exponential renewals

The count process of independent exponential waiting times has independent increments in
Mathlib's process-level sense. Consequently its full path law agrees with that of any
nondecreasing count process starting at zero with independent Poisson increments of the same
rate, even on a different sample space. Equality is on the product sigma-algebra of all
nonnegative time coordinates; no path continuity assumption is needed for this equality.

In the language of `TauCeti.Probability.IsFilteredPoissonProcess`, the real cast of the count
process is a Poisson process of the same rate relative to its natural filtration
(`isFilteredPoissonProcess_renewalCountNat_of_expMeasure`). Since the law of a Poisson process is
determined by its rate, every natural-valued process whose real cast is a Poisson process of that
rate, relative to any filtration, has the law of the renewal count path
(`identDistrib_renewalCountNat_of_isFilteredPoissonProcess`).

The natural-valued renewal count uses its existing value zero on explosive paths.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  second edition (1971), Chapter I, §4 and Chapter XI, §1.
* Vincent Tassion, *Applied Stochastic Processes*, lecture notes, ETH Zürich (2025),
  Theorem 9.3.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0}

/-- Counts of independent exponential waiting times have independent increments, including
increments with equal endpoints. -/
theorem hasIndepIncrements_renewalCountNat_of_expMeasure
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    HasIndepIncrements (renewalCountNat T) P := by
  have := hindep.isProbabilityMeasure
  have hm (t : ℝ≥0) := (measurable_renewalCountNat hT t).stronglyMeasurable
  apply (Filtration.stronglyAdapted_natural hm).adapted.hasIndepIncrements
  intro s t hst
  rw [Filtration.natural_eq_comap]
  have hi := (indepFun_renewalCountNat_future_history_of_expMeasure hT hindep hlaw s).comp
    (measurable_pi_apply (t - s)) measurable_id
  simpa only [Function.comp_def, id_eq, add_tsub_cancel_of_le hst, Pi.sub_def] using
    ((IndepFun_iff_Indep _ _ _).mp hi)

/-- The entire exponential-renewal count path has the law of any nondecreasing process
starting at zero with independent rate-`r` Poisson increments. This compares realizations
on arbitrary, possibly different, sample spaces. -/
theorem identDistrib_renewalCountNat_of_hasLaw_poissonMeasure
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {N : ℝ≥0 → Ω' → ℕ}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P)
    (hN : HasIndepIncrements N Q) (hmN : ∀ t, Measurable (N t))
    (h0N : ∀ᵐ ω ∂Q, N 0 ω = 0)
    (hmonoN : ∀ᵐ ω ∂Q, Monotone (fun t ↦ N t ω))
    (hlawN : ∀ s t, s ≤ t → HasLaw (fun ω ↦ N t ω - N s ω)
      (poissonMeasure (r * (t - s))) Q) :
    IdentDistrib (fun ω t ↦ renewalCountNat T t ω) (fun ω t ↦ N t ω) P Q := by
  have h0 : ∀ᵐ ω ∂P, renewalCountNat T 0 ω = 0 := by
    have h := hasLaw_renewalCountNat_poissonMeasure hindep hlaw 0
    simp only [mul_zero, poissonMeasure_zero] at h
    exact h.ae_eq_of_dirac
  apply (hasIndepIncrements_renewalCountNat_of_expMeasure hT hindep hlaw).identDistrib_nat
    hN (measurable_renewalCountNat hT) hmN h0 h0N
    (ae_of_all _ (monotone_renewalCountNat T)) hmonoN
  intro s t hst
  have h := hasLaw_renewalCountNat_sub_poissonMeasure hT hindep hlaw s (t - s)
  rw [add_tsub_cancel_of_le hst] at h
  exact h.identDistrib (hlawN s t hst)

/-- **Exponential renewals are Poisson processes.** The count process of independent rate-`r`
exponential waiting times, cast to the reals, is a rate-`r` Poisson process relative to its
natural filtration. -/
theorem isFilteredPoissonProcess_renewalCountNat_of_expMeasure
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    IsFilteredPoissonProcess
      (Filtration.natural (fun t ω ↦ (renewalCountNat T t ω : ℝ)) fun t ↦
        ((measurable_of_countable _).comp (measurable_renewalCountNat hT t)).stronglyMeasurable)
      r (fun t ω ↦ (renewalCountNat T t ω : ℝ)) P := by
  refine HasIndepIncrements.isFilteredPoissonProcess_natural_natCast
    (hasIndepIncrements_renewalCountNat_of_expMeasure hT hindep hlaw) _ ?_
    (fun _ _ hst ↦ ae_of_all _ fun ω ↦ monotone_renewalCountNat T ω hst) fun s t hst ↦ ?_
  · have h := hasLaw_renewalCountNat_poissonMeasure hindep hlaw 0
    rw [mul_zero, poissonMeasure_zero] at h
    exact h.ae_eq_of_dirac
  · have h := hasLaw_renewalCountNat_sub_poissonMeasure hT hindep hlaw s (t - s)
    rwa [add_tsub_cancel_of_le hst] at h

/-- **Every Poisson process with natural-number values has the law of the exponential renewal
count.** If the real cast of a natural-valued process `N` is a rate-`r` Poisson process relative
to some filtration, possibly on another sample space, then the paths `t ↦ N t` have the same law,
on the product σ-algebra of all time coordinates, as the renewal count paths of independent
rate-`r` exponential waiting times. No path regularity of `N` is assumed. -/
theorem identDistrib_renewalCountNat_of_isFilteredPoissonProcess
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ'}
    {N : ℝ≥0 → Ω' → ℕ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P)
    (hN : IsFilteredPoissonProcess ℱ r (fun t ω ↦ (N t ω : ℝ)) Q) :
    IdentDistrib (fun ω t ↦ renewalCountNat T t ω) (fun ω t ↦ N t ω) P Q := by
  have h := ((isFilteredPoissonProcess_renewalCountNat_of_expMeasure hT hindep hlaw).identDistrib
    hN).comp (u := fun (f : ℝ≥0 → ℝ) t ↦ ⌊f t⌋₊)
    (Measurable.of_eval fun t ↦ Nat.measurable_floor.comp (measurable_pi_apply t))
  simpa only [Function.comp_def, Nat.floor_natCast] using h

end TauCeti.Probability
