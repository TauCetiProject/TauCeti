/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.PointProcess
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

/-!
# Counts and factorial count moments of a Poisson point process

The counts `N(B j)` of a Poisson point process `N` with intensity `Λ` in a finite family of pairwise
disjoint measurable windows of finite intensity are independent Poisson variables with means
`Λ(B j)`. Consequently the factorial count moment `𝔼 ∏ⱼ N(B j)^{(nⱼ)}`, where `nⱼ` of the indices
`i` are assigned to the window `B j` by `c`, is the product `∏ᵢ Λ(B (c i))`. This applies to
measurable windows with compact closure: they have finite intensity, since a point measure has
finitely many points in such a window.

## Main results

* `TauCeti.Probability.IsPoissonPointProcess.measure_lt_top_of_isCompact_closure`: measurable
  windows with compact closure have finite intensity.
* `TauCeti.Probability.IsPoissonPointProcess.hasLaw_toNat_count_pi`: the joint law of the counts of
  pairwise disjoint windows.
* `TauCeti.Probability.IsPoissonPointProcess.lintegral_factorialCountMoment`: the factorial count
  moments of pairwise disjoint windows of finite intensity.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Section 4.2.
-/

public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal Finset

namespace TauCeti.Probability.IsPoissonPointProcess

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {Λ : Measure S}

/-- A measurable window with compact closure has finite intensity, since a point measure has
finitely many points in it. -/
theorem measure_lt_top_of_isCompact_closure (h : IsPoissonPointProcess P N Λ) {W : Set S}
    (hW : MeasurableSet W) (hWc : IsCompact (closure W)) : Λ W < ∞ := by
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  have := IsPoissonRandomMeasure.isProbabilityMeasure h
  obtain ⟨ω, hω⟩ := (IsPoissonRandomMeasure.ae_eq_top h hW htop).exists
  refine ((N ω).count_lt_top hWc).ne ?_
  rw [← ENat.toENNReal_eq_top, PointMeasure.coe_count, hω]

variable {κ : Type*} [Fintype κ] {B : κ → Set S}

/-- **The counts of a Poisson point process in disjoint windows.** For a finite family of pairwise
disjoint measurable windows `B j`, the counts `N(B j)`, read as natural numbers, are independent
Poisson variables with means `Λ(B j)`. On a window of infinite intensity the count is almost surely
infinite, and both it and the mean are read as `0`. -/
theorem hasLaw_toNat_count_pi (h : IsPoissonPointProcess P N Λ) (hB : ∀ j, MeasurableSet (B j))
    (hd : Pairwise (Disjoint on B)) :
    HasLaw (fun ω j ↦ ((N ω).count (B j)).toNat)
      (Measure.pi fun j ↦ poissonMeasure (Λ (B j)).toNNReal) P := by
  have := IsPoissonRandomMeasure.isProbabilityMeasure h
  have hcount (ω : Ω) (j : κ) :
      ((N ω).count (B j)).toNat = ⌊((N ω : Measure S) (B j)).toNNReal⌋₊ := by
    rw [← PointMeasure.coe_count]
    cases (N ω).count (B j) <;> simp
  simp only [hcount]
  refine iIndepFun.hasLaw_pi (fun j ↦ ?_) ((IsPoissonRandomMeasure.iIndepFun_eval h hB hd).comp
    (fun _ x ↦ ⌊x.toNNReal⌋₊) fun _ ↦ by fun_prop)
  rcases eq_or_ne (Λ (B j)) ∞ with htop | hfin
  · rw [htop, ENNReal.toNNReal_top, poissonMeasure_zero]
    exact hasLaw_dirac_of_ae_eq ((IsPoissonRandomMeasure.ae_eq_top h (hB j) htop).mono
      fun ω hω ↦ by simp [hω])
  · exact IsPoissonRandomMeasure.hasLaw_natFloor h (hB j) hfin.lt_top

/-- **The factorial count moments of a Poisson point process** on a finite family of pairwise
disjoint measurable windows of finite intensity are products of intensities:
`𝔼 ∏ⱼ N(B j)^{(nⱼ)} = ∏ᵢ Λ(B (c i))`, where `nⱼ` is the number of indices `i` with `c i = j`. -/
theorem lintegral_factorialCountMoment [DecidableEq κ] (h : IsPoissonPointProcess P N Λ)
    {ι : Type*} [Fintype ι] (c : ι → κ) (hB : ∀ j, MeasurableSet (B j)) (hfin : ∀ j, Λ (B j) ≠ ∞)
    (hd : Pairwise (Disjoint on B)) :
    ∫⁻ ω, (N ω).factorialCountMoment B c ∂P = ∏ i, Λ (B (c i)) := by
  have hmom (j : κ) (n : ℕ) :
      ∫⁻ k, (k.descFactorial n : ℝ≥0∞) ∂poissonMeasure (Λ (B j)).toNNReal = Λ (B j) ^ n := by
    rw [← mixedPoissonMeasure_dirac, lintegral_descFactorial_mixedPoissonMeasure,
      lintegral_dirac, ENNReal.coe_toNNReal (hfin j)]
  simp only [PointMeasure.factorialCountMoment_def]
  rw [(h.hasLaw_toNat_count_pi hB hd).lintegral_comp
      (f := fun a ↦ ∏ j, ((a j).descFactorial #{i | c i = j} : ℝ≥0∞))
      (measurable_of_countable _).aemeasurable,
    lintegral_fintype_prod_eq_prod (fun j ↦ poissonMeasure (Λ (B j)).toNNReal)
      (f := fun j k ↦ (k.descFactorial #{i | c i = j} : ℝ≥0∞)) fun _ ↦ measurable_of_countable _]
  simp only [hmom, ← Finset.prod_const]
  exact Finset.prod_fiberwise' _ c fun j ↦ Λ (B j)

end TauCeti.Probability.IsPoissonPointProcess
