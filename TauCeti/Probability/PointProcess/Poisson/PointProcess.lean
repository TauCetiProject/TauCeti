/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Mixed.Basic
import TauCeti.Probability.PointProcess.Poisson.Simplicity

/-!
# Poisson point processes

A Poisson point process is a Poisson random measure whose realizations are point measures: a map
`N : Ω → PointMeasure S` whose underlying random measure has independent Poisson counts.

## Main definitions

* `TauCeti.Probability.IsPoissonPointProcess P N Λ`: the Poisson property of
  `N : Ω → PointMeasure S`, read on the underlying measures.

## Main results

* `TauCeti.Probability.IsPoissonPointProcess.measurable`: a Poisson point process is measurable
  into the point measures.
* `TauCeti.Probability.IsPoissonPointProcess.measure_lt_top_of_isCompact_closure`: the intensity
  of a Poisson point process is finite on measurable sets with compact closure.
* `TauCeti.Probability.IsPoissonPointProcess.isFiniteMeasureOnCompacts`: on an R₁ space whose
  open sets are measurable, the intensity of a Poisson point process is finite on compact sets.
* `TauCeti.Probability.IsPoissonPointProcess.ae_isSimple_iff`: for σ-finite intensity on a
  countably separated space, a Poisson point process is almost surely simple exactly when its
  intensity has no atoms.
* `TauCeti.Probability.IsPoissonPointProcess.lintegral_factorialCountMoment`: the factorial count
  moment `𝔼 ∏ⱼ N(Bⱼ)^{(nⱼ)}` on pairwise disjoint windows is `∏ᵢ Λ(B_{c i})`, the product of the
  intensities of the windows, each counted once for every index assigned to it.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Proposition 6.9, p. 49.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, manuscript, 2024, Definition 2.1.1, p. 29, Proposition 2.1.9, p. 32, and
  Example 5.1.6, pp. 229–230.
-/

public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal Finset

namespace TauCeti.Probability

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {Λ : Measure S}

/-- A **Poisson point process** with intensity `Λ`: a random point measure whose underlying random
measure is a Poisson random measure with intensity `Λ`. Multiple points are allowed. -/
abbrev IsPoissonPointProcess (P : Measure Ω) (N : Ω → PointMeasure S) (Λ : Measure S) : Prop :=
  IsPoissonRandomMeasure P (fun ω ↦ (N ω : Measure S)) Λ

/-- A random point measure is a Poisson point process exactly when its underlying random measure
is a Poisson random measure. -/
theorem isPoissonPointProcess_iff :
    IsPoissonPointProcess P N Λ ↔ IsPoissonRandomMeasure P (fun ω ↦ (N ω : Measure S)) Λ :=
  Iff.rfl

/-- A Poisson point process is measurable as a map into the point measures. -/
theorem IsPoissonPointProcess.measurable (h : IsPoissonPointProcess P N Λ) : Measurable N :=
  PointMeasure.measurable_iff.2 (IsPoissonRandomMeasure.measurable h)

/-- A Poisson point process with σ-finite intensity on a countably separated measurable space is
almost surely simple exactly when its intensity gives mass zero to every singleton. -/
theorem IsPoissonPointProcess.ae_isSimple_iff [MeasurableSpace.CountablySeparated S]
    [SigmaFinite Λ] (h : IsPoissonPointProcess P N Λ) :
    (∀ᵐ ω ∂P, (N ω).IsSimple) ↔ ∀ x, Λ {x} = 0 := by
  simp only [PointMeasure.isSimple_def]
  exact IsPoissonRandomMeasure.ae_forall_singleton_le_one_iff h

/-- **The intensity of a Poisson point process is finite on bounded windows**: a measurable set
with compact closure and infinite intensity would carry infinitely many points almost surely, while
every point measure is finite on compact sets. -/
theorem IsPoissonPointProcess.measure_lt_top_of_isCompact_closure (h : IsPoissonPointProcess P N Λ)
    {B : Set S} (hB : MeasurableSet B) (hBc : IsCompact (closure B)) : Λ B < ∞ := by
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  have := IsPoissonRandomMeasure.isProbabilityMeasure h
  obtain ⟨ω, hω⟩ := (IsPoissonRandomMeasure.ae_eq_top h hB htop).exists
  exact ((measure_mono subset_closure).trans_lt
    (hBc.measure_lt_top (μ := (N ω : Measure S)))).ne hω

/-- **The intensity of a Poisson point process is finite on compact sets**: on an R₁ space whose
open sets are measurable, the closure of a compact set is a compact measurable set, of finite
intensity. -/
theorem IsPoissonPointProcess.isFiniteMeasureOnCompacts [R1Space S] [OpensMeasurableSpace S]
    (h : IsPoissonPointProcess P N Λ) : IsFiniteMeasureOnCompacts Λ :=
  ⟨fun K hK ↦ (measure_mono subset_closure).trans_lt <|
    h.measure_lt_top_of_isCompact_closure isClosed_closure.measurableSet
      (by rw [closure_closure]; exact hK.closure)⟩

/-- **The factorial count moments of a Poisson point process**: for pairwise disjoint measurable
windows `B j` and an assignment `c` of `n` indices to them, `𝔼 ∏ⱼ N(Bⱼ)^{(nⱼ)} = ∏ᵢ Λ(B_{c i})`,
where `nⱼ` is the number of indices assigned to `B j`. The counts of disjoint windows are
independent, and the `k`th factorial moment of a Poisson count of mean `r` is `rᵏ`. Only the
windows that receive an index need finite intensity. -/
theorem IsPoissonPointProcess.lintegral_factorialCountMoment (h : IsPoissonPointProcess P N Λ)
    {m n : ℕ} (B : Fin m → Set S) (c : Fin n → Fin m) (hB : ∀ j, MeasurableSet (B j))
    (hfin : ∀ i, Λ (B (c i)) ≠ ∞) (hd : Pairwise (Disjoint on B)) :
    ∫⁻ ω, (N ω).factorialCountMoment B c ∂P = ∏ i, Λ (B (c i)) := by
  classical
  -- Windows that receive no index contribute the factor `1`; replace them by `∅`, so that every
  -- window has finite intensity and the counts are independent.
  set B' : Fin m → Set S := fun j ↦ if ∃ i, c i = j then B j else ∅ with hB'
  have hBc (i : Fin n) : B' (c i) = B (c i) := ite_eq_left ⟨i, rfl⟩
  have hB'm (j : Fin m) : MeasurableSet (B' j) := by
    simp only [hB']
    split_ifs
    exacts [hB j, .empty]
  have hB'fin (j : Fin m) : Λ (B' j) < ∞ := by
    by_cases hj : ∃ i, c i = j
    · obtain ⟨i, rfl⟩ := hj
      exact hBc i ▸ (hfin i).lt_top
    · simp [hB', hj]
  have hB'd : Pairwise (Disjoint on B') := fun j k hjk ↦ by
    simp only [Function.onFun, hB']
    split_ifs
    exacts [hd hjk, disjoint_bot_right, disjoint_bot_left, disjoint_bot_left]
  -- The factor of the window `B' j` is a measurable function `g j` of its mass.
  let g (j : Fin m) (a : ℝ≥0∞) : ℝ≥0∞ := (⌊a.toNNReal⌋₊.descFactorial #{i | c i = j} : ℝ≥0∞)
  have hg (j : Fin m) : Measurable (g j) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ (k.descFactorial #{i | c i = j} : ℝ≥0∞))).comp
      (Nat.measurable_floor.comp ENNReal.measurable_toNNReal)
  have hfactor (ξ : PointMeasure S) (j : Fin m) :
      ((ξ.count (B j)).toNat.descFactorial #{i | c i = j} : ℝ≥0∞) =
        g j ((ξ : Measure S) (B' j)) := by
    by_cases hj : ∃ i, c i = j
    · simp only [g, hB', ite_eq_left hj, ← PointMeasure.coe_count]
      cases ξ.count (B j) <;> simp
    · have : #{i | c i = j} = 0 := Finset.card_eq_zero.2 <|
        Finset.filter_eq_empty_iff.2 fun i _ hi ↦ hj ⟨i, hi⟩
      simp [g, this]
  have hX : iIndepFun (fun j ω ↦ g j ((N ω : Measure S) (B' j))) P :=
    (IsPoissonRandomMeasure.iIndepFun h hB'm hB'fin hB'd).comp g hg
  simp_rw [PointMeasure.factorialCountMoment_def, hfactor]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hX fun j ↦
      (hg j).comp ((Measure.measurable_coe (hB'm j)).comp (IsPoissonRandomMeasure.measurable h))]
  simp_rw [← hBc]
  rw [← Finset.prod_fiberwise' Finset.univ c fun j ↦ Λ (B' j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  -- The `k`th factorial moment of a Poisson count of mean `r` is `rᵏ`.
  rw [(IsPoissonRandomMeasure.hasLaw h (hB'm j) (hB'fin j)).lintegral_comp (hg j).aemeasurable,
    lintegral_map (hg j) (measurable_of_countable _), Finset.prod_const]
  simp only [g, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  rw [← mixedPoissonMeasure_dirac, lintegral_descFactorial_mixedPoissonMeasure,
    lintegral_dirac, ENNReal.coe_toNNReal (hB'fin j).ne]

end TauCeti.Probability
