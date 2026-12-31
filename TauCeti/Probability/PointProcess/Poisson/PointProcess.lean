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
import TauCeti.MeasureTheory.Measure.Comap
import TauCeti.Probability.Distributions.Poisson.Mixed.Basic
import TauCeti.Probability.PointProcess.Poisson.Law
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
* `TauCeti.Probability.IsPoissonPointProcess.identDistrib`,
  `TauCeti.Probability.IsPoissonPointProcess.measurable_map`: the law of a Poisson point process
  on the point measures is determined by the intensity, and depends measurably on it.
* `TauCeti.Probability.IsPoissonPointProcess.measure_setOf_forall_count_eq`: the counts on pairwise
  disjoint windows of finite intensity are given by the product of the Poisson probabilities.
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

/-- Poisson point processes with the same intensity have the same law on the point measures. The
sample spaces may differ. -/
theorem IsPoissonPointProcess.identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {N' : Ω' → PointMeasure S} (h : IsPoissonPointProcess P N Λ)
    (h' : IsPoissonPointProcess P' N' Λ) : IdentDistrib N N' P P' := by
  refine ⟨h.measurable.aemeasurable, h'.measurable.aemeasurable, ?_⟩
  refine Measure.map_injective_of_comap PointMeasure.measurableSpace_eq_comap ?_
  rw [Measure.map_map PointMeasure.measurable_toMeasure h.measurable,
    Measure.map_map PointMeasure.measurable_toMeasure h'.measurable]
  exact (IsPoissonRandomMeasure.identDistrib h h').map_eq

/-- If the intensity `Λ t` depends measurably on a parameter `t`, then so does the law, on the
point measures, of a Poisson point process with intensity `Λ t`. -/
theorem IsPoissonPointProcess.measurable_map {T : Type*} [MeasurableSpace T] {P : T → Measure Ω}
    {N : T → Ω → PointMeasure S} {Λ : T → Measure S} (hΛ : Measurable Λ)
    (h : ∀ t, IsPoissonPointProcess (P t) (N t) (Λ t)) : Measurable fun t ↦ (P t).map (N t) := by
  refine (Measure.measurable_iff_measurable_map_of_comap
    PointMeasure.measurableSpace_eq_comap).2 ?_
  refine (congrArg Measurable (funext fun t ↦ ?_)).mpr
    (IsPoissonRandomMeasure.measurable_map hΛ h)
  rw [Measure.map_map PointMeasure.measurable_toMeasure (h t).measurable, Function.comp_def]

/-- **The joint count probabilities of a Poisson point process**: on pairwise disjoint measurable
windows `A i` of finite intensity, the probability of the counts `k i` is the product of the
Poisson probabilities of the `k i` with the means `Λ (A i)`. -/
theorem IsPoissonPointProcess.measure_setOf_forall_count_eq (h : IsPoissonPointProcess P N Λ)
    {ι : Type*} [Fintype ι] {A : ι → Set S} (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, Λ (A i) < ∞) (hd : Pairwise (Disjoint on A)) (k : ι → ℕ) :
    P {ω | ∀ i, (N ω).count (A i) = (k i : ℕ∞)} =
      ∏ i, poissonMeasure (Λ (A i)).toNNReal {k i} := by
  simpa only [PointMeasure.count_eq_iff, ENat.toENNReal_coe] using
    IsPoissonRandomMeasure.measure_setOf_forall_eval_eq h hA hfin hd k

/-- **The factorial count moments of a Poisson point process**: for pairwise disjoint measurable
windows `B j` and an assignment `c` of `n` indices to them, `𝔼 ∏ⱼ N(Bⱼ)^{(nⱼ)} = ∏ᵢ Λ(B_{c i})`,
where `nⱼ` is the number of indices assigned to `B j`. The counts of disjoint windows are
independent, and the `k`th factorial moment of a Poisson count of mean `r` is `rᵏ`. Only the
windows that receive an index need finite intensity. -/
theorem IsPoissonPointProcess.lintegral_factorialCountMoment (h : IsPoissonPointProcess P N Λ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (B : κ → Set S) (c : ι → κ)
    (hB : ∀ j, MeasurableSet (B j)) (hfin : ∀ i, Λ (B (c i)) ≠ ∞)
    (hd : Pairwise (Disjoint on B)) :
    ∫⁻ ω, (N ω).factorialCountMoment B c ∂P = ∏ i, Λ (B (c i)) := by
  have := IsPoissonRandomMeasure.isProbabilityMeasure h
  -- The factor of the window `B j` is a measurable function `g j` of its mass.
  let g (j : κ) (a : ℝ≥0∞) : ℝ≥0∞ := (⌊a.toNNReal⌋₊.descFactorial #{i | c i = j} : ℝ≥0∞)
  have hg (j : κ) : Measurable (g j) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ (k.descFactorial #{i | c i = j} : ℝ≥0∞))).comp
      (Nat.measurable_floor.comp ENNReal.measurable_toNNReal)
  have hfactor (ξ : PointMeasure S) (j : κ) :
      ((ξ.count (B j)).toNat.descFactorial #{i | c i = j} : ℝ≥0∞) =
        g j ((ξ : Measure S) (B j)) := by
    simp only [g, ← PointMeasure.coe_count]
    cases ξ.count (B j) <;> simp
  have hX : iIndepFun (fun j ω ↦ g j ((N ω : Measure S) (B j))) P :=
    (IsPoissonRandomMeasure.iIndepFun_eval h hB hd).comp g hg
  simp_rw [PointMeasure.factorialCountMoment_def, hfactor]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hX fun j ↦
      (hg j).comp ((Measure.measurable_coe (hB j)).comp (IsPoissonRandomMeasure.measurable h)),
    ← Finset.prod_fiberwise' Finset.univ c fun j ↦ Λ (B j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  obtain hj | ⟨i, hi⟩ := ({i | c i = j} : Finset ι).eq_empty_or_nonempty
  · -- A window that receives no index contributes the factor `1`.
    simp [g, hj]
  -- The `k`th factorial moment of a Poisson count of mean `r` is `rᵏ`.
  have hfinj : Λ (B j) < ∞ := (Finset.mem_filter.1 hi).2 ▸ (hfin i).lt_top
  rw [(IsPoissonRandomMeasure.hasLaw_natFloor h (hB j) hfinj).lintegral_comp
      (f := fun k : ℕ ↦ (k.descFactorial #{i | c i = j} : ℝ≥0∞)) (by fun_prop),
    Finset.prod_const, ← mixedPoissonMeasure_dirac, lintegral_descFactorial_mixedPoissonMeasure,
    lintegral_dirac, ENNReal.coe_toNNReal hfinj.ne]

open Set in
/-- The intensity of a marked Poisson point process is finite on cylinders with compact base. -/
theorem IsPoissonRandomMeasure.measure_prod_univ_lt_top [R1Space S] [OpensMeasurableSpace S]
    {E : Type*} [MeasurableSpace E] {N : Ω → MarkedPointMeasure S E} {μ : Measure (S × E)}
    (hN : IsPoissonRandomMeasure P (fun ω ↦ (N ω : Measure (S × E))) μ) :
    ∀ K : Set S, IsCompact K → μ (K ×ˢ univ) < ∞ := by
  have h : IsPoissonPointProcess P (fun ω ↦ (N ω).ground) μ.fst := by
    simpa only [isPoissonPointProcess_iff, MarkedPointMeasure.toMeasure_ground, Measure.fst] using
      hN.map measurable_fst
  exact Measure.isFiniteMeasureOnCompacts_fst_iff.mp h.isFiniteMeasureOnCompacts

end TauCeti.Probability
