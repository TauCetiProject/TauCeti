/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Measure.RieszCapacity
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Riesz capacity of decreasing sequences of compact sets

The `s`-energy of a probability measure is lower semicontinuous for weak convergence, because the
Riesz kernel is a continuous function with values in `ℝ≥0∞`. The probability measures carried by a
compact set form a weakly compact set, so capacity is continuous along decreasing sequences of
compact sets: `capacity s (⋂ n, K n) = ⨅ n, capacity s (K n)`. Hence a compact set has nonzero
capacity as soon as compact neighbourhoods shrinking to it have capacities bounded below. Such a
bound is usually obtained by conditioning one fixed measure on the neighbourhoods
(`TauCeti.le_capacity_of_mul_energy_restrict_le`).

## Main results

* `TauCeti.lowerSemicontinuous_energy`: energy is lower semicontinuous in the probability measure.
* `TauCeti.capacity_iInter_of_antitone`: capacity along a decreasing sequence of compact sets.
* `TauCeti.le_capacity_of_mul_energy_restrict_le`: a lower bound for the capacity of `K` from the
  mass that a measure gives to `K` and the energy of its restriction to `K`.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972, Chapter II.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace TauCeti

/-- A lower bound for capacity by conditioning: if a measure `μ` gives the set `K` a finite nonzero
mass, and the `s`-energy of its restriction to `K` is at most `c⁻¹ * μ K ^ 2`, then `K` has
`s`-capacity at least `c`. -/
theorem le_capacity_of_mul_energy_restrict_le {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] {s : ℝ} {K : Set X} {μ : Measure X} {c : ℝ≥0∞} (hK : MeasurableSet K)
    (h0 : μ K ≠ 0) (htop : μ K ≠ ∞) (h : c * energy s (μ.restrict K) ≤ μ K ^ 2) :
    c ≤ capacity s K := by
  have := cond_isProbabilityMeasure_of_finite h0 htop
  have hcond : (μ.restrict K)[|K] = μ[|K] := by
    simp [ProbabilityTheory.cond, Measure.restrict_restrict hK]
  have henergy : energy s μ[|K] ≤ energy s (μ.restrict K) / μ K ^ 2 := by
    simpa [hcond] using energy_cond_le (μ.restrict K) K s
  have hcarried : μ[|K] Kᶜ = 0 := by
    rw [cond_apply hK, inter_compl_self, measure_empty, mul_zero]
  refine le_trans ?_ (inv_energy_le_capacity μ[|K] hcarried)
  refine (ENNReal.le_inv_iff_mul_le).2 ((mul_le_mul_right henergy c).trans ?_)
  rw [← mul_div_assoc]
  exact ENNReal.div_le_of_le_mul (by simpa using h)

/-- The `s`-energy is lower semicontinuous in the probability measure, for the topology of weak
convergence. -/
theorem lowerSemicontinuous_energy {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (s : ℝ) :
    LowerSemicontinuous fun μ : ProbabilityMeasure X ↦ energy s (μ : Measure X) := by
  have hk : Continuous fun p : X × X ↦ edist p.1 p.2 ^ (-s) :=
    ENNReal.continuous_rpow_const.comp continuous_edist
  convert (lowerSemicontinuous_lintegral_probabilityMeasure hk.lowerSemicontinuous).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)) using 1
  funext μ
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_prod, id]
  rw [energy_def, lintegral_prod _ hk.measurable.aemeasurable]

/-- **Continuity of capacity from above on compact sets.** The capacity of the intersection of a
decreasing sequence of compact sets is the infimum of their capacities. -/
theorem capacity_iInter_of_antitone {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {K : ℕ → Set X} (hK : Antitone K)
    (hc : ∀ n, IsCompact (K n)) (s : ℝ) : capacity s (⋂ n, K n) = ⨅ n, capacity s (K n) := by
  refine le_antisymm (le_iInf fun n ↦ capacity_mono (iInter_subset K n))
    (le_of_forall_lt_imp_le_of_dense fun c hcK ↦ ?_)
  -- a probability measure `μ n` carried by `K n` with energy at most `c⁻¹`, for every `n`
  have h (n : ℕ) : ∃ μ : ProbabilityMeasure X, (μ : Measure X) (K n)ᶜ = 0 ∧
      energy s (μ : Measure X) ≤ c⁻¹ := by
    have hn : ¬capacity s (K n) ≤ c := (hcK.trans_le (iInf_le _ n)).not_ge
    rw [capacity_le_iff] at hn
    push Not at hn
    obtain ⟨μ, hμ, hμK, hcμ⟩ := hn
    exact ⟨⟨μ, hμ⟩, hμK, ENNReal.le_inv_iff_le_inv.1 hcμ.le⟩
  choose μ hμK hμE using h
  -- the measures `μ n` have a weak cluster point `ν`, since all are carried by `K 0`
  have hmem : ∀ n, μ n ∈ {ν : ProbabilityMeasure X | ∀ _ : ℕ, ν (K 0)ᶜ ≤ 0} := fun n _ ↦ by
    refine (ProbabilityMeasure.null_iff_toMeasure_null _ _).2 ?_ |>.le
    exact measure_mono_null (compl_subset_compl.2 (hK n.zero_le)) (hμK n)
  obtain ⟨ν, -, hν⟩ := (isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := 0) tendsto_const_nhds (fun _ ↦ hc 0) (.inl inferInstance)).ultrafilter_le_nhds'
    ((hyperfilter ℕ).map μ) (Ultrafilter.mem_map.2 (univ_mem' hmem))
  have hlim : Tendsto μ (hyperfilter ℕ) (𝓝 ν) := hν
  have hνK (m : ℕ) : (ν : Measure X) (K m)ᶜ = 0 := by
    refine (prob_compl_eq_zero_iff (hc m).measurableSet).2 (le_antisymm prob_le_one ?_)
    refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
      (hc m).isClosed)
    refine le_limsup_of_frequently_le (Eventually.frequently ?_)
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop m)] with n hn
    exact ((prob_compl_eq_zero_iff (hc m).measurableSet).1
      (measure_mono_null (compl_subset_compl.2 (hK hn)) (hμK n))).ge
  have hνE : energy s (ν : Measure X) ≤ c⁻¹ :=
    ((lowerSemicontinuous_energy s).isClosed_preimage c⁻¹).mem_of_tendsto hlim (.of_forall hμE)
  refine (ENNReal.le_inv_iff_le_inv.1 hνE).trans (inv_energy_le_capacity (ν : Measure X) ?_)
  rw [compl_iInter]
  exact measure_iUnion_null hνK

end TauCeti
