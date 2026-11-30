/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.MeasureTheory.Function.UniformConvergence

/-!
# Continuous adapted limits from summable uniform errors

An adapted sequence with almost surely continuous paths has an adapted, almost surely
continuous limit if its successive increments exceed summable deterministic bounds with
summable probabilities on each bounded time interval. Convergence holds uniformly on every
finite horizon outside one common null set. The construction works on the original filtration:
it does not repair paths on a future-measurable exceptional event, which could destroy adaptation.

This is the continuous-process selection step for fast approximations to stochastic integrals.
The error probabilities can be obtained from maximal inequalities. A second theorem identifies
the selected process as a version of any prescribed fixed-time limit in measure. Fixed-time
versions are not asserted to be indistinguishable.

On a finite measure space, a sequence that is uniformly Cauchy in probability on every
finite horizon admits such a fast subsequence. Its selected limit is the uniform-in-probability
limit of the full sequence, and the subsequence converges almost surely uniformly on all
finite horizons. This gives a construction from a Cauchy criterion, without presupposing
fixed-time limits or summable errors for the original approximants; the corresponding fixed-set
version without adaptedness or finiteness is
`TauCeti.MeasureTheory.exists_tendsto_uniformlyInMeasure_of_cauchy`.

The proofs use Mathlib's Borel–Cantelli lemma, uniform convergence of telescoping series, and
`StronglyMeasurable.limUnder` for a literally measurable choice at each time.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2, construction of the continuous stochastic integral.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [CompleteSpace E]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℕ → ℝ≥0 → Ω → E} {u : ℕ → ℝ}

/-- Select a continuous adapted limit from approximants with summable uniform increment errors.
Only almost-sure continuity is required of each approximant. The conclusion uses one common
full-measure event for continuity and uniform convergence on all finite horizons. Neither usual
filtration conditions nor finiteness of the measure are required. The exceptional events in the
hypothesis are measured by outer measure, so no separate measurability premise is needed. -/
theorem exists_stronglyAdapted_tendstoUniformlyOn_of_summable
    (hX : ∀ n, StronglyAdapted ℱ (X n))
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t ↦ X n t ω)) (hu : Summable u)
    (herr : ∀ T : ℕ, (∑' n, P {ω | ∃ t ≤ (T : ℝ≥0),
      u n < ‖X (n + 1) t ω - X n t ω‖}) ≠ ∞) :
    ∃ Y : ℝ≥0 → Ω → E, StronglyAdapted ℱ Y ∧
      ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) ∧ ∀ T : ℝ≥0,
        TendstoUniformlyOn (fun n t ↦ X n t ω) (fun t ↦ Y t ω) atTop (Iic T) := by
  let Y : ℝ≥0 → Ω → E := fun t ω ↦ limUnder atTop (fun n ↦ X n t ω)
  have hY : StronglyAdapted ℱ Y := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact StronglyMeasurable.limUnder (fun n ↦ hX n t)
  have hunif : ∀ᵐ ω ∂P, ∀ T : ℕ, ContinuousOn (fun t ↦ Y t ω) (Iic (T : ℝ≥0)) ∧
      TendstoUniformlyOn (fun n t ↦ X n t ω) (fun t ↦ Y t ω) atTop (Iic (T : ℝ≥0)) :=
    ae_all_iff.2 fun T ↦
      TauCeti.MeasureTheory.ae_continuousOn_and_tendstoUniformlyOn_limUnder_of_summable
        (fun n ↦ (hc n).mono fun ω hω ↦ hω.continuousOn) hu (herr T)
  refine ⟨Y, hY, hunif.mono fun ω hω ↦ ⟨continuous_iff_continuousAt.2 fun t ↦ ?_, fun T ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt t
    exact (hω N).1.continuousAt (Iic_mem_nhds hN)
  · obtain ⟨N, hN⟩ := exists_nat_ge T
    exact (hω N).2.mono (Iic_subset_Iic.2 hN)

/-- A prescribed fixed-time limit in measure has an adapted, almost surely continuous version
when its continuous adapted approximants have summable uniform increment errors. The selected
version is also their almost surely uniform limit on every finite horizon. No finiteness of the
measure, completeness of the filtration, or path regularity of the prescribed limit is assumed. -/
theorem exists_continuous_stronglyAdapted_version_of_summable
    {Z : ℝ≥0 → Ω → E} (hX : ∀ n, StronglyAdapted ℱ (X n))
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t ↦ X n t ω)) (hu : Summable u)
    (herr : ∀ T : ℕ, (∑' n, P {ω | ∃ t ≤ (T : ℝ≥0),
      u n < ‖X (n + 1) t ω - X n t ω‖}) ≠ ∞)
    (hZ : ∀ t, TendstoInMeasure P (fun n ↦ X n t) atTop (Z t)) :
    ∃ Y : ℝ≥0 → Ω → E, StronglyAdapted ℱ Y ∧ (∀ t, Y t =ᵐ[P] Z t) ∧
      ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) ∧ ∀ T : ℝ≥0,
        TendstoUniformlyOn (fun n t ↦ X n t ω) (fun t ↦ Y t ω) atTop (Iic T) := by
  obtain ⟨Y, hY, hlim⟩ :=
    exists_stronglyAdapted_tendstoUniformlyOn_of_summable hX hc hu herr
  refine ⟨Y, hY, fun t ↦ ?_, hlim⟩
  obtain ⟨ns, hns, hsub⟩ := (hZ t).exists_seq_tendsto_ae
  filter_upwards [hlim, hsub] with ω hω hsubω
  exact tendsto_nhds_unique (((hω.2 t).tendsto_at le_rfl).comp hns.tendsto_atTop) hsubω

/-- A continuous adapted sequence uniformly Cauchy in probability on each bounded horizon has
an adapted, almost surely continuous limit. The entire sequence converges uniformly in
probability; one strictly increasing subsequence converges almost surely uniformly on every
finite horizon. The filtration need not be complete or right-continuous. Error events are
measured by outer measure, so no separate measurability of path suprema is required. -/
theorem exists_stronglyAdapted_tendsto_uniformlyInMeasure_of_cauchy [IsFiniteMeasure P]
    (hX : ∀ n, StronglyAdapted ℱ (X n))
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t ↦ X n t ω))
    (hC : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        P {ω | ∃ t ≤ T, ε < ‖X n t ω - X m t ω‖} ≤ δ) :
    ∃ Y : ℝ≥0 → Ω → E, StronglyAdapted ℱ Y ∧
      (∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
        Tendsto (fun n ↦ P {ω | ∃ t ≤ T, ε < ‖X n t ω - Y t ω‖}) atTop (𝓝 0)) ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) ∧ ∀ T : ℝ≥0,
          TendstoUniformlyOn (fun k t ↦ X (ns k) t ω) (fun t ↦ Y t ω) atTop (Iic T) := by
  -- Diagonalize both horizons and error sizes, then make the selected indices increasing.
  obtain ⟨ns, hns, hns_le⟩ := TauCeti.MeasureTheory.exists_strictMono_cauchy_subseq
    (μ := P) (X := X) (fun k : ℕ ↦ Iic (k : ℝ≥0))
    fun k ↦ hC k ((1 / 2 : ℝ) ^ k) (by positivity)
      ((1 / 2 : ℝ≥0∞) ^ k) (ENNReal.pow_pos (by norm_num) k)
  have herr (T : ℕ) : (∑' k, P {ω | ∃ t ≤ (T : ℝ≥0),
      (1 / 2 : ℝ) ^ k < ‖X (ns (k + 1)) t ω - X (ns k) t ω‖}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (g := fun k ↦
        (if k < T then P univ else 0) + (1 / 2 : ℝ≥0∞) ^ k) fun k ↦ ?_)
    · rw [CompleteLattice.summable.tsum_add CompleteLattice.summable,
        tsum_eq_sum (s := Finset.range T) (fun k hk ↦ ite_eq_right (by simpa using hk)),
        ENNReal.tsum_geometric]
      exact ENNReal.add_ne_top.2
        ⟨ENNReal.sum_ne_top.2 fun _ _ ↦ by split_ifs <;> simp, by norm_num⟩
    · by_cases hk : k < T
      · simp only [hk, ↓reduceIte]
        exact (measure_mono (subset_univ _)).trans le_self_add
      · simp only [hk, ↓reduceIte, zero_add]
        refine (measure_mono ?_).trans (hns_le k)
        rintro ω ⟨t, ht, he⟩
        exact ⟨t, ht.trans (by exact_mod_cast not_lt.1 hk), he⟩
  obtain ⟨Y, hY, hlim⟩ := exists_stronglyAdapted_tendstoUniformlyOn_of_summable
    (fun k ↦ hX (ns k)) (fun k ↦ hc (ns k)) summable_geometric_two herr
  refine ⟨Y, hY, fun T ε hε ↦ ?_, ns, hns, hlim⟩
  exact TauCeti.MeasureTheory.tendsto_uniformlyInMeasure_of_cauchy_of_tendstoUniformlyOn
    (hC T) hns (hlim.mono fun _ hω ↦ hω.2 T) hε

end TauCeti.Probability
