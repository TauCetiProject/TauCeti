/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.UniformCauchy
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Topology.UniformSpace.UniformConvergence.Summable

/-!
# Adapted limits from summable uniform errors

A sequence of strongly adapted processes with values in a complete metric space has a strongly
adapted limit if its successive increments exceed summable deterministic bounds with summable
probabilities on each time interval `(-∞, t]`. Convergence holds uniformly on every `(-∞, t]`
outside one common null set. The construction works on the original filtration: it does not repair
paths on a future-measurable exceptional event, which could destroy adaptation.

The time index is any directed preorder in which countably many times are cofinal, for instance `ℕ`,
`ℝ≥0`, an interval of `ℝ` or a finite chain. No regularity of the paths is assumed. If the time
index is a linear order with the order topology, uniform convergence on every `(-∞, t]` is locally
uniform (`TauCeti.tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic`), so the limit has
almost surely càdlàg paths when the approximants do (`TendstoLocallyUniformly.isCadlag`), and almost
surely continuous paths when the approximants do (`TendstoLocallyUniformly.continuous`).

This is the selection step for fast approximations to stochastic integrals and for limits of
martingales. The error probabilities can be obtained from maximal inequalities. A second theorem
identifies the selected process as a version of any prescribed fixed-time limit in measure.
Fixed-time versions are not asserted to be indistinguishable.

A sequence of strongly adapted processes with values in a complete metric space that is uniformly
Cauchy in measure on every `(-∞, t]` has a subsequence to which the selection applies
(`TauCeti.MeasureTheory.exists_strictMono_eventually_measure_lt_dist_le_of_cauchy`). Its selected
strongly adapted limit is the uniform-in-measure limit of the full sequence, and the subsequence
converges almost surely uniformly on every `(-∞, t]`. This gives a construction from a Cauchy
criterion, without presupposing fixed-time limits or summable errors for the original approximants.
The measure need not be finite.

The proofs use the Borel–Cantelli lemma, uniform convergence of sequences with summable increments,
and `StronglyMeasurable.limUnder` for a literally measurable choice at each time.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2, construction of the continuous stochastic integral.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TauCeti.Probability

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [Preorder ι] [MetricSpace E] [CompleteSpace E]
  [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated]
  {ℱ : Filtration ι mΩ} {X : ℕ → ι → Ω → E} {u : ℕ → ℝ}

/-- Select a strongly adapted limit from strongly adapted approximants whose successive distances
are, almost surely and for each `t`, eventually bounded on `(-∞, t]` by a summable deterministic
sequence. Outside one common null set, the approximants converge to it uniformly on every interval
`(-∞, t]`. -/
theorem exists_stronglyAdapted_tendstoUniformlyOn_of_ae_eventually_dist_le
    (hX : ∀ n, StronglyAdapted ℱ (X n)) (hu : Summable u)
    (herr : ∀ t, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ s ≤ t, dist (X (n + 1) s ω) (X n s ω) ≤ u n) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧
      ∀ᵐ ω ∂P, ∀ t, TendstoUniformlyOn (fun n s ↦ X n s ω) (fun s ↦ Y s ω) atTop (Iic t) := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact ⟨X 0, hX 0, Eventually.of_forall fun ω t ↦ isEmptyElim (X 0 t ω)⟩
  refine ⟨fun t ω ↦ limUnder atTop fun n ↦ X n t ω, fun t ↦ ?_, ?_⟩
  · let : MeasurableSpace Ω := ℱ t
    exact StronglyMeasurable.limUnder fun n ↦ hX n t
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Eventually.of_forall fun _ ↦ isEmptyElim
  -- It suffices to control the increments up to countably many times.
  obtain ⟨T, -, hT⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [ae_all_iff.2 fun k ↦ herr (T k)] with ω hω t
  obtain ⟨k, hk⟩ := (hT.eventually_ge_atTop t).exists
  refine (hu.tendstoUniformlyOn_limUnder ?_).mono (Iic_subset_Iic.2 hk)
  exact (hω k).mono fun n hn s hs ↦ (dist_comm _ _).trans_le (hn s hs)

/-- Select a strongly adapted limit from strongly adapted approximants with summable uniform
increment errors. Outside one common null set, the approximants converge to it uniformly on every
interval `(-∞, t]`; in particular the limit inherits almost surely every path property which is
closed under this convergence, such as being càdlàg on a linear order. Neither usual filtration
conditions nor finiteness of the measure are required. The exceptional events in the hypothesis are
measured by outer measure, so no separate measurability premise is needed. -/
theorem exists_stronglyAdapted_tendstoUniformlyOn_of_summable
    (hX : ∀ n, StronglyAdapted ℱ (X n)) (hu : Summable u)
    (herr : ∀ t, (∑' n, P {ω | ∃ s ≤ t, u n < dist (X (n + 1) s ω) (X n s ω)}) ≠ ∞) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧
      ∀ᵐ ω ∂P, ∀ t, TendstoUniformlyOn (fun n s ↦ X n s ω) (fun s ↦ Y s ω) atTop (Iic t) := by
  refine exists_stronglyAdapted_tendstoUniformlyOn_of_ae_eventually_dist_le hX hu fun t ↦ ?_
  filter_upwards [ae_eventually_notMem (herr t)] with ω hω
  exact hω.mono fun n hn s hs ↦ le_of_not_gt fun h ↦ hn ⟨s, hs, h⟩

/-- A prescribed fixed-time limit in measure has a strongly adapted version when its strongly
adapted approximants have summable uniform increment errors. The selected version is also their
almost surely uniform limit on every interval `(-∞, t]`. No finiteness of the measure, completeness
of the filtration, or path regularity of the prescribed limit is assumed. -/
theorem exists_stronglyAdapted_version_of_summable {Z : ι → Ω → E}
    (hX : ∀ n, StronglyAdapted ℱ (X n)) (hu : Summable u)
    (herr : ∀ t, (∑' n, P {ω | ∃ s ≤ t, u n < dist (X (n + 1) s ω) (X n s ω)}) ≠ ∞)
    (hZ : ∀ t, TendstoInMeasure P (fun n ↦ X n t) atTop (Z t)) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧ (∀ t, Y t =ᵐ[P] Z t) ∧
      ∀ᵐ ω ∂P, ∀ t, TendstoUniformlyOn (fun n s ↦ X n s ω) (fun s ↦ Y s ω) atTop (Iic t) := by
  obtain ⟨Y, hY, hlim⟩ := exists_stronglyAdapted_tendstoUniformlyOn_of_summable hX hu herr
  refine ⟨Y, hY, fun t ↦ ?_, hlim⟩
  obtain ⟨ns, hns, hsub⟩ := (hZ t).exists_seq_tendsto_ae
  filter_upwards [hlim, hsub] with ω hω hsubω
  exact tendsto_nhds_unique (((hω t).tendsto_at le_rfl).comp hns.tendsto_atTop) hsubω

/-- A sequence of strongly adapted processes uniformly Cauchy in measure on each interval `(-∞, t]`
has a strongly adapted limit. The entire sequence converges uniformly in measure; one strictly
increasing subsequence converges almost surely uniformly on every `(-∞, t]`. The measure need not be
finite, nor the filtration complete or right-continuous. Error events are measured by outer measure,
so no separate measurability of path suprema is required. -/
theorem exists_stronglyAdapted_tendsto_uniformlyInMeasure_of_cauchy
    (hX : ∀ n, StronglyAdapted ℱ (X n))
    (hC : ∀ (T : ι) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, P {ω | ∃ t ≤ T, ε < dist (X n t ω) (X m t ω)} ≤ δ) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧
      (∀ (T : ι) (ε : ℝ), 0 < ε →
        Tendsto (fun n ↦ P {ω | ∃ t ≤ T, ε < dist (X n t ω) (Y t ω)}) atTop (𝓝 0)) ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, ∀ T,
        TendstoUniformlyOn (fun k t ↦ X (ns k) t ω) (fun t ↦ Y t ω) atTop (Iic T) := by
  obtain ⟨ns, hns, hbound⟩ :=
    TauCeti.MeasureTheory.exists_strictMono_eventually_measure_lt_dist_le_of_cauchy hC
  obtain ⟨Y, hY, hlim⟩ := exists_stronglyAdapted_tendstoUniformlyOn_of_ae_eventually_dist_le
    (P := P) (fun k ↦ hX (ns k)) (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
      (by norm_num)) fun T ↦ by
    filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measure_le
      (by simp) (hbound T)] with ω hω
    exact hω.mono fun n hn t ht ↦ le_of_not_gt fun h ↦ hn ⟨t, ht, h⟩
  refine ⟨Y, hY, fun T ε hε ↦ ?_, ns, hns, hlim⟩
  exact TauCeti.MeasureTheory.tendsto_measure_exists_lt_dist_of_cauchy_of_subseq_tendsto_ae
    (s := Iic T) (hC T) hns.tendsto_atTop
    (hlim.mono fun ω hω t ht ↦ (hω T).tendsto_at ht) hε

end TauCeti.Probability
