/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Analysis.Normed.Group.FunctionSeries
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Adapted limits from summable uniform errors

An adapted sequence of processes has an adapted limit if its successive increments exceed summable
deterministic bounds with summable probabilities on each time interval `(-∞, t]`. Convergence holds
uniformly on every `(-∞, t]` outside one common null set. The construction works on the original
filtration: it does not repair paths on a future-measurable exceptional event, which could destroy
adaptation.

The time index is any directed preorder in which countably many times are cofinal, for instance `ℕ`,
`ℝ≥0`, an interval of `ℝ` or a finite chain. No regularity of the paths is assumed. On a linear
order, uniform convergence on every `(-∞, t]` is locally uniform
(`TauCeti.tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic`), so the limit has almost surely
càdlàg paths when the approximants do (`TendstoLocallyUniformly.isCadlag`), and almost surely
continuous paths when the approximants do (`TendstoLocallyUniformly.continuous`).

This is the selection step for fast approximations to stochastic integrals and for limits of
martingales. The error probabilities can be obtained from maximal inequalities. A second theorem
identifies the selected process as a version of any prescribed fixed-time limit in measure.
Fixed-time versions are not asserted to be indistinguishable.

On a finite measure space, a sequence that is uniformly Cauchy in probability on every `(-∞, t]`
admits such a fast subsequence. Its selected limit is the uniform-in-probability limit of the full
sequence, and the subsequence converges almost surely uniformly on every `(-∞, t]`. This gives a
construction from a Cauchy criterion, without presupposing fixed-time limits or summable errors for
the original approximants.

The proofs use Mathlib's Borel–Cantelli lemma, uniform convergence of telescoping series, and
`StronglyMeasurable.limUnder` for a literally measurable choice at each time.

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
  [Preorder ι] [NormedAddCommGroup E]
  {ℱ : Filtration ι mΩ} {X : ℕ → ι → Ω → E} {u : ℕ → ℝ}

section Selection

variable [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated] [CompleteSpace E]

/-- Select an adapted limit from approximants with summable uniform increment errors. Outside one
common null set, the approximants converge to it uniformly on every interval `(-∞, t]`; in
particular the limit inherits almost surely every path property which is closed under this
convergence, such as being càdlàg on a linear order. Neither usual filtration conditions nor
finiteness of the measure are required. The exceptional events in the hypothesis are measured by
outer measure, so no separate measurability premise is needed. -/
theorem exists_stronglyAdapted_tendstoUniformlyOn_of_summable
    (hX : ∀ n, StronglyAdapted ℱ (X n)) (hu : Summable u)
    (herr : ∀ t, (∑' n, P {ω | ∃ s ≤ t, u n < ‖X (n + 1) s ω - X n s ω‖}) ≠ ∞) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧
      ∀ᵐ ω ∂P, ∀ t, TendstoUniformlyOn (fun n s ↦ X n s ω) (fun s ↦ Y s ω) atTop (Iic t) := by
  refine ⟨fun t ω ↦ limUnder atTop fun n ↦ X n t ω, fun t ↦ ?_, ?_⟩
  · let : MeasurableSpace Ω := ℱ t
    exact StronglyMeasurable.limUnder fun n ↦ hX n t
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Eventually.of_forall fun _ ↦ isEmptyElim
  -- It suffices to control the increments up to countably many times.
  obtain ⟨T, -, hT⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [ae_all_iff.2 fun k ↦ ae_eventually_notMem (herr (T k))] with ω hω t
  obtain ⟨k, hk⟩ := (hT.eventually_ge_atTop t).exists
  refine (tendstoUniformlyOn_limUnder_of_summable hu ?_).mono (Iic_subset_Iic.2 hk)
  exact (hω k).mono fun n hn s hs ↦ le_of_not_gt fun h ↦ hn ⟨s, hs, h⟩

/-- A prescribed fixed-time limit in measure has an adapted version when its adapted approximants
have summable uniform increment errors. The selected version is also their almost surely uniform
limit on every interval `(-∞, t]`. No finiteness of the measure, completeness of the filtration, or
path regularity of the prescribed limit is assumed. -/
theorem exists_stronglyAdapted_version_of_summable {Z : ι → Ω → E}
    (hX : ∀ n, StronglyAdapted ℱ (X n)) (hu : Summable u)
    (herr : ∀ t, (∑' n, P {ω | ∃ s ≤ t, u n < ‖X (n + 1) s ω - X n s ω‖}) ≠ ∞)
    (hZ : ∀ t, TendstoInMeasure P (fun n ↦ X n t) atTop (Z t)) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧ (∀ t, Y t =ᵐ[P] Z t) ∧
      ∀ᵐ ω ∂P, ∀ t, TendstoUniformlyOn (fun n s ↦ X n s ω) (fun s ↦ Y s ω) atTop (Iic t) := by
  obtain ⟨Y, hY, hlim⟩ := exists_stronglyAdapted_tendstoUniformlyOn_of_summable hX hu herr
  refine ⟨Y, hY, fun t ↦ ?_, hlim⟩
  obtain ⟨ns, hns, hsub⟩ := (hZ t).exists_seq_tendsto_ae
  filter_upwards [hlim, hsub] with ω hω hsubω
  exact tendsto_nhds_unique (((hω t).tendsto_at le_rfl).comp hns.tendsto_atTop) hsubω

end Selection

/-- A uniformly Cauchy sequence in probability converges uniformly in probability to any
almost surely pointwise subsequential limit on the same horizon. -/
private lemma tendsto_uniformlyInMeasure_of_cauchy_of_subseq_tendsto_ae
    {Y : ι → Ω → E} {ns : ℕ → ℕ} {T : ι}
    (hC : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        P {ω | ∃ t ≤ T, ε < ‖X n t ω - X m t ω‖} ≤ δ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Tendsto (fun k ↦ X (ns k) t ω) atTop (𝓝 (Y t ω)))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ t ≤ T, ε < ‖X n t ω - Y t ω‖}) atTop (𝓝 0) := by
  -- Pass the Cauchy bound to the limit using continuity from below of outer measure.
  apply ENNReal.tendsto_atTop_zero.mpr
  intro δ hδ
  obtain ⟨K, hK⟩ := hC (ε / 2) (by positivity) δ hδ
  refine ⟨K, fun n hn ↦ ?_⟩
  let A (k : ℕ) := {ω | ∃ t ≤ T, ε / 2 < ‖X n t ω - X (ns k) t ω‖}
  let B (j : ℕ) := ⋂ k ≥ j, A k
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hns.eventually_ge_atTop K)
  have hB : ∀ j, P (B j) ≤ δ := by
    intro j
    exact (measure_mono (iInter_subset_of_subset (max j J)
      (iInter_subset_of_subset (le_max_left _ _) Subset.rfl))).trans
      (hK n hn (ns (max j J)) (hJ _ (le_max_right _ _)))
  have hmono : Monotone B := by
    intro i j hij ω hω
    exact mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hω k (hij.trans hk)
  have hsub : {ω | ∃ t ≤ T, ε < ‖X n t ω - Y t ω‖} ≤ᵐ[P] ⋃ j, B j := by
    filter_upwards [hlim] with ω hω hbad
    obtain ⟨t, ht, herr⟩ := hbad
    have hp := hω t ht
    have he : ∀ᶠ k in atTop, ε / 2 < ‖X n t ω - X (ns k) t ω‖ :=
      ((tendsto_const_nhds.sub hp).norm).eventually
        (lt_mem_nhds (by linarith : ε / 2 < ‖X n t ω - Y t ω‖))
    obtain ⟨j, hj⟩ := eventually_atTop.1 he
    exact mem_iUnion.mpr ⟨j, mem_iInter₂.mpr fun k hk ↦ ⟨t, ht, hj k hk⟩⟩
  exact (measure_mono_ae hsub).trans (by rw [hmono.measure_iUnion]; exact iSup_le hB)

/-- An adapted sequence uniformly Cauchy in probability on each interval `(-∞, t]` has an adapted
limit. The entire sequence converges uniformly in probability; one strictly increasing subsequence
converges almost surely uniformly on every `(-∞, t]`. The filtration need not be complete or
right-continuous. Error events are measured by outer measure, so no separate measurability of path
suprema is required. -/
theorem exists_stronglyAdapted_tendsto_uniformlyInMeasure_of_cauchy
    [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated] [CompleteSpace E]
    [IsFiniteMeasure P] (hX : ∀ n, StronglyAdapted ℱ (X n))
    (hC : ∀ (T : ι) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        P {ω | ∃ t ≤ T, ε < ‖X n t ω - X m t ω‖} ≤ δ) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧
      (∀ (T : ι) (ε : ℝ), 0 < ε →
        Tendsto (fun n ↦ P {ω | ∃ t ≤ T, ε < ‖X n t ω - Y t ω‖}) atTop (𝓝 0)) ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, ∀ T,
        TendstoUniformlyOn (fun k t ↦ X (ns k) t ω) (fun t ↦ Y t ω) atTop (Iic T) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨X 0, hX 0, isEmptyElim, id, strictMono_id, Eventually.of_forall fun _ ↦ isEmptyElim⟩
  obtain ⟨S, -, hS⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  -- Diagonalize both horizons and error sizes, then make the selected indices increasing.
  have hr : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := summable_geometric_two
  have hex (k : ℕ) := hC (S k) ((1 / 2 : ℝ) ^ k) (by positivity)
    (ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) (by positivity)
  choose N hN using hex
  obtain ⟨ns, hns, hnsN⟩ := Filter.extraction_forall_of_eventually'
    (P := fun k n ↦ N k ≤ n) fun k ↦ ⟨N k, fun _ h ↦ h⟩
  have herr (T : ι) : (∑' k, P {ω | ∃ t ≤ T,
      (1 / 2 : ℝ) ^ k < ‖X (ns (k + 1)) t ω - X (ns k) t ω‖}) ≠ ∞ := by
    refine (Filter.EventuallyLE.ennreal_tsum_lt_top (b := fun k ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ k))
      ?_ (fun _ ↦ measure_ne_top _ _) hr.tsum_ofReal_lt_top).ne
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hS.eventually_ge_atTop T] with k hk
    refine (measure_mono ?_).trans
      (hN k (ns (k + 1)) ((hnsN k).trans (hns.monotone k.le_succ)) (ns k) (hnsN k))
    exact fun ω ⟨t, ht, he⟩ ↦ ⟨t, ht.trans hk, he⟩
  obtain ⟨Y, hY, hlim⟩ := exists_stronglyAdapted_tendstoUniformlyOn_of_summable
    (fun k ↦ hX (ns k)) hr herr
  refine ⟨Y, hY, fun T ε hε ↦ ?_, ns, hns, hlim⟩
  exact tendsto_uniformlyInMeasure_of_cauchy_of_subseq_tendsto_ae (hC T)
    hns.tendsto_atTop (hlim.mono fun ω hω t ht ↦ (hω T).tendsto_at ht) ε hε

end TauCeti.Probability
