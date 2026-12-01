/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Analysis.Normed.Group.FunctionSeries

/-!
# Almost sure and uniform-in-measure convergence from increment bounds

If a sequence of random functions `X n : α → Ω → E` into a Banach space has consecutive increments
on a set `s : Set α` exceeding `u n` only on events of summable outer measure, with `Summable u`,
then `X n · ω` converges uniformly on `s` to `limUnder atTop (fun n ↦ X n · ω)` almost
everywhere (`TauCeti.MeasureTheory.ae_tendstoUniformlyOn_limUnder_of_summable`). When `α` is a
topological space and each `X n · ω` is almost surely continuous on `s`, the limit is also
almost surely continuous on `s`
(`TauCeti.MeasureTheory.ae_continuousOn_and_tendstoUniformlyOn_limUnder_of_summable`).

On an arbitrary set `s`, `TauCeti.MeasureTheory.tendsto_uniformlyInMeasure_of_subseq_tendsto_ae`
transfers uniform comparison in outer measure against a reference sequence to any almost surely
pointwise subsequential limit on `s`. When each `X n · ω` is almost surely continuous on `s` and
the sequence is uniformly Cauchy in outer measure on `s`,
`TauCeti.MeasureTheory.exists_tendsto_uniformlyInMeasure_of_cauchy` constructs an almost surely
continuous limit on `s` to which the full sequence converges uniformly in outer measure on `s` and a
strictly increasing subsequence converges almost surely uniformly on `s`, with no finiteness or
measurability assumption.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

variable {α Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [CompleteSpace E]

/-- On an arbitrary set `s`, summable uniform increment bounds outside events of summable measure
yield almost sure uniform convergence on `s` to `limUnder atTop (fun n ↦ X n t ω)`. -/
theorem ae_tendstoUniformlyOn_limUnder_of_summable
    {s : Set α} {X : ℕ → α → Ω → E} {u : ℕ → ℝ} (hu : Summable u)
    (herr : (∑' n, μ {ω | ∃ t ∈ s, u n < ‖X (n + 1) t ω - X n t ω‖}) ≠ ∞) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n t ↦ X n t ω)
      (fun t ↦ limUnder atTop (fun n ↦ X n t ω)) atTop s := by
  have hbound : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ t ∈ s, ‖X (n + 1) t ω - X n t ω‖ ≤ u n := by
    filter_upwards [ae_eventually_notMem herr] with ω hω
    exact hω.mono fun n hn t ht ↦ le_of_not_gt fun h ↦ hn ⟨t, ht, h⟩
  filter_upwards [hbound] with ω hω
  exact TauCeti.tendstoUniformlyOn_limUnder_of_eventually (f := fun n t ↦ X n t ω) hu hω

/-- On an arbitrary set `s` in a topological space, summable uniform increment bounds yield a.s.
continuity on `s` and a.s. uniform convergence on `s` of `limUnder atTop (fun n ↦ X n t ω)`. -/
theorem ae_continuousOn_and_tendstoUniformlyOn_limUnder_of_summable [TopologicalSpace α]
    {s : Set α} {X : ℕ → α → Ω → E} {u : ℕ → ℝ}
    (hc : ∀ n, ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X n t ω) s) (hu : Summable u)
    (herr : (∑' n, μ {ω | ∃ t ∈ s, u n < ‖X (n + 1) t ω - X n t ω‖}) ≠ ∞) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ limUnder atTop (fun n ↦ X n t ω)) s ∧
      TendstoUniformlyOn (fun n t ↦ X n t ω)
        (fun t ↦ limUnder atTop (fun n ↦ X n t ω)) atTop s := by
  filter_upwards [ae_tendstoUniformlyOn_limUnder_of_summable hu herr, ae_all_iff.2 hc]
    with ω hunif hcω
  exact ⟨hunif.continuousOn (Frequently.of_forall hcω), hunif⟩

omit [CompleteSpace E] in
/-- A filter-indexed family uniformly close in outer measure on `s` to a reference sequence
converges uniformly in outer measure on `s` to any almost surely pointwise subsequential limit
of the reference sequence on `s`. -/
theorem tendsto_uniformlyInMeasure_of_subseq_tendsto_ae
    {ι : Type*} {l : Filter ι} {s : Set α} {X : ℕ → α → Ω → E} {Z : ι → α → Ω → E}
    {Y : α → Ω → E} {ns : ℕ → ℕ} {ε : ℝ}
    (hC : ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ i in l, ∀ᶠ m in atTop,
      μ {ω | ∃ t ∈ s, ε / 2 < ‖Z i t ω - X m t ω‖} ≤ δ)
    (hns : Tendsto ns atTop atTop)
    (hlim : ∀ᵐ ω ∂μ, ∀ t ∈ s,
      Tendsto (fun k ↦ X (ns k) t ω) atTop (𝓝 (Y t ω))) :
    Tendsto (fun i ↦ μ {ω | ∃ t ∈ s, ε < ‖Z i t ω - Y t ω‖}) l (𝓝 0) := by
  -- Pass the uniform comparison to the limit using continuity from below of outer measure.
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  filter_upwards [hC δ hδ] with i hi
  obtain ⟨K, hK⟩ := eventually_atTop.1 hi
  let A (k : ℕ) := {ω | ∃ t ∈ s, ε / 2 < ‖Z i t ω - X (ns k) t ω‖}
  let B (j : ℕ) := ⋂ k ≥ j, A k
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hns.eventually_ge_atTop K)
  have hB : ∀ j, μ (B j) ≤ δ := fun j ↦
    (measure_mono (iInter_subset_of_subset (max j J)
      (iInter_subset_of_subset (le_max_left _ _) Subset.rfl))).trans
      (hK (ns (max j J)) (hJ _ (le_max_right _ _)))
  have hmono : Monotone B := fun a b hab ω hω ↦
    mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hω k (hab.trans hk)
  have hsub : {ω | ∃ t ∈ s, ε < ‖Z i t ω - Y t ω‖} ≤ᵐ[μ] ⋃ j, B j := by
    filter_upwards [hlim] with ω hω ⟨t, ht, herr⟩
    have he : ∀ᶠ k in atTop, ε / 2 < ‖Z i t ω - X (ns k) t ω‖ :=
      ((tendsto_const_nhds.sub (hω t ht)).norm).eventually
        (lt_mem_nhds (by linarith [norm_nonneg (Z i t ω - Y t ω)] :
          ε / 2 < ‖Z i t ω - Y t ω‖))
    obtain ⟨j, hj⟩ := eventually_atTop.1 he
    exact mem_iUnion.mpr ⟨j, mem_iInter₂.mpr fun k hk ↦ ⟨t, ht, hj k hk⟩⟩
  exact (measure_mono_ae hsub).trans (by rw [hmono.measure_iUnion]; exact iSup_le hB)

omit [CompleteSpace E] in
/-- Extract a strictly increasing subsequence whose successive increments exceed `(1 / 2) ^ k`
on `s k` with outer measure at most `(1 / 2) ^ k`. -/
theorem exists_strictMono_cauchy_subseq {X : ℕ → α → Ω → E} (s : ℕ → Set α)
    (hs : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      μ {ω | ∃ t ∈ s k, (1 / 2 : ℝ) ^ k < ‖X n t ω - X m t ω‖} ≤ (1 / 2 : ℝ≥0∞) ^ k) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ k : ℕ,
      μ {ω | ∃ t ∈ s k, (1 / 2 : ℝ) ^ k < ‖X (ns (k + 1)) t ω - X (ns k) t ω‖} ≤
        (1 / 2 : ℝ≥0∞) ^ k := by
  choose N hN using hs
  obtain ⟨ns, hns, hnsN⟩ := Filter.extraction_forall_of_eventually'
    (P := fun k n ↦ N k ≤ n) fun k ↦ ⟨N k, fun _ h ↦ h⟩
  exact ⟨ns, hns, fun k ↦ hN k (ns (k + 1)) ((hnsN k).trans (hns.monotone k.le_succ))
    (ns k) (hnsN k)⟩

omit [CompleteSpace E] in
/-- Upgrade a Cauchy condition on `s` and a.e. uniform convergence of a subsequence on `s` to
uniform convergence in outer measure of the full sequence on `s`. -/
theorem tendsto_uniformlyInMeasure_of_cauchy_of_tendstoUniformlyOn
    {s : Set α} {X : ℕ → α → Ω → E} {Y : α → Ω → E} {ns : ℕ → ℕ}
    (hC : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        μ {ω | ∃ t ∈ s, ε < ‖X n t ω - X m t ω‖} ≤ δ)
    (hns : StrictMono ns)
    (hlim : ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun k t ↦ X (ns k) t ω) (fun t ↦ Y t ω) atTop s)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | ∃ t ∈ s, ε < ‖X n t ω - Y t ω‖}) atTop (𝓝 0) :=
  tendsto_uniformlyInMeasure_of_subseq_tendsto_ae
    (fun δ hδ ↦ let ⟨N, hN⟩ := hC (ε / 2) (half_pos hε) δ hδ
      eventually_atTop.2 ⟨N, fun n hn ↦ eventually_atTop.2 ⟨N, fun m hm ↦ hN n hn m hm⟩⟩)
    hns.tendsto_atTop (hlim.mono fun _ hω _ ht ↦ hω.tendsto_at ht)

/-- A sequence of random functions that is almost surely continuous on `s` and uniformly Cauchy in
outer measure on `s` has a limit function which is almost surely continuous on `s`: the entire
sequence converges uniformly in outer measure on `s`, and a strictly increasing subsequence
converges almost surely uniformly on `s`. Neither finiteness of the measure nor measurability of
the domain is required. -/
theorem exists_tendsto_uniformlyInMeasure_of_cauchy [TopologicalSpace α]
    {s : Set α} {X : ℕ → α → Ω → E}
    (hc : ∀ n, ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X n t ω) s)
    (hC : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        μ {ω | ∃ t ∈ s, ε < ‖X n t ω - X m t ω‖} ≤ δ) :
    ∃ Y : α → Ω → E,
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ μ {ω | ∃ t ∈ s, ε < ‖X n t ω - Y t ω‖}) atTop (𝓝 0)) ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ Y t ω) s ∧
          TendstoUniformlyOn (fun k t ↦ X (ns k) t ω) (fun t ↦ Y t ω) atTop s := by
  obtain ⟨ns, hns, hns_le⟩ := exists_strictMono_cauchy_subseq (μ := μ) (X := X) (fun _ ↦ s)
    fun k ↦ hC ((1 / 2 : ℝ) ^ k) (by positivity)
      ((1 / 2 : ℝ≥0∞) ^ k) (ENNReal.pow_pos (by norm_num) k)
  have htsum : (∑' k : ℕ, μ {ω | ∃ t ∈ s,
      (1 / 2 : ℝ) ^ k < ‖X (ns (k + 1)) t ω - X (ns k) t ω‖}) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric]; norm_num) (tsum_le_tsum hns_le)
  have hlim := ae_continuousOn_and_tendstoUniformlyOn_limUnder_of_summable
    (fun k ↦ hc (ns k)) summable_geometric_two htsum
  exact ⟨_, fun ε hε ↦ tendsto_uniformlyInMeasure_of_cauchy_of_tendstoUniformlyOn hC hns
    (hlim.mono fun _ hω ↦ hω.2) hε, ns, hns, hlim⟩

end TauCeti.MeasureTheory
