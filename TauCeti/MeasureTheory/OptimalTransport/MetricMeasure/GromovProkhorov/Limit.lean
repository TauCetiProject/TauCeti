/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov

/-!
# Measure limits of metric couplings

For a finite measure on the source and a target equipped with its Borel σ-algebra, metric
couplings whose glued Lévy–Prokhorov terms and selection cross distances tend to zero uniformly in
the source point along a nontrivial filter identify the measures on their two carriers through any
a.e.-measurable uniform limit of the selections. This supplies the measure half of
`TauCeti.areMeasuredIsometric_of_forall_exists_ghpCost_lt`.

## Main results

* `TauCeti.measure_map_eq_of_tendstoUniformly`: for a finite source measure and a Borel target,
  couplings whose glued Lévy–Prokhorov terms and selection cross distances tend to zero uniformly
  in the source point along a nontrivial filter make an a.e.-measurable uniform limit of
  selections push the source measure to the target measure. Finiteness of the target measure
  follows from the coupling bounds.

## Implementation notes

The proof selects one index at which both errors are small and uses a single distance estimate for
the two Lévy–Prokhorov bounds. Its last step adapts the proof of Mathlib's
`MeasureTheory.LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure` to finite measures:
closed sets generate the Borel σ-algebra, and zero Lévy–Prokhorov edistance gives equality on them.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, proof of Lemma 4.3, p. 9, for the Prokhorov estimate along the limit
  map. Here the selections replace their discrete measures.
-/

public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

universe u v w

namespace TauCeti

/-- Couplings whose glued Lévy–Prokhorov terms and selection cross distances tend to zero uniformly
in the source point along a nontrivial filter give zero Lévy–Prokhorov distance between the
pushforward measure under an a.e.-measurable uniform limit of the selections and the target
measure. -/
private theorem levyProkhorovEDist_map_eq_zero_of_tendstoUniformly
    {X : Type u} {Y : Type v} {ι : Type w} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ε : ι → ℝ} {l : Filter ι} [l.NeBot]
    {f : ι → X → Y → ℝ≥0∞} (hf : ∀ i, IsMetricCoupling (f i))
    (hε : Tendsto ε l (𝓝 0))
    (hLP : ∀ i, letI := (hf i).pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < ENNReal.ofReal (ε i))
    {g : ι → X → Y} (hg : ∀ i x, f i x (g i x) < ENNReal.ofReal (ε i))
    {e : X → Y} (he : AEMeasurable e μ) (hlim : TendstoUniformly g e l) :
    levyProkhorovEDist (μ.map e) ν = 0 := by
  apply le_antisymm ?_ bot_le
  apply levyProkhorovEDist_le_of_forall _ _ 0
  intro δ B hδ hδfin hB
  have hε0 : Tendsto (fun i ↦ ENNReal.ofReal (ε i)) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hε
  have hsmall : ∀ᶠ i in l, ENNReal.ofReal (ε i) < δ / 3 :=
    hε0.eventually_lt_const (ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top)
  have hclose : ∀ᶠ i in l, ∀ x, edist (e x) (g i x) < δ / 3 :=
    EMetric.tendstoUniformly_iff.mp hlim (δ / 3) (ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top)
  obtain ⟨i, hiε, hi⟩ := (hsmall.and hclose).exists
  have hest {x : X} {y : Y} (hxy : f i x y < ENNReal.ofReal (ε i)) :
      edist y (e x) < δ := by
    calc
      edist y (e x) ≤ edist y (g i x) + edist (e x) (g i x) := edist_triangle_right _ _ _
      _ ≤ (f i x y + f i x (g i x)) + edist (e x) (g i x) :=
        add_le_add ((hf i).edist_right_le x y (g i x)) le_rfl
      _ < δ / 3 + δ / 3 + δ / 3 :=
        ENNReal.add_lt_add (ENNReal.add_lt_add (hxy.trans hiε) ((hg i x).trans hiε)) (hi x)
      _ = δ := ENNReal.add_thirds δ
  have hiεδ : ENNReal.ofReal (ε i) ≤ δ := by
    calc
      _ ≤ δ / 3 + δ / 3 + δ / 3 := hiε.le.trans (le_add_right (le_add_right le_rfl))
      _ = δ := ENNReal.add_thirds δ
  have hb := measure_le_of_levyProkhorovEDist_map_inl_inr_lt (hf i) (hLP i)
  constructor
  · obtain ⟨A, hAsub, hAmeas, hAeq⟩ := (he.nullMeasurable hB).exists_measurable_subset_ae_eq
    rw [Measure.map_apply_of_aemeasurable he hB, ← measure_congr hAeq]
    exact (hb.1 A hAmeas).trans (add_le_add (measure_mono fun y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := hy
      rw [thickening_toReal_eq_setOf_exists_edist_lt hδfin.ne B]
      exact ⟨e x, hAsub hx, hest hxy⟩) hiεδ)
  · exact (hb.2 B hB).trans (add_le_add ((measure_mono fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := hx
      apply Set.mem_preimage.mpr
      rw [thickening_toReal_eq_setOf_exists_edist_lt hδfin.ne B]
      exact ⟨y, hy, by simpa only [edist_comm] using hest hxy⟩).trans
      (Measure.le_map_apply he (thickening δ.toReal B))) hiεδ)

/-- For a finite source measure on a pseudoemetric space and a Borel pseudoemetric target,
couplings whose glued Lévy–Prokhorov terms and selection cross distances tend to zero uniformly
in the source point along a nontrivial filter make an a.e.-measurable uniform limit of
selections push the source measure to the target measure. -/
theorem measure_map_eq_of_tendstoUniformly
    {X : Type u} {Y : Type v} {ι : Type w} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    {ε : ι → ℝ} {l : Filter ι} [l.NeBot]
    {f : ι → X → Y → ℝ≥0∞} (hf : ∀ i, IsMetricCoupling (f i))
    (hε : Tendsto ε l (𝓝 0))
    (hLP : ∀ i, letI := (hf i).pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < ENNReal.ofReal (ε i))
    {g : ι → X → Y} (hg : ∀ i x, f i x (g i x) < ENNReal.ofReal (ε i))
    {e : X → Y} (he : AEMeasurable e μ) (hlim : TendstoUniformly g e l) : μ.map e = ν := by
  have : IsFiniteMeasure ν := by
    obtain ⟨i⟩ := l.nonempty_of_neBot
    have hb := (measure_le_of_levyProkhorovEDist_map_inl_inr_lt (hf i) (hLP i)).2
      univ MeasurableSet.univ
    have hb' : ν univ ≤ μ univ + ENNReal.ofReal (ε i) :=
      hb.trans (add_le_add (measure_mono (subset_univ _)) le_rfl)
    exact ⟨hb'.trans_lt (by finiteness)⟩
  have hzero := levyProkhorovEDist_map_eq_zero_of_tendstoUniformly hf hε hLP hg he hlim
  have hclosed (F : Set Y) (hF : IsClosed F) : (μ.map e) F = ν F :=
    measure_eq_measure_of_levyProkhorovEDist_eq_zero_of_isClosed hzero hF
      ⟨1, zero_lt_one, measure_ne_top _ _⟩ ⟨1, zero_lt_one, measure_ne_top _ _⟩
  apply MeasureTheory.ext_of_generate_finite {s : Set Y | IsClosed s} ?_
    isPiSystem_isClosed (fun s hs ↦ hclosed s hs) (hclosed univ isClosed_univ)
  rw [BorelSpace.measurable_eq (α := Y), borel_eq_generateFrom_isClosed]

end TauCeti
