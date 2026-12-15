/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov

/-!
# Measure limits of metric couplings

Metric couplings whose glued Lévy–Prokhorov terms and selection cross distances tend to zero along
a nontrivial filter identify the measures on their two carriers through any a.e.-measurable uniform
limit of the selections.

## Main results

* `TauCeti.measure_map_eq_of_tendstoUniformly`: for a finite source measure and a Borel target,
  couplings whose glued Lévy–Prokhorov terms and selection cross distances tend to zero along a
  nontrivial filter make an a.e.-measurable uniform limit of selections push the source measure to
  the target measure. Finiteness of the target measure follows from the coupling bounds.

## Implementation notes

The proof selects one index at which both errors are small and uses a single distance estimate for
the two Lévy–Prokhorov bounds. Its last step adapts the proof of Mathlib's
`MeasureTheory.LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure` to finite measures:
closed sets generate the Borel σ-algebra, and zero Lévy–Prokhorov edistance gives equality on them.
-/

public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

universe u v w

namespace TauCeti

/-- Couplings whose glued Lévy–Prokhorov terms and selection cross distances tend to zero along a
nontrivial filter give zero Lévy–Prokhorov distance between the pushforward measure under an
a.e.-measurable uniform limit of the selections and the target measure. -/
private theorem levyProkhorovEDist_map_eq_zero_of_tendstoUniformly
    {X : Type u} {Y : Type v} {ι : Type w} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y]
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
  have hδpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδfin.ne
  have hsmall : ∀ᶠ i in l, ε i < δ.toReal / 4 :=
    hε.eventually_lt_const (by positivity)
  have hclose : ∀ᶠ i in l, ∀ x, dist (g i x) (e x) < δ.toReal / 2 :=
    (Metric.tendstoUniformly_iff.mp hlim (δ.toReal / 2) (by positivity)).mono fun _ hn x ↦
      by simpa only [dist_comm] using hn x
  obtain ⟨i, hiε, hi⟩ := (hsmall.and hclose).exists
  have hest {x : X} {y : Y} (hxy : f i x y < ENNReal.ofReal (ε i)) :
      dist y (e x) < δ.toReal := by
    have hεi : 0 < ε i := ENNReal.ofReal_pos.mp (bot_le.trans_lt hxy)
    have hyg : dist y (g i x) < ε i + ε i := by
      apply edist_lt_ofReal.mp
      calc
        edist y (g i x) ≤ f i x y + f i x (g i x) := (hf i).edist_right_le x y (g i x)
        _ < ENNReal.ofReal (ε i) + ENNReal.ofReal (ε i) := ENNReal.add_lt_add hxy (hg i x)
        _ = ENNReal.ofReal (ε i + ε i) := (ENNReal.ofReal_add hεi.le hεi.le).symm
    calc
      dist y (e x) ≤ dist y (g i x) + dist (g i x) (e x) := dist_triangle _ _ _
      _ < (ε i + ε i) + δ.toReal / 2 := add_lt_add hyg (hi x)
      _ < δ.toReal := by linarith
  have hiεδ : ENNReal.ofReal (ε i) ≤ δ := by
    rw [← ENNReal.ofReal_toReal hδfin.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hb := measure_le_of_levyProkhorovEDist_map_inl_inr_lt (hf i) (hLP i)
  constructor
  · obtain ⟨A, hAsub, hAmeas, hAeq⟩ := (he.nullMeasurable hB).exists_measurable_subset_ae_eq
    rw [Measure.map_apply_of_aemeasurable he hB, ← measure_congr hAeq]
    exact (hb.1 A hAmeas).trans (add_le_add (measure_mono fun y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := hy
      exact Metric.mem_thickening_iff.mpr ⟨e x, hAsub hx, hest hxy⟩) hiεδ)
  · exact (hb.2 B hB).trans (add_le_add ((measure_mono fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := hx
      exact Metric.mem_thickening_iff.mpr ⟨y, hy, by simpa only [dist_comm] using hest hxy⟩).trans
      (Measure.le_map_apply he (thickening δ.toReal B))) hiεδ)

/-- For a finite source measure on a pseudoemetric space and a Borel pseudo-metric target,
couplings whose glued Lévy–Prokhorov terms and selection cross distances tend to zero along a
nontrivial filter make an a.e.-measurable uniform limit of selections push the source measure to
the target measure. -/
theorem measure_map_eq_of_tendstoUniformly
    {X : Type u} {Y : Type v} {ι : Type w} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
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
