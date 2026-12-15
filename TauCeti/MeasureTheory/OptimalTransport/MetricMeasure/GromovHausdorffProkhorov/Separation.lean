/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Cost
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.MeasuredIsometric
import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence.Limit
import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling

/-!
# Separation of the Gromov–Hausdorff–Prokhorov distance

Arbitrarily small Gromov–Hausdorff–Prokhorov coupling costs between compact metric spaces whose
open sets are measurable on the source and whose target is Borel give a measurable isometry of one
whole carrier onto the other pushing the source measure to the target measure. It suffices for the
source measure to be finite; the target measure is then finite as well. In particular, if the
infimum of `ghpCost` over metric couplings is zero, the spaces are measured-isometric. The converse
is not proved here.

## Main results

* `TauCeti.measure_map_eq_of_tendstoUniformly`: a measurable uniform limit of selections with
  small cross distances has the expected pushforward measure.
* `TauCeti.areMeasuredIsometric_of_forall_exists_ghpCost_lt`: the forward direction of separation.

## Implementation notes

The proof replaces Abraham–Delmas–Hoscheit's finite nets and discrete measures by the
strict-sublevel correspondences of metric couplings and their compact limit. The selections give
zero Lévy–Prokhorov distance between the two measures on the target, whose separation then gives
the measure identity.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, Lemma 4.3 and its proof, pp. 8–9, especially (13), p. 8.
-/

public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

universe u v w

namespace TauCeti

/-- Small cross distances and uniform convergence force zero Lévy–Prokhorov distance between
the pushed source measure and the target measure. -/
private theorem levyProkhorovEDist_map_eq_zero_of_tendstoUniformly
    {X : Type u} {Y : Type v} {ι : Type w} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ε : ι → ℝ} {l : Filter ι} [l.NeBot]
    {f : ι → X → Y → ℝ≥0∞} (hf : ∀ i, IsMetricCoupling (f i))
    (hε : Tendsto ε l (𝓝 0))
    (hLP : ∀ i, letI := (hf i).pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < ENNReal.ofReal (ε i))
    {g : ι → X → Y} (hg : ∀ i x, f i x (g i x) < ENNReal.ofReal (ε i))
    {e : X → Y} (he : Measurable e) (hlim : TendstoUniformly g e l) :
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
  · rw [Measure.map_apply he hB]
    exact (hb.1 _ (hB.preimage he)).trans (add_le_add (measure_mono fun y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := hy
      exact Metric.mem_thickening_iff.mpr ⟨e x, Set.mem_preimage.mp hx, hest hxy⟩) hiεδ)
  · rw [Measure.map_apply he isOpen_thickening.measurableSet]
    exact (hb.2 B hB).trans (add_le_add (measure_mono fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := hx
      apply Set.mem_preimage.mpr
      exact Metric.mem_thickening_iff.mpr ⟨y, hy, by simpa only [dist_comm] using hest hxy⟩)
      hiεδ)

/-- For finite measures on pseudo-metric spaces with Borel target, a measurable uniform limit of
selections whose cross distances and Lévy–Prokhorov errors tend to zero along a nontrivial filter
pushes the source measure to the target measure. -/
theorem measure_map_eq_of_tendstoUniformly
    {X : Type u} {Y : Type v} {ι : Type w} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε : ι → ℝ} {l : Filter ι} [l.NeBot]
    {f : ι → X → Y → ℝ≥0∞} (hf : ∀ i, IsMetricCoupling (f i))
    (hε : Tendsto ε l (𝓝 0))
    (hLP : ∀ i, letI := (hf i).pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < ENNReal.ofReal (ε i))
    {g : ι → X → Y} (hg : ∀ i x, f i x (g i x) < ENNReal.ofReal (ε i))
    {e : X → Y} (he : Measurable e) (hlim : TendstoUniformly g e l) : μ.map e = ν := by
  have hzero := levyProkhorovEDist_map_eq_zero_of_tendstoUniformly hf hε hLP hg he hlim
  have hclosed (F : Set Y) (hF : IsClosed F) : (μ.map e) F = ν F :=
    measure_eq_measure_of_levyProkhorovEDist_eq_zero_of_isClosed hzero hF
      ⟨1, zero_lt_one, measure_ne_top _ _⟩ ⟨1, zero_lt_one, measure_ne_top _ _⟩
  apply MeasureTheory.ext_of_generate_finite {s : Set Y | IsClosed s} ?_
    isPiSystem_isClosed (fun s hs ↦ hclosed s hs) (hclosed univ isClosed_univ)
  rw [BorelSpace.measurable_eq (α := Y), borel_eq_generateFrom_isClosed]

/-- The two terms of a cost inherit its strict upper bound. -/
private theorem ghpCost_terms_lt {X : Type u} {Y : Type v} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) {ε : ℝ≥0∞}
    (hcost : ghpCost hf μ ν < ε) :
    @hausdorffEDist (X ⊕ Y) hf.pseudoEMetricSpace (range Sum.inl) (range Sum.inr) < ε ∧
      letI := hf.pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < ε := by
  have hc := hcost
  rw [ghpCost_def] at hc
  exact ⟨(le_add_right le_rfl).trans_lt hc, (le_add_left le_rfl).trans_lt hc⟩

/-- A sequence of couplings with costs tending to zero gives a measured isometry. -/
private theorem exists_measurePreserving_isometryEquiv_of_cost_seq
    {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {f : ℕ → X → Y → ℝ≥0∞} (hf : ∀ n, IsMetricCoupling (f n))
    (hcost : ∀ n, ghpCost (hf n) μ ν < ENNReal.ofReal (ε n)) :
    ∃ e : X ≃ᵢ Y, MeasurePreserving e μ ν := by
  let C : ℕ → Set (X × Y) := fun n ↦ {p | f n p.1 p.2 < ENNReal.ofReal (ε n)}
  have hC (n : ℕ) : IsCorrespondence (C n) ∧ distortion (C n) ≤ 2 * ENNReal.ofReal (ε n) :=
    isCorrespondence_and_distortion_le_two_mul_of_hausdorffEDist_lt (hf n)
      (ghpCost_terms_lt (hf n) (hcost n)).1
  choose g hg using fun n x ↦ (isCorrespondence_iff.mp (hC n).1).1 x
  have hg' : ∀ n x, f n x (g n x) < ENNReal.ofReal (ε n) :=
    fun n x ↦ Set.mem_ofPred_eq.mp (hg n x)
  have htwo : Tendsto (fun n ↦ 2 * ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hε)
      (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞))
  have hD : Tendsto (fun n ↦ distortion (C n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htwo
      (fun _ ↦ zero_le) (fun n ↦ (hC n).2)
  obtain ⟨U, hU, e, hlim⟩ := exists_isometryEquiv_tendstoUniformly_of_tendsto_distortion
    (fun n ↦ (hC n).1) hg hD
  exact ⟨e, e.continuous.measurable, measure_map_eq_of_tendstoUniformly hf (hε.mono_left hU)
    (fun n ↦ (ghpCost_terms_lt (hf n) (hcost n)).2) hg' e.continuous.measurable hlim⟩

/-- Arbitrarily small Gromov–Hausdorff–Prokhorov coupling costs between compact metric spaces whose
open sets are measurable on the source and whose target is Borel, with a finite source measure,
give a measurable isometry of one whole carrier onto the other pushing the source measure to the
target measure. The hypothesis also forces the target measure to be finite. -/
theorem areMeasuredIsometric_of_forall_exists_ghpCost_lt
    {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ]
    (h : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f), ghpCost hf μ ν < ε) :
    AreMeasuredIsometric μ ν := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := by intro n; dsimp [ε]; positivity
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose f hf hcost using fun n ↦ h (ENNReal.ofReal (ε n)) (ENNReal.ofReal_pos.mpr (hεpos n))
  let _ : IsFiniteMeasure ν := by
    have hb := (measure_le_of_levyProkhorovEDist_map_inl_inr_lt (hf 0)
      (ghpCost_terms_lt (hf 0) (hcost 0)).2).2 univ MeasurableSet.univ
    have hb' : ν univ ≤ μ univ + 1 := hb.trans
      (add_le_add (measure_mono (subset_univ _)) (by simp [ε]))
    exact ⟨hb'.trans_lt (by finiteness)⟩
  exact areMeasuredIsometric_iff.mpr
    (exists_measurePreserving_isometryEquiv_of_cost_seq hε hf hcost)

end TauCeti
