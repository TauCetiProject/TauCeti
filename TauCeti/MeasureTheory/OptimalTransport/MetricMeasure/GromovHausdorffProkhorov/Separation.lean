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

Arbitrarily small Gromov–Hausdorff–Prokhorov coupling costs between compact metric spaces with
finite measures give an isometry of one whole carrier onto the other which is measurable and pushes
the first measure to the second. This is the coupling-level prerequisite for separation of the
distance defined as the infimum of these costs.

## Main results

* `TauCeti.areMeasuredIsometric_of_forall_exists_ghpCost_lt`: the hard direction of separation,
  before taking the infimum over metric couplings.

## Implementation notes

The proof replaces Abraham–Delmas–Hoscheit's finite nets and discrete measures by the
strict-sublevel correspondences of metric couplings, their compact limit, and comparisons on
closed sets. The uniform limit of selections is used to control the Lévy–Prokhorov thickenings.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, Lemma 4.3 and its proof, pp. 8–9, especially (13), p. 8.
-/

public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

universe u v

namespace TauCeti

/-- A real-radius closed-thickening estimate passes to the closed set. This helper is private
because its `ofReal r` additive error is the bookkeeping shape produced by the coupling argument
below, rather than an additional public measure-theoretic interface. -/
private theorem le_of_forall_pos_le_cthickening_add_ofReal
    {Z : Type u} {Y : Type v} [MeasurableSpace Z] [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (ρ : Measure Z) (ρ' : Measure Y) [IsFiniteMeasure ρ']
    {A : Set Z} {F : Set Y} (hF : IsClosed F)
    (h : ∀ r > (0 : ℝ), ρ A ≤ ρ' (cthickening r F) + ENNReal.ofReal r) : ρ A ≤ ρ' F := by
  have hfin : ∃ R > (0 : ℝ), ρ' (cthickening R F) ≠ ∞ :=
    ⟨1, zero_lt_one, measure_ne_top _ _⟩
  have ht : Tendsto (fun r : ℝ ↦ ρ' (cthickening r F) + ENNReal.ofReal r)
      (𝓝[>] 0) (𝓝 (ρ' F)) := by
    simpa using ((tendsto_measure_cthickening_of_isClosed hfin hF).mono_left
      nhdsWithin_le_nhds).add
        (ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
  apply ge_of_tendsto (b := ρ A) ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact h r hr

/-- Choose an index at which both coupling error and uniform error are small. -/
private theorem exists_small_errors {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) {g : ℕ → X → Y} {e : X ≃ᵢ Y}
    (hlim : TendstoUniformly g e (U : Filter ℕ)) {r : ℝ} (hr : 0 < r) :
    ∃ n, ε n < r / 4 ∧ ∀ x, dist (g n x) (e x) < r / 2 := by
  have hsmall : ∀ᶠ n in (U : Filter ℕ), ε n < r / 4 :=
    hU (hε.eventually_lt_const (by positivity))
  have hclose : ∀ᶠ n in (U : Filter ℕ), ∀ x, dist (g n x) (e x) < r / 2 :=
    (Metric.tendstoUniformly_iff.mp hlim (r / 2) (by positivity)).mono fun _ hn x ↦
      by simpa only [dist_comm] using hn x
  exact (hsmall.and hclose).frequently.exists

/-- Two small cross-distances bound the within-target distance. -/
private theorem dist_lt_add_of_cross_lt {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y → ℝ≥0∞}
    (hf : IsMetricCoupling f) {x : X} {y z : Y} {ε : ℝ} (hε : 0 ≤ ε)
    (hxy : f x y < ENNReal.ofReal ε) (hxz : f x z < ENNReal.ofReal ε) :
    dist y z < ε + ε := by
  apply edist_lt_ofReal.mp
  calc
    edist y z ≤ f x y + f x z := hf.edist_right_le x y z
    _ < ENNReal.ofReal ε + ENNReal.ofReal ε := ENNReal.add_lt_add hxy hxz
    _ = ENNReal.ofReal (ε + ε) := (ENNReal.ofReal_add hε hε).symm

/-- The first closed-set Lévy–Prokhorov inequality. -/
private theorem map_apply_closed_le_of_tendstoUniformly
    {X : Type u} {Y : Type v} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure ν] {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {f : ℕ → X → Y → ℝ≥0∞} {hf : ∀ n, IsMetricCoupling (f n)}
    (hLP : ∀ n, letI := (hf n).pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < ENNReal.ofReal (ε n))
    {g : ℕ → X → Y} (hg : ∀ n x, f n x (g n x) < ENNReal.ofReal (ε n))
    {e : X ≃ᵢ Y} (hlim : TendstoUniformly g e (U : Filter ℕ))
    (F : Set Y) (hF : IsClosed F) : (μ.map e) F ≤ ν F := by
  have hpre : MeasurableSet (e ⁻¹' F) := hF.measurableSet.preimage e.continuous.measurable
  rw [Measure.map_apply e.continuous.measurable hF.measurableSet]
  apply le_of_forall_pos_le_cthickening_add_ofReal _ _ hF
  intro r hr
  obtain ⟨n, hnε, hn⟩ := exists_small_errors hε hU hlim hr
  have hb := (measure_le_of_levyProkhorovEDist_map_inl_inr_lt (hf n) (hLP n)).1 _ hpre
  refine hb.trans (add_le_add (measure_mono ?_)
    (ENNReal.ofReal_le_ofReal (by linarith)))
  rintro y ⟨x, hx, hxy⟩
  have hyg : dist y (g n x) < ε n + ε n :=
    dist_lt_add_of_cross_lt (hf n) (hεpos n).le hxy (hg n x)
  refine Metric.mem_cthickening_of_dist_le y (e x) r F hx ?_
  calc
    dist y (e x) ≤ dist y (g n x) + dist (g n x) (e x) := dist_triangle _ _ _
    _ ≤ (ε n + ε n) + r / 2 := add_le_add hyg.le (hn x).le
    _ ≤ r := by linarith

/-- The mirrored closed-set Lévy–Prokhorov inequality. -/
private theorem closed_le_map_apply_of_tendstoUniformly
    {X : Type u} {Y : Type v} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {f : ℕ → X → Y → ℝ≥0∞} {hf : ∀ n, IsMetricCoupling (f n)}
    (hLP : ∀ n, letI := (hf n).pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < ENNReal.ofReal (ε n))
    {g : ℕ → X → Y} (hg : ∀ n x, f n x (g n x) < ENNReal.ofReal (ε n))
    {e : X ≃ᵢ Y} (hlim : TendstoUniformly g e (U : Filter ℕ))
    (F : Set Y) (hF : IsClosed F) : ν F ≤ (μ.map e) F := by
  apply le_of_forall_pos_le_cthickening_add_ofReal _ _ hF
  intro r hr
  obtain ⟨n, hnε, hn⟩ := exists_small_errors hε hU hlim hr
  have hb := (measure_le_of_levyProkhorovEDist_map_inl_inr_lt (hf n) (hLP n)).2 _
    hF.measurableSet
  rw [Measure.map_apply e.continuous.measurable isClosed_cthickening.measurableSet]
  refine hb.trans (add_le_add (measure_mono ?_)
    (ENNReal.ofReal_le_ofReal (by linarith)))
  rintro x ⟨y, hy, hxy⟩
  have hyg : dist y (g n x) < ε n + ε n :=
    dist_lt_add_of_cross_lt (hf n) (hεpos n).le hxy (hg n x)
  refine Metric.mem_cthickening_of_dist_le (e x) y r F hy ?_
  rw [dist_comm]
  calc
    dist y (e x) ≤ dist y (g n x) + dist (g n x) (e x) := dist_triangle _ _ _
    _ ≤ (ε n + ε n) + r / 2 := add_le_add hyg.le (hn x).le
    _ ≤ r := by linarith

/-- A sequence of couplings with costs tending to zero gives a measured isometry. -/
private theorem exists_measurePreserving_isometryEquiv_of_cost_seq
    {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) {f : ℕ → X → Y → ℝ≥0∞}
    {hf : ∀ n, IsMetricCoupling (f n)}
    (hcost : ∀ n, ghpCost (hf n) μ ν < ENNReal.ofReal (ε n)) :
    ∃ e : X ≃ᵢ Y, MeasurePreserving e μ ν := by
  have hterms (n : ℕ) :
      @hausdorffEDist (X ⊕ Y) (hf n).pseudoEMetricSpace (range Sum.inl) (range Sum.inr) <
          ENNReal.ofReal (ε n) ∧
        letI := (hf n).pseudoEMetricSpace
        levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < ENNReal.ofReal (ε n) := by
    have hc := hcost n
    rw [ghpCost_def] at hc
    exact ⟨(le_add_right le_rfl).trans_lt hc, (le_add_left le_rfl).trans_lt hc⟩
  let C : ℕ → Set (X × Y) := fun n ↦ {p | f n p.1 p.2 < ENNReal.ofReal (ε n)}
  have hC (n : ℕ) : IsCorrespondence (C n) ∧ distortion (C n) ≤ 2 * ENNReal.ofReal (ε n) := by
    exact isCorrespondence_and_distortion_le_two_mul_of_hausdorffEDist_lt (hf n) (hterms n).1
  choose g hg using fun n x ↦ (isCorrespondence_iff.mp (hC n).1).1 x
  have hg' : ∀ n x, f n x (g n x) < ENNReal.ofReal (ε n) := fun n x ↦ hg n x
  have htwo : Tendsto (fun n ↦ 2 * ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hε)
      (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞))
  have hD : Tendsto (fun n ↦ distortion (C n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htwo
      (fun _ ↦ zero_le) (fun n ↦ (hC n).2)
  obtain ⟨U, hU, e, hlim⟩ := exists_isometryEquiv_tendstoUniformly_of_tendsto_distortion
    (fun n ↦ (hC n).1) hg hD
  have hclosed (F : Set Y) (hF : IsClosed F) : (μ.map e) F = ν F :=
    le_antisymm
      (map_apply_closed_le_of_tendstoUniformly hεpos hε hU (fun n ↦ (hterms n).2) hg' hlim F hF)
      (closed_le_map_apply_of_tendstoUniformly hεpos hε hU (fun n ↦ (hterms n).2) hg' hlim F hF)
  refine ⟨e, e.continuous.measurable, ?_⟩
  apply MeasureTheory.ext_of_generate_finite {s : Set Y | IsClosed s} ?_
    isPiSystem_isClosed (fun s hs ↦ hclosed s hs) (hclosed univ isClosed_univ)
  rw [BorelSpace.measurable_eq (α := Y), borel_eq_generateFrom_isClosed]

/-- Arbitrarily small Gromov–Hausdorff–Prokhorov coupling costs between compact metric spaces
with finite measures give an isometry of one whole carrier onto the other which is measurable and
pushes the first measure to the second. -/
theorem areMeasuredIsometric_of_forall_exists_ghpCost_lt
    {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f), ghpCost hf μ ν < ε) :
    AreMeasuredIsometric μ ν := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := by intro n; dsimp [ε]; positivity
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose f hf hcost using fun n ↦ h (ENNReal.ofReal (ε n)) (ENNReal.ofReal_pos.mpr (hεpos n))
  exact areMeasuredIsometric_iff.mpr
    (exists_measurePreserving_isometryEquiv_of_cost_seq hεpos hε hcost)

end TauCeti
