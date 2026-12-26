/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Measure limits of metric couplings

For a finite measure on the source and a target equipped with its Borel σ-algebra, metric
couplings whose glued Lévy–Prokhorov terms are eventually bounded by errors tending to zero, and
whose selection cross distances are eventually bounded by the same errors outside sets whose
source measure tends to zero, identify the measures on their two carriers through any
a.e.-measurable limit in measure of the selections. This supplies the measure half of
`TauCeti.areMeasuredIsometric_of_forall_exists_ghpCost_lt`.

## Main results

* `TauCeti.measure_map_eq_of_tendstoInMeasure`: for a finite source measure and a Borel target,
  couplings whose glued Lévy–Prokhorov terms are eventually bounded by errors tending to zero, and
  whose selection cross distances are eventually bounded by the same errors outside sets whose
  source measure tends to zero, make an a.e.-measurable limit in measure of selections push the
  source measure to the target measure. Finiteness of the target measure follows from the vanishing
  Lévy–Prokhorov edistance.

## Implementation notes

The proof selects one index at which all hypotheses hold and both errors are small, then uses a
single distance estimate outside a measurable hull of the exceptional sets for convergence in
measure and the selection bound. The hull's measure is added to each Lévy–Prokhorov bound. The
resulting equality at zero Lévy–Prokhorov edistance uses
`MeasureTheory.eq_of_levyProkhorovEDist_eq_zero`.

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

/-- For a metric coupling `f` whose glued Lévy–Prokhorov term and selection cross distances
off a measurable set `M` of measure less than `δ / 3` are below `ε < δ / 3`, and a map `e`
within `δ / 3` of the selection `g` off `M`, each of `μ.map e` and `ν` is bounded on a
measurable set `B` by the other on the `δ`-thickening of `B`, plus `δ`. -/
private theorem map_le_and_le_map_of_close_off
    {X : Type u} {Y : Type v} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f)
    {ε δ : ℝ≥0∞} (hε : ε < δ / 3)
    (hLP : letI := hf.pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < ε)
    {M : Set X} {g e : X → Y} (hg : ∀ x, x ∉ M → f x (g x) < ε) (he : AEMeasurable e μ)
    (hMmeas : MeasurableSet M) (hM : μ M < δ / 3)
    (hclose : ∀ x, x ∉ M → edist (e x) (g x) < δ / 3)
    {B : Set Y} (hδfin : δ < ∞) (hB : MeasurableSet B) :
    μ.map e B ≤ ν (thickening δ.toReal B) + δ ∧
      ν B ≤ μ.map e (thickening δ.toReal B) + δ := by
  have hest {x : X} (hx : x ∉ M) {y : Y} (hxy : f x y < ε) : edist y (e x) < δ := by
    calc
      edist y (e x) ≤ edist y (g x) + edist (e x) (g x) := edist_triangle_right _ _ _
      _ ≤ (f x y + f x (g x)) + edist (e x) (g x) :=
        add_le_add (hf.edist_right_le x y (g x)) le_rfl
      _ < δ / 3 + δ / 3 + δ / 3 :=
        ENNReal.add_lt_add (ENNReal.add_lt_add (hxy.trans hε) ((hg x hx).trans hε)) (hclose x hx)
      _ = δ := ENNReal.add_thirds δ
  have hεM : ε + μ M ≤ δ := by
    calc
      _ ≤ δ / 3 + δ / 3 := add_le_add hε.le hM.le
      _ ≤ δ / 3 + δ / 3 + δ / 3 := le_add_right le_rfl
      _ = δ := ENNReal.add_thirds δ
  have hsplit (S : Set X) : μ S ≤ μ (S \ M) + μ M := tsub_le_iff_right.1 le_measure_sdiff
  have hb := measure_le_of_levyProkhorovEDist_map_inl_inr_lt hf hLP
  constructor
  · obtain ⟨A, hAsub, hAmeas, hAeq⟩ := (he.nullMeasurable hB).exists_measurable_subset_ae_eq
    rw [Measure.map_apply_of_aemeasurable he hB, ← measure_congr hAeq]
    refine (hsplit A).trans ((add_le_add (hb.1 (A \ M)
      (hAmeas.diff hMmeas)) le_rfl).trans ?_)
    calc
      _ ≤ (ν (thickening δ.toReal B) + ε) + μ M := by
        gcongr
        intro y hy
        obtain ⟨x, ⟨hx, hxM⟩, hxy⟩ := hy
        rw [thickening_toReal_eq_setOf_exists_edist_lt hδfin.ne B]
        exact ⟨e x, hAsub hx, hest hxM hxy⟩
      _ ≤ _ := by rw [add_assoc]; exact add_le_add le_rfl hεM
  · refine (hb.2 B hB).trans ((add_le_add (hsplit _) le_rfl).trans ?_)
    calc
      _ ≤ (μ.map e (thickening δ.toReal B) + μ M) + ε := by
        gcongr
        refine (measure_mono fun x hx ↦ ?_).trans
          (Measure.le_map_apply he (thickening δ.toReal B))
        obtain ⟨⟨y, hy, hxy⟩, hxM⟩ := hx
        apply Set.mem_preimage.mpr
        rw [thickening_toReal_eq_setOf_exists_edist_lt hδfin.ne B]
        exact ⟨y, hy, by simpa only [edist_comm] using hest hxM hxy⟩
      _ ≤ _ := by rw [add_assoc, add_comm (μ M) ε]; exact add_le_add le_rfl hεM

/-- Couplings whose glued Lévy–Prokhorov terms are eventually bounded by errors tending to zero,
and whose selection cross distances are eventually bounded by the same errors outside sets whose
source measure tends to zero, give zero Lévy–Prokhorov distance between the pushforward measure
under an a.e.-measurable limit in measure of the selections and the target measure. -/
private theorem levyProkhorovEDist_map_eq_zero_of_tendstoInMeasure
    {X : Type u} {Y : Type v} {ι : Type w} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ε : ι → ℝ} {l : Filter ι} [l.NeBot]
    {f : ι → X → Y → ℝ≥0∞} (hf : ∀ i, IsMetricCoupling (f i))
    (hε : Tendsto ε l (𝓝 0))
    (hLP : ∀ᶠ i in l, letI := (hf i).pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < ENNReal.ofReal (ε i))
    {g : ι → X → Y}
    (hg : Tendsto (fun i ↦ μ {x | ENNReal.ofReal (ε i) ≤ f i x (g i x)}) l (𝓝 0))
    {e : X → Y} (he : AEMeasurable e μ) (hlim : TendstoInMeasure μ g l e) :
    levyProkhorovEDist (μ.map e) ν = 0 := by
  apply le_antisymm ?_ bot_le
  apply levyProkhorovEDist_le_of_forall _ _ 0
  intro δ B hδ hδfin hB
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
  have hε0 : Tendsto (fun i ↦ ENNReal.ofReal (ε i)) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hε
  have hsmall : ∀ᶠ i in l, ENNReal.ofReal (ε i) < δ / 3 :=
    hε0.eventually_lt_const hδ3
  have herrors : Tendsto (fun i ↦ μ {x | δ / 3 ≤ edist (g i x) (e x)} +
      μ {x | ENNReal.ofReal (ε i) ≤ f i x (g i x)}) l (𝓝 0) := by
    simpa only [add_zero] using (hlim (δ / 3) hδ3).add hg
  have hsmall' : ∀ᶠ i in l, μ {x | δ / 3 ≤ edist (g i x) (e x)} +
      μ {x | ENNReal.ofReal (ε i) ≤ f i x (g i x)} < δ / 3 :=
    herrors.eventually_lt_const hδ3
  obtain ⟨i, hiε, hi, hiLP⟩ := (hsmall.and (hsmall'.and hLP)).exists
  let E := {x | δ / 3 ≤ edist (g i x) (e x)}
  let N := {x | ENNReal.ofReal (ε i) ≤ f i x (g i x)}
  let M := toMeasurable μ (E ∪ N)
  have hM : μ M < δ / 3 := by
    calc
      μ M = μ (E ∪ N) := measure_toMeasurable (μ := μ) (E ∪ N)
      _ ≤ μ E + μ N := measure_union_le _ _
      _ < δ / 3 := hi
  have hig' : ∀ x, x ∉ M → f i x (g i x) < ENNReal.ofReal (ε i) := by
    intro x hx
    exact lt_of_not_ge fun hxi ↦ hx (subset_toMeasurable μ (E ∪ N) (Or.inr hxi))
  have hclose' : ∀ x, x ∉ M → edist (e x) (g i x) < δ / 3 := by
    intro x hx
    rw [edist_comm]
    exact lt_of_not_ge fun h ↦ hx (subset_toMeasurable μ (E ∪ N) (Or.inl h))
  exact map_le_and_le_map_of_close_off (M := M) (hf i) hiε hiLP hig' he
    (by simp [M]) hM hclose' hδfin hB

/-- For a finite source measure on a pseudoemetric space and a Borel pseudoemetric target,
couplings whose glued Lévy–Prokhorov terms are eventually bounded by errors tending to zero, and
whose selection cross distances are eventually bounded by the same errors outside sets whose
source measure tends to zero, make an a.e.-measurable limit in measure of selections push the
source measure to the target measure. -/
theorem measure_map_eq_of_tendstoInMeasure
    {X : Type u} {Y : Type v} {ι : Type w} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    {ε : ι → ℝ} {l : Filter ι} [l.NeBot]
    {f : ι → X → Y → ℝ≥0∞} (hf : ∀ i, IsMetricCoupling (f i))
    (hε : Tendsto ε l (𝓝 0))
    (hLP : ∀ᶠ i in l, letI := (hf i).pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < ENNReal.ofReal (ε i))
    {g : ι → X → Y}
    (hg : Tendsto (fun i ↦ μ {x | ENNReal.ofReal (ε i) ≤ f i x (g i x)}) l (𝓝 0))
    {e : X → Y} (he : AEMeasurable e μ) (hlim : TendstoInMeasure μ g l e) : μ.map e = ν := by
  have hzero := levyProkhorovEDist_map_eq_zero_of_tendstoInMeasure hf hε hLP hg he hlim
  exact MeasureTheory.eq_of_levyProkhorovEDist_eq_zero hzero

end TauCeti
