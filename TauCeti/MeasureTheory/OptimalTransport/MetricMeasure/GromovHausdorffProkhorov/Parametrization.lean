/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Distance
public import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Topology.EMetricSpace.Basic

/-!
# Gromov–Hausdorff–Prokhorov distance of spaces with a common parametrization

Let `p : S → X` and `q : S → Y` be two maps with a common source, whose induced distances
`dist (p s) (p t)` and `dist (q s) (q t)` differ by at most `2 * η`, and whose ranges are `r`-dense.
If `m` and `m'` are measures on `S` whose masses of each measurable set differ by at most `ε`, then
`m.map p` and `m'.map q` are at Gromov–Hausdorff–Prokhorov distance at most `r + η + max η ε`.

Taking `m' = m` and dense ranges, this compares two spaces coded by functions on one probability
space, such as the unit interval. Taking for `p` the identity, it compares a space with its image
under an approximate isometry. Taking for `S` a finite set of labels, it compares two finite nets
with weights, without assuming that distinct labels have distinct images.

## Main results

* `AEMeasurable.ghpCost_map_le`: the bound for the cost of one explicit metric coupling.
* `AEMeasurable.ghpEDist_map_le`: the resulting bound on the distance.
* `DenseRange.exists_ghpCost_map_map_le`: two parametrizations with dense ranges of one measure,
  coupled so that the images of each point of `S` are at distance exactly `η`. The distances of the
  two spaces may be infinite.
* `AEMeasurable.ghpEDist_map_le_of_denseRange`, `AEMeasurable.ghpDist_le_of_denseRange`: the
  resulting bounds on the extended and on the real distance.
* `AEMeasurable.ghpEDist_le_of_approx`: approximate isometries.
* `Measurable.ghpEDist_le_of_forall_edist_le`: two spaces whose points are, up to `r`, determined by
  labels in a common set.

## References

* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781; read in arXiv:0712.3688v2, Proposition 6, p. 39, for the bound by a
  correspondence and a coupling, and Proposition 7, p. 42, for measurable approximate isometries.
  Miermont takes the maximum of the Hausdorff and Prokhorov terms; here the cost is their sum.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace TauCeti

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]

/-- If the maps `p` and `q` move the measures `m` and `m'`, a measurable set of `X` has at most the
`m'.map q`-mass of its cross thickening plus `ε`, for any cross distance `f` less than `δ` at all
pairs `(p s, q s)`. -/
private theorem _root_.AEMeasurable.map_apply_le_map_add {m m' : Measure S} {p : S → X} {q : S → Y}
    (hp : AEMeasurable p m) (hq : AEMeasurable q m') {ε : ℝ≥0∞}
    (h : ∀ A, MeasurableSet A → m A ≤ m' A + ε) {f : X → Y → ℝ≥0∞} {δ : ℝ≥0∞}
    (hf : ∀ s, f (p s) (q s) < δ) {A : Set X} (hA : MeasurableSet A) :
    m.map p A ≤ m'.map q {y | ∃ x ∈ A, f x y < δ} + ε := by
  rw [Measure.map_apply_of_aemeasurable hp hA]
  calc m (p ⁻¹' A) ≤ m' (p ⁻¹' A) + ε :=
        measure_le_add_of_iSup_sub_le (iSup₂_le fun B hB ↦ tsub_le_iff_left.2 (h B hB)) _
    _ ≤ m' (q ⁻¹' {y | ∃ x ∈ A, f x y < δ}) + ε := by
        gcongr
        exact fun s hs ↦ ⟨p s, hs, hf s⟩
    _ ≤ m'.map q {y | ∃ x ∈ A, f x y < δ} + ε := by
        gcongr
        exact Measure.le_map_apply hq _

/-- **Two dense parametrizations, coupled along their source.** Let the a.e.-measurable maps `p` and
`q` from one measured space have dense ranges, and let the distances they induce on the source
differ by at most `2 * η`. Then some metric coupling of the two targets places `p s` at distance `η`
from `q s` for every `s`, and has cost at most `2 * η` for the two images of the measure. -/
theorem _root_.DenseRange.exists_ghpCost_map_map_le [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {p : S → X} {q : S → Y} (hpd : DenseRange p) (hqd : DenseRange q) {m : Measure S}
    (hp : AEMeasurable p m) (hq : AEMeasurable q m) {η : ℝ≥0∞}
    (hη : ∀ s t, edist (edist (p s) (p t)) (edist (q s) (q t)) ≤ 2 * η) :
    ∃ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f),
      (∀ s, f (p s) (q s) = η) ∧ ghpCost hf (m.map p) (m.map q) ≤ 2 * η := by
  have hf := isMetricCoupling_biInf_of_edist_edist_le (C := range fun s ↦ (p s, q s))
    (forall_mem_range.2 fun s ↦ forall_mem_range.2 (hη s))
  have hval (s : S) : ⨅ (c : X × Y) (_ : c ∈ range fun s ↦ (p s, q s)),
      edist (p s) c.1 + η + edist c.2 (q s) = η :=
    η.biInf_edist_add_add_edist_eq_of_mem (mem_range_self (f := fun s ↦ (p s, q s)) s)
  refine ⟨_, hf, hval, ?_⟩
  let _ := hf.pseudoEMetricSpace
  have hcross (s : S) : edist (Sum.inl (p s) : X ⊕ Y) (Sum.inr (q s)) ≤ η := by
    rw [hf.pseudoEMetricSpace_edist_inl_inr, hval]
  rw [ghpCost_def, two_mul,
    ← hpd.hausdorffEDist_range_comp hqd hf.isometry_inl.continuous hf.isometry_inr.continuous,
    measurable_inl.aemeasurable.map_map_of_aemeasurable hp,
    measurable_inr.aemeasurable.map_map_of_aemeasurable hq]
  refine add_le_add (hausdorffEDist_le_of_mem_edist
    (forall_mem_range.2 fun s ↦ ⟨_, mem_range_self s, hcross s⟩)
    (forall_mem_range.2 fun s ↦ ⟨_, mem_range_self s, (edist_comm _ _).trans_le (hcross s)⟩)) <|
    m.levyProkhorovEDist_map_le_of_edist_le (measurable_inl.comp_aemeasurable hp)
      (measurable_inr.comp_aemeasurable hq) (.of_forall hcross)

/-- **Dense parametrizations by one measured space.** If `p` and `q` have dense ranges and induced
distances differing by at most `2 * η`, the images of one measure under `p` and `q` are at distance
at most `2 * η`. The distances of the two targets may be infinite. -/
theorem _root_.AEMeasurable.ghpEDist_map_le_of_denseRange [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {m : Measure S} {p : S → X} {q : S → Y} (hp : AEMeasurable p m)
    (hq : AEMeasurable q m) (hpd : DenseRange p) (hqd : DenseRange q) {η : ℝ≥0∞}
    (hη : ∀ s t, edist (edist (p s) (p t)) (edist (q s) (q t)) ≤ 2 * η) :
    ghpEDist (m.map p) (m.map q) ≤ 2 * η := by
  obtain ⟨f, hf, -, hcost⟩ := hpd.exists_ghpCost_map_map_le hqd hp hq hη
  exact (ghpEDist_le_ghpCost hf _ _).trans hcost

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Two maps `p`, `q` with a common source, with `r`-dense ranges and induced distances differing
by at most `2 * η`, and two measures on the source whose masses of each measurable set differ by at
most `ε`, bound the cost of the explicit bounded-infimum metric coupling by `r + η + max η ε`. -/
theorem _root_.AEMeasurable.ghpCost_map_le {m m' : Measure S} {p : S → X} {q : S → Y}
    (hp : AEMeasurable p m) (hq : AEMeasurable q m') {η r ε : ℝ≥0∞}
    (hη : distortion (range fun s ↦ (p s, q s)) ≤ 2 * η)
    (hpr : ∀ x, infEDist x (range p) ≤ r) (hqr : ∀ y, infEDist y (range q) ≤ r)
    (h : ∀ A, MeasurableSet A → m A ≤ m' A + ε) (h' : ∀ A, MeasurableSet A → m' A ≤ m A + ε) :
    ghpCost (isMetricCoupling_biInf_of_distortion_le hη) (m.map p) (m'.map q) ≤
      r + η + max η ε := by
  rw [ghpCost_def]
  gcongr
  · refine hausdorffEDist_range_inl_inr_le_of_infEDist_le hη (fun x ↦ ?_) fun y ↦ ?_
    · simpa only [← range_comp, Function.comp_def] using hpr x
    · simpa only [← range_comp, Function.comp_def] using hqr y
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
  obtain ⟨hηδ, hεδ⟩ := max_lt_iff.1 hδ
  have hf (s : S) : ⨅ (c : X × Y) (_ : c ∈ range fun s ↦ (p s, q s)),
      edist (p s) c.1 + η + edist c.2 (q s) < δ :=
    (ENNReal.biInf_edist_add_add_edist_eq_of_mem η
      (mem_range_self (f := fun s ↦ (p s, q s)) s)).trans_lt hηδ
  refine levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling
    (isMetricCoupling_biInf_of_distortion_le hη) (fun A hA ↦ ?_) fun B hB ↦ ?_
  · exact (hp.map_apply_le_map_add hq h hf hA).trans (by gcongr)
  · exact (hq.map_apply_le_map_add hp h' (f := fun y x ↦ ⨅ (c : X × Y)
      (_ : c ∈ range fun s ↦ (p s, q s)), edist x c.1 + η + edist c.2 y) hf hB).trans (by gcongr)

/-- **Common parametrization.** Let `p` and `q` have a common source, `r`-dense ranges and induced
distances differing by at most `2 * η`. If the masses of each measurable set of the source under
`m` and `m'` differ by at most `ε`, then `m.map p` and `m'.map q` are at distance at most
`r + η + max η ε`. -/
theorem _root_.AEMeasurable.ghpEDist_map_le {m m' : Measure S} {p : S → X} {q : S → Y}
    (hp : AEMeasurable p m) (hq : AEMeasurable q m') {η r ε : ℝ≥0∞}
    (hη : ∀ s t, ENNReal.ofReal |dist (p s) (p t) - dist (q s) (q t)| ≤ 2 * η)
    (hpr : ∀ x, infEDist x (range p) ≤ r) (hqr : ∀ y, infEDist y (range q) ≤ r)
    (h : ∀ A, MeasurableSet A → m A ≤ m' A + ε) (h' : ∀ A, MeasurableSet A → m' A ≤ m A + ε) :
    ghpEDist (m.map p) (m'.map q) ≤ r + η + max η ε :=
  (ghpEDist_le_ghpCost _ _ _).trans
    (hp.ghpCost_map_le hq (distortion_range_prodMk_le_iff.2 hη) hpr hqr h h')

/-- **Dense parametrizations by one measured space**, for the real distance. Compactness of the
carriers and finiteness of the measure are not needed. -/
theorem _root_.AEMeasurable.ghpDist_le_of_denseRange [Nonempty S] {m : Measure S} {p : S → X}
    {q : S → Y} (hp : AEMeasurable p m) (hq : AEMeasurable q m) (hpd : DenseRange p)
    (hqd : DenseRange q) {η : ℝ} (hη : ∀ s t, |dist (p s) (p t) - dist (q s) (q t)| ≤ 2 * η) :
    ghpDist (m.map p) (m.map q) ≤ 2 * η := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have h0 : 0 ≤ 2 * η := (abs_nonneg _).trans (hη s s)
  have h2 : ENNReal.ofReal (2 * η) = 2 * ENNReal.ofReal η := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [ghpDist_def]
  refine ENNReal.toReal_le_of_le_ofReal h0 (h2 ▸ ?_)
  exact hp.ghpEDist_map_le_of_denseRange hq hpd hqd fun s t ↦ by
    rw [← ofReal_abs_dist_sub_dist_eq_edist_edist, ← h2]
    exact ENNReal.ofReal_le_ofReal (hη s t)

/-- **Approximate isometries.** If `f : X → Y` changes distances by at most `2 * δ`, has an
`r`-dense range, and pushes `μ` to within Lévy–Prokhorov edistance `ρ` of `ν`, then `μ` and `ν` are
at distance at most `2 * δ + r + ρ`. -/
theorem _root_.AEMeasurable.ghpEDist_le_of_approx [OpensMeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {f : X → Y} (hf : AEMeasurable f μ) {δ r ρ : ℝ≥0∞}
    (hδ : ∀ x x', ENNReal.ofReal |dist x x' - dist (f x) (f x')| ≤ 2 * δ)
    (hr : ∀ y, infEDist y (range f) ≤ r) (hρ : levyProkhorovEDist (μ.map f) ν ≤ ρ) :
    ghpEDist μ ν ≤ 2 * δ + r + ρ := by
  refine (ghpEDist_triangle μ (μ.map f) ν).trans
    (add_le_add ?_ ((ghpEDist_le_levyProkhorovEDist _ _).trans hρ))
  have h := AEMeasurable.ghpEDist_map_le (m := μ) (m' := μ) (p := id) (ε := 0) aemeasurable_id hf hδ
    (r := r) (fun x ↦ by simp [infEDist_zero_of_mem (mem_univ x)]) hr (by simp) (by simp)
  rw [Measure.map_id, max_eq_left zero_le] at h
  exact h.trans_eq (by ring)

/-- **Common labels.** Label the points of `X` and `Y` by measurable maps `a` and `b` into a common
set, and let the measurable maps `p` and `q` choose a point for each label, within `r` of every
point carrying it. If the chosen points have distances differing by at most `2 * η`, and the laws of
the labels give each measurable set masses differing by at most `ε`, then the two measures are at
distance at most `3 * r + η + max η ε`. -/
theorem _root_.Measurable.ghpEDist_le_of_forall_edist_le [OpensMeasurableSpace X]
    [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {a : X → S} {b : Y → S}
    {p : S → X} {q : S → Y} (ha : Measurable a) (hb : Measurable b) (hp : Measurable p)
    (hq : Measurable q) {η r ε : ℝ≥0∞} (hpa : ∀ x, edist x (p (a x)) ≤ r)
    (hqb : ∀ y, edist y (q (b y)) ≤ r)
    (hη : ∀ s t, ENNReal.ofReal |dist (p s) (p t) - dist (q s) (q t)| ≤ 2 * η)
    (h : ∀ A, MeasurableSet A → μ.map a A ≤ ν.map b A + ε)
    (h' : ∀ A, MeasurableSet A → ν.map b A ≤ μ.map a A + ε) :
    ghpEDist μ ν ≤ 3 * r + η + max η ε := by
  have hμ : ghpEDist μ ((μ.map a).map p) ≤ r := by
    rw [Measure.map_map hp ha]
    exact μ.ghpEDist_map_le_of_edist_le (hp.comp ha).aemeasurable (.of_forall hpa)
  have hν : ghpEDist ((ν.map b).map q) ν ≤ r := by
    rw [Measure.map_map hq hb, ghpEDist_comm]
    exact ν.ghpEDist_map_le_of_edist_le (hq.comp hb).aemeasurable (.of_forall hqb)
  have hpq : ghpEDist ((μ.map a).map p) ((ν.map b).map q) ≤ r + η + max η ε :=
    hp.aemeasurable.ghpEDist_map_le hq.aemeasurable hη
      (fun x ↦ (infEDist_le_edist_of_mem (mem_range_self _)).trans (hpa x))
      (fun y ↦ (infEDist_le_edist_of_mem (mem_range_self _)).trans (hqb y)) h h'
  calc ghpEDist μ ν ≤ ghpEDist μ ((μ.map a).map p) +
        (ghpEDist ((μ.map a).map p) ((ν.map b).map q) + ghpEDist ((ν.map b).map q) ν) :=
        (ghpEDist_triangle _ _ _).trans (by gcongr; exact ghpEDist_triangle _ _ _)
    _ ≤ r + ((r + η + max η ε) + r) := by gcongr
    _ = 3 * r + η + max η ε := by ring

end TauCeti
