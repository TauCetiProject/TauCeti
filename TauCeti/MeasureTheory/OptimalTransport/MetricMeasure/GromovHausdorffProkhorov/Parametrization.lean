/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Distance
public import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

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

* `TauCeti.ghpCost_map_le`: the bound for the cost of one explicit metric coupling.
* `TauCeti.ghpEDist_map_le`: the resulting bound on the distance.
* `TauCeti.ghpEDist_map_le_of_denseRange`, `TauCeti.ghpDist_le_of_denseRange`: two parametrizations
  with dense ranges of one measure.
* `TauCeti.ghpEDist_le_of_approx`: approximate isometries.
* `TauCeti.ghpEDist_le_of_forall_edist_le`: two spaces whose points are, up to `r`, determined by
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
private theorem map_apply_le_map_add {m m' : Measure S} {p : S → X} {q : S → Y}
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

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Two maps `p`, `q` with a common source, with `r`-dense ranges and induced distances differing
by at most `2 * η`, and two measures on the source whose masses of each measurable set differ by at
most `ε`, bound the cost of the explicit bounded-infimum metric coupling by `r + η + max η ε`. -/
theorem ghpCost_map_le {m m' : Measure S} {p : S → X} {q : S → Y} (hp : AEMeasurable p m)
    (hq : AEMeasurable q m') {η r ε : ℝ≥0∞}
    (hη : distortion (range fun s ↦ (p s, q s)) ≤ 2 * η)
    (hpr : ∀ x, infEDist x (range p) ≤ r) (hqr : ∀ y, infEDist y (range q) ≤ r)
    (h : ∀ A, MeasurableSet A → m A ≤ m' A + ε) (h' : ∀ A, MeasurableSet A → m' A ≤ m A + ε) :
    ghpCost (isMetricCoupling_biInf_of_distortion_le hη) (m.map p) (m'.map q) ≤
      r + η + max η ε := by
  rw [ghpCost_def]
  gcongr
  · refine hausdorffEDist_le_of_infEDist_le hη (fun x ↦ ?_) fun y ↦ ?_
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
  · exact (map_apply_le_map_add hp hq h hf hA).trans (by gcongr)
  · exact (map_apply_le_map_add hq hp h' (f := fun y x ↦ ⨅ (c : X × Y)
      (_ : c ∈ range fun s ↦ (p s, q s)), edist x c.1 + η + edist c.2 y) hf hB).trans (by gcongr)

/-- **Common parametrization.** Let `p` and `q` have a common source, `r`-dense ranges and induced
distances differing by at most `2 * η`. If the masses of each measurable set of the source under
`m` and `m'` differ by at most `ε`, then `m.map p` and `m'.map q` are at distance at most
`r + η + max η ε`. -/
theorem ghpEDist_map_le {m m' : Measure S} {p : S → X} {q : S → Y} (hp : AEMeasurable p m)
    (hq : AEMeasurable q m') {η r ε : ℝ≥0∞}
    (hη : ∀ s t, ENNReal.ofReal |dist (p s) (p t) - dist (q s) (q t)| ≤ 2 * η)
    (hpr : ∀ x, infEDist x (range p) ≤ r) (hqr : ∀ y, infEDist y (range q) ≤ r)
    (h : ∀ A, MeasurableSet A → m A ≤ m' A + ε) (h' : ∀ A, MeasurableSet A → m' A ≤ m A + ε) :
    ghpEDist (m.map p) (m'.map q) ≤ r + η + max η ε :=
  (ghpEDist_le_ghpCost _ _ _).trans
    (ghpCost_map_le hp hq (distortion_range_prodMk_le_iff.2 hη) hpr hqr h h')

/-- **Dense parametrizations by one measured space.** If `p` and `q` have dense ranges and induced
distances differing by at most `2 * η`, the images of one measure under `p` and `q` are at distance
at most `2 * η`. -/
theorem ghpEDist_map_le_of_denseRange {m : Measure S} {p : S → X} {q : S → Y}
    (hp : AEMeasurable p m) (hq : AEMeasurable q m) (hpd : DenseRange p) (hqd : DenseRange q)
    {η : ℝ≥0∞} (hη : ∀ s t, ENNReal.ofReal |dist (p s) (p t) - dist (q s) (q t)| ≤ 2 * η) :
    ghpEDist (m.map p) (m.map q) ≤ 2 * η := by
  refine (ghpEDist_map_le hp hq hη (r := 0) (ε := 0)
    (fun x ↦ (mem_closure_iff_infEDist_zero.1 (hpd x)).le)
    (fun y ↦ (mem_closure_iff_infEDist_zero.1 (hqd y)).le) (by simp) (by simp)).trans_eq ?_
  rw [zero_add, max_eq_left zero_le, two_mul]

/-- **Dense parametrizations by one measured space**, for the real distance. Compactness of the
carriers and finiteness of the measure are not needed. -/
theorem ghpDist_le_of_denseRange [Nonempty S] {m : Measure S} {p : S → X} {q : S → Y}
    (hp : AEMeasurable p m) (hq : AEMeasurable q m) (hpd : DenseRange p) (hqd : DenseRange q)
    {η : ℝ} (hη : ∀ s t, |dist (p s) (p t) - dist (q s) (q t)| ≤ 2 * η) :
    ghpDist (m.map p) (m.map q) ≤ 2 * η := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have h0 : 0 ≤ 2 * η := (abs_nonneg _).trans (hη s s)
  have h2 : ENNReal.ofReal (2 * η) = 2 * ENNReal.ofReal η := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [ghpDist_def]
  refine ENNReal.toReal_le_of_le_ofReal h0 (h2 ▸ ?_)
  exact ghpEDist_map_le_of_denseRange hp hq hpd hqd fun s t ↦
    h2 ▸ ENNReal.ofReal_le_ofReal (hη s t)

/-- **Approximate isometries.** If `f : X → Y` changes distances by at most `2 * δ`, has an
`r`-dense range, and pushes `μ` to within Lévy–Prokhorov edistance `ρ` of `ν`, then `μ` and `ν` are
at distance at most `2 * δ + r + ρ`. -/
theorem ghpEDist_le_of_approx [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : AEMeasurable f μ) {δ r ρ : ℝ≥0∞}
    (hδ : ∀ x x', ENNReal.ofReal |dist x x' - dist (f x) (f x')| ≤ 2 * δ)
    (hr : ∀ y, infEDist y (range f) ≤ r) (hρ : levyProkhorovEDist (μ.map f) ν ≤ ρ) :
    ghpEDist μ ν ≤ 2 * δ + r + ρ := by
  refine (ghpEDist_triangle μ (μ.map f) ν).trans
    (add_le_add ?_ ((ghpEDist_le_levyProkhorovEDist _ _).trans hρ))
  have h := ghpEDist_map_le (m := μ) (m' := μ) (p := id) (ε := 0) aemeasurable_id hf hδ (r := r)
    (fun x ↦ by simp [infEDist_zero_of_mem (mem_univ x)]) hr (by simp) (by simp)
  rw [Measure.map_id, max_eq_left zero_le] at h
  exact h.trans_eq (by ring)

/-- A measure is at distance at most `r` from its image under a measurable map that moves every
point by at most `r`. -/
private theorem ghpEDist_map_le_of_edist_le (μ : Measure X) {g : X → X}
    (hg : Measurable g) {r : ℝ≥0∞} (h : ∀ x, edist x (g x) ≤ r) : ghpEDist μ (μ.map g) ≤ r := by
  refine (ghpEDist_le_levyProkhorovEDist _ _).trans ?_
  simpa only [Measure.map_id] using Measure.levyProkhorovEDist_map_le_of_edist_le μ
    aemeasurable_id hg.aemeasurable (.of_forall h)

/-- **Common labels.** Label the points of `X` and `Y` by measurable maps `a` and `b` into a common
set, and let the measurable maps `p` and `q` choose a point for each label, within `r` of every
point carrying it. If the chosen points have distances differing by at most `2 * η`, and the laws of
the labels give each measurable set masses differing by at most `ε`, then the two measures are at
distance at most `3 * r + η + max η ε`. -/
theorem ghpEDist_le_of_forall_edist_le [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {a : X → S} {b : Y → S} {p : S → X} {q : S → Y}
    (ha : Measurable a) (hb : Measurable b) (hp : Measurable p) (hq : Measurable q)
    {η r ε : ℝ≥0∞} (hpa : ∀ x, edist x (p (a x)) ≤ r) (hqb : ∀ y, edist y (q (b y)) ≤ r)
    (hη : ∀ s t, ENNReal.ofReal |dist (p s) (p t) - dist (q s) (q t)| ≤ 2 * η)
    (h : ∀ A, MeasurableSet A → μ.map a A ≤ ν.map b A + ε)
    (h' : ∀ A, MeasurableSet A → ν.map b A ≤ μ.map a A + ε) :
    ghpEDist μ ν ≤ 3 * r + η + max η ε := by
  have hμ : ghpEDist μ ((μ.map a).map p) ≤ r := by
    rw [Measure.map_map hp ha]
    exact ghpEDist_map_le_of_edist_le μ (hp.comp ha) hpa
  have hν : ghpEDist ((ν.map b).map q) ν ≤ r := by
    rw [Measure.map_map hq hb, ghpEDist_comm]
    exact ghpEDist_map_le_of_edist_le ν (hq.comp hb) hqb
  have hpq : ghpEDist ((μ.map a).map p) ((ν.map b).map q) ≤ r + η + max η ε :=
    ghpEDist_map_le hp.aemeasurable hq.aemeasurable hη
      (fun x ↦ (infEDist_le_edist_of_mem (mem_range_self _)).trans (hpa x))
      (fun y ↦ (infEDist_le_edist_of_mem (mem_range_self _)).trans (hqb y)) h h'
  calc ghpEDist μ ν ≤ ghpEDist μ ((μ.map a).map p) +
        (ghpEDist ((μ.map a).map p) ((ν.map b).map q) + ghpEDist ((ν.map b).map q) ν) :=
        (ghpEDist_triangle _ _ _).trans (by gcongr; exact ghpEDist_triangle _ _ _)
    _ ≤ r + ((r + η + max η ε) + r) := by gcongr
    _ = 3 * r + η + max η ε := by ring

end TauCeti
