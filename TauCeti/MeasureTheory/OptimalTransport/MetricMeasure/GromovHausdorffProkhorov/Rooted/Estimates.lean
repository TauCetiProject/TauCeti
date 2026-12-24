/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Distance
public import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric.FiniteNet
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Correspondence
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Parametrization

/-!
# Estimates for the rooted Gromov–Hausdorff–Prokhorov distance

This file bounds the rooted Gromov–Hausdorff–Prokhorov distance `TauCeti.rootedGHPEDist` of two
rooted measured spaces by comparing the two spaces directly, without constructing a common space.
The comparison must match the two roots.

For correspondences and common parametrizations that change distances by at most `2 * η`, the
unrooted estimates come from an explicit metric coupling in which matched points are at cross
distance exactly `η`. The rooted estimate is therefore the unrooted one plus `η`. A finite net is
instead compared with the whole space by gluing each point of the net to itself, so a root in the
net adds nothing to the unrooted estimate.

## Main results

* `TauCeti.rootedGHPEDist_le_add_ghpCost_of_mem`: matched roots add `η` to the cost of the metric
  coupling given by a relation of distortion at most `2 * η`.
* `TauCeti.rootedGHPEDist_le_of_isCorrespondence`: a correspondence containing the pair of roots,
  with a coupling of the two measures.
* `AEMeasurable.rootedGHPEDist_map_le`: two maps with a common source, which send one parameter to
  the two roots.
* `AEMeasurable.rootedGHPEDist_map_le_of_denseRange`, `AEMeasurable.rootedGHPDist_le_of_denseRange`:
  two parametrizations with dense ranges of one measure.
* `AEMeasurable.rootedGHPEDist_le_of_approx`: approximate isometries sending root to root.
* `MeasureTheory.Measure.exists_probabilityMeasure_rootedGHPEDist_le`: approximation by a
  probability measure on a finite net containing the root.

## References

* S. N. Evans, J. Pitman and A. Winter, *Rayleigh processes, real trees, and root growth with
  re-grafting*, Probab. Theory Related Fields 134 (2006), 81–126; read in arXiv:math/0402293v2,
  Lemma 2.3, (2.10)–(2.13), p. 12, for correspondences containing the pair of roots, and Lemma 2.4,
  p. 13, for approximate isometries preserving the root, between rooted compact real trees without
  measures.
* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781; read in arXiv:0712.3688v2, Proposition 6, p. 39, and Proposition 7, p. 42, for
  the measured estimates without roots.
* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, proof of Lemma 4.3, p. 8, for the finite nets containing the root.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace TauCeti

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]

section PseudoEMetric

variable [PseudoEMetricSpace X]

/-- If every point of `X` is within `ε` of the nonempty finite set `s`, some probability measure on
`s` is within Lévy–Prokhorov edistance `ε` of the probability measure `μ` in the disjoint union
`s ⊕ X`, where each point of `s` is glued to itself. The open sets of `X` need not be measurable. -/
private theorem _root_.MeasureTheory.Measure.exists_levyProkhorovEDist_map_inl_inr_le
    (μ : Measure X) [IsProbabilityMeasure μ] {s : Finset X} {ε : ℝ≥0∞}
    (hε : ∀ x, ∃ y ∈ s, edist x y ≤ ε) (x₀ : s) :
    ∃ ν : ProbabilityMeasure s,
      @levyProkhorovEDist (s ⊕ X) _ (IsMetricCoupling.of_isometry (T := ((↑) : s → X))
        isometry_subtypeVal isometry_id).pseudoEMetricSpace
        ((ν : Measure s).map Sum.inl) (μ.map Sum.inr) ≤ ε := by
  classical
  let := (IsMetricCoupling.of_isometry (T := ((↑) : s → X)) isometry_subtypeVal
    isometry_id).pseudoEMetricSpace
  have : IsProbabilityMeasure (μ.map (Sum.inr : X → s ⊕ X)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).2 inferInstance
  -- The copy of `s` is a finite `ε`-net of the disjoint union.
  let t : Finset (s ⊕ X) := Finset.univ.image Sum.inl
  have ht (z : s ⊕ X) : ∃ w ∈ t, edist z w ≤ ε := by
    rcases z with a | x
    · exact ⟨.inl a, by simp [t], by simp⟩
    · obtain ⟨y, hy, hxy⟩ := hε x
      exact ⟨.inl ⟨y, hy⟩, by simp [t], by simpa [edist_comm] using hxy⟩
  obtain ⟨ν, hν⟩ :=
    (μ.map (Sum.inr : X → s ⊕ X)).exists_probabilityMeasure_levyProkhorovEDist_map_le ht
  -- Move the measure from the copy of `s` back to `s`.
  let g : t → s := Sum.elim id (fun _ ↦ x₀) ∘ Subtype.val
  have hg : Measurable g := (measurable_id.sumElim measurable_const).comp measurable_subtypeVal
  have hgt : Sum.inl ∘ g = (Subtype.val : t → s ⊕ X) := by
    ext ⟨z, hz⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
    simp [g]
  refine ⟨ν.map g, ?_⟩
  rwa [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_inl hg, hgt]

/-- **Finite nets containing the root.** If every point of `X` is within `ε` of the finite set `s`
and the root `x₀` belongs to `s`, some probability measure on `s`, rooted at `x₀`, is at distance at
most `2 * ε` from the probability measure `μ`, rooted at `x₀`. Some points of `s`, possibly the
root, may receive mass `0`. The open sets of `X` need not be measurable. -/
theorem _root_.MeasureTheory.Measure.exists_probabilityMeasure_rootedGHPEDist_le (μ : Measure X)
    [IsProbabilityMeasure μ] {s : Finset X} {ε : ℝ≥0∞} (hε : ∀ x, ∃ y ∈ s, edist x y ≤ ε)
    (x₀ : s) : ∃ ν : ProbabilityMeasure s, rootedGHPEDist (ν : Measure s) μ x₀ x₀ ≤ 2 * ε := by
  obtain ⟨ν, hν⟩ := μ.exists_levyProkhorovEDist_map_inl_inr_le hε x₀
  refine ⟨ν, (rootedGHPEDist_le_add_ghpCost (.of_isometry isometry_subtypeVal isometry_id)
    (ν : Measure s) μ x₀ x₀).trans ?_⟩
  rw [id_eq, edist_self, zero_add, ghpCost_def, two_mul,
    IsMetricCoupling.hausdorffEDist_range_inl_inr]
  refine add_le_add (max_le (iSup_le fun a ↦ ?_) (iSup_le fun x ↦ ?_)) hν
  · exact iInf_le_of_le (a : X) (by simp)
  · obtain ⟨y, hy, hxy⟩ := hε x
    exact iInf_le_of_le ⟨y, hy⟩ (by simpa [edist_comm] using hxy)

end PseudoEMetric

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- **Matched roots add `η`.** The metric coupling given by a relation `C` of distortion at most
`2 * η` puts the pairs of `C` at cross distance `η`. So if `C` contains the pair of roots, the
rooted distance is at most `η` plus the cost of this coupling. -/
theorem rootedGHPEDist_le_add_ghpCost_of_mem {C : Set (X × Y)} {η : ℝ≥0∞}
    (hη : distortion C ≤ 2 * η) {x₀ : X} {y₀ : Y} (hroot : (x₀, y₀) ∈ C) (μ : Measure X)
    (ν : Measure Y) :
    rootedGHPEDist μ ν x₀ y₀ ≤ η + ghpCost (isMetricCoupling_biInf_of_distortion_le hη) μ ν :=
  (rootedGHPEDist_le_add_ghpCost (isMetricCoupling_biInf_of_distortion_le hη) μ ν x₀ y₀).trans_eq <|
    by rw [ENNReal.biInf_edist_add_add_edist_eq_of_mem η hroot]

/-- **The rooted correspondence bound.** On pseudometric spaces with any σ-algebras, a
correspondence `C` of distortion at most `2 * η` that contains the pair of roots, and a coupling of
the measures whose outer mass on `Cᶜ` is at most `ε`, bound the rooted distance by
`2 * η + max η ε`. -/
theorem rootedGHPEDist_le_of_isCorrespondence {μ : Measure X} {ν : Measure Y} {x₀ : X} {y₀ : Y}
    {C : Set (X × Y)} (hC : IsCorrespondence C) (hroot : (x₀, y₀) ∈ C) {η ε : ℝ≥0∞}
    (hη : distortion C ≤ 2 * η) {π : Measure (X × Y)} (hπ : IsCoupling π μ ν) (hε : π Cᶜ ≤ ε) :
    rootedGHPEDist μ ν x₀ y₀ ≤ 2 * η + max η ε := by
  refine (rootedGHPEDist_le_add_ghpCost_of_mem hη hroot μ ν).trans ?_
  rw [two_mul, add_assoc]
  gcongr
  exact ghpCost_le_of_isCorrespondence hC hη hπ hε

/-- **Common parametrization of rooted spaces.** Let `p` and `q` have a common source, `r`-dense
ranges and induced distances differing by at most `2 * η`, and be a.e.-measurable for the measures
`m` and `m'` on the source. If the masses of each measurable set of the source under `m` and `m'`
differ by at most `ε`, then `m.map p` and `m'.map q`, rooted at the images of one parameter `s₀`,
are at distance at most `r + 2 * η + max η ε`. -/
theorem _root_.AEMeasurable.rootedGHPEDist_map_le {m m' : Measure S} {p : S → X} {q : S → Y}
    (hp : AEMeasurable p m) (hq : AEMeasurable q m') {η r ε : ℝ≥0∞}
    (hη : ∀ s t, ENNReal.ofReal |dist (p s) (p t) - dist (q s) (q t)| ≤ 2 * η)
    (hpr : ∀ x, infEDist x (range p) ≤ r) (hqr : ∀ y, infEDist y (range q) ≤ r)
    (h : ∀ A, MeasurableSet A → m A ≤ m' A + ε) (h' : ∀ A, MeasurableSet A → m' A ≤ m A + ε)
    (s₀ : S) :
    rootedGHPEDist (m.map p) (m'.map q) (p s₀) (q s₀) ≤ r + 2 * η + max η ε := by
  have hC := distortion_range_prodMk_le_iff.2 hη
  refine (rootedGHPEDist_le_add_ghpCost_of_mem hC (mem_range_self s₀) _ _).trans ?_
  exact (add_le_add_right (hp.ghpCost_map_le hq hC hpr hqr h h') η).trans_eq (by ring)

/-- **Dense parametrizations by one measured space.** If `p` and `q` have dense ranges and induced
distances differing by at most `2 * η`, the images of one measure under `p` and `q`, rooted at the
images of one parameter `s₀`, are at distance at most `3 * η`. The maps are a.e.-measurable for this
measure. -/
theorem _root_.AEMeasurable.rootedGHPEDist_map_le_of_denseRange {m : Measure S} {p : S → X}
    {q : S → Y} (hp : AEMeasurable p m) (hq : AEMeasurable q m) (hpd : DenseRange p)
    (hqd : DenseRange q) {η : ℝ≥0∞}
    (hη : ∀ s t, ENNReal.ofReal |dist (p s) (p t) - dist (q s) (q t)| ≤ 2 * η) (s₀ : S) :
    rootedGHPEDist (m.map p) (m.map q) (p s₀) (q s₀) ≤ 3 * η := by
  refine (hp.rootedGHPEDist_map_le hq hη (r := 0) (ε := 0)
    (fun x ↦ (mem_closure_iff_infEDist_zero.1 (hpd x)).le)
    (fun y ↦ (mem_closure_iff_infEDist_zero.1 (hqd y)).le) (by simp) (by simp) s₀).trans_eq ?_
  rw [max_eq_left zero_le]
  ring

/-- **Dense parametrizations by one measured space**, for the real rooted distance and
a.e.-measurable maps. Compactness of the carriers and finiteness of the measure are not needed. -/
theorem _root_.AEMeasurable.rootedGHPDist_le_of_denseRange {m : Measure S} {p : S → X} {q : S → Y}
    (hp : AEMeasurable p m) (hq : AEMeasurable q m) (hpd : DenseRange p) (hqd : DenseRange q)
    {η : ℝ} (hη : ∀ s t, |dist (p s) (p t) - dist (q s) (q t)| ≤ 2 * η) (s₀ : S) :
    rootedGHPDist (m.map p) (m.map q) (p s₀) (q s₀) ≤ 3 * η := by
  have h0 : 0 ≤ 2 * η := (abs_nonneg _).trans (hη s₀ s₀)
  rw [rootedGHPDist_def]
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
  rw [ENNReal.ofReal_mul zero_le_three, ENNReal.ofReal_ofNat]
  refine hp.rootedGHPEDist_map_le_of_denseRange hq hpd hqd (fun s t ↦ ?_) s₀
  simpa [ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal (hη s t)

/-- **Approximate isometries preserving the root.** Let the open sets of `Y` be measurable. If the
a.e.-measurable map `f : X → Y` changes distances by at most `2 * δ`, has an `r`-dense range, and
pushes `μ` to within Lévy–Prokhorov edistance `ρ` of `ν`, then `μ` rooted at `x₀` and `ν` rooted at
`f x₀` are at distance at most `3 * δ + r + ρ`. -/
theorem _root_.AEMeasurable.rootedGHPEDist_le_of_approx [OpensMeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {f : X → Y} (hf : AEMeasurable f μ) {δ r ρ : ℝ≥0∞}
    (hδ : ∀ x x', ENNReal.ofReal |dist x x' - dist (f x) (f x')| ≤ 2 * δ)
    (hr : ∀ y, infEDist y (range f) ≤ r) (hρ : levyProkhorovEDist (μ.map f) ν ≤ ρ) (x₀ : X) :
    rootedGHPEDist μ ν x₀ (f x₀) ≤ 3 * δ + r + ρ := by
  have h := AEMeasurable.rootedGHPEDist_map_le (m := μ) (m' := μ) (p := id) (ε := 0)
    aemeasurable_id hf hδ (r := r) (fun x ↦ by simp [infEDist_zero_of_mem]) hr (by simp) (by simp)
    x₀
  have h' := rootedGHPEDist_le_edist_add_levyProkhorovEDist (μ.map f) ν (f x₀) (f x₀)
  rw [Measure.map_id, id_eq, max_eq_left zero_le] at h
  rw [edist_self, zero_add] at h'
  calc rootedGHPEDist μ ν x₀ (f x₀)
      ≤ rootedGHPEDist μ (μ.map f) x₀ (f x₀) + rootedGHPEDist (μ.map f) ν (f x₀) (f x₀) :=
        rootedGHPEDist_triangle _ _ _ _ _ _
    _ ≤ (r + 2 * δ + δ) + ρ := add_le_add h (h'.trans hρ)
    _ = 3 * δ + r + ρ := by ring

end TauCeti
