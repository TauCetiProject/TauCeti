/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
public import TauCeti.Topology.MetricSpace.RoundUp
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric.FiniteNet
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric.TotalVariation
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling

/-!
# The Gromov–Hausdorff–Prokhorov space is separable

Finite metric spaces with rational distances, carrying probability measures with rational weights,
have countably many classes in `TauCeti.GHPSpace`, and these classes are dense. So the space of
compact metric probability spaces is second countable.

For density, a compact metric probability space is replaced in three steps: by a finite net with a
probability measure on it, then by the same net with positive rational weights, and finally by the
same net and weights with all distances rounded up to multiples of a small rational mesh
(`MetricSpace.roundUp`). Rounding up keeps the triangle inequality, which rounding to the nearest
multiple does not. All weights obtained are positive, so the classes with a measure of full support
are already dense.

## Main definitions

* `TauCeti.GHPSpace.finiteRational`: the classes of finite metric spaces with rational distances and
  rational weights.

## Main results

* `MeasureTheory.Measure.ghpEDist_roundUp_le`: rounding all distances up to multiples of `h` moves
  a space by at most `h`.
* `MeasureTheory.ProbabilityMeasure.toGHPSpace_mem_finiteRational_iff`: membership of the class of
  `(X, μ)` is read off `(X, μ)`.
* `TauCeti.GHPSpace.countable_finiteRational`, `TauCeti.GHPSpace.dense_finiteRational`: these
  classes are countably many and dense.
* `TauCeti.GHPSpace.dense_finiteRational_inter_isOpenPosMeasure`: those with only positive weights
  are dense too.
* `TauCeti.GHPSpace.secondCountableTopology`: the space of classes is second countable.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), no. 14; read in
  arXiv:1202.5464v1, proof of Lemma 5.8, p. 18, for the approximation by finite spaces with rational
  distances and rational weights.
* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781; read in arXiv:0712.3688v2, Proposition 8 (i), p. 42, for the separability of the
  space of classes.
* S. N. Evans, J. Pitman and A. Winter, *Rayleigh processes, real trees, and root growth with
  re-grafting*, Probab. Theory Related Fields 134 (2006), 81–126, proof of Theorem 1, for compact
  real trees approximated by finite trees with rational edge lengths.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

universe u v

namespace TauCeti

/-- Rounding all distances of a space up to multiples of `h`, and keeping the measure, moves the
space by at most `h` in Gromov–Hausdorff–Prokhorov distance. -/
theorem _root_.MeasureTheory.Measure.ghpEDist_roundUp_le {X : Type u} [m : MetricSpace X]
    [MeasurableSpace X] (μ : Measure X) {h : ℝ} (hh : 0 < h) :
    @ghpEDist X X m.toEMetricSpace.toPseudoEMetricSpace _
      (m.roundUp hh).toEMetricSpace.toPseudoEMetricSpace _ μ μ ≤ ENNReal.ofReal h := by
  have h2 : 2 * ENNReal.ofReal (h / 2) = ENNReal.ofReal h := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ h two_ne_zero]
  -- The graph of the identity, from the given metric to the rounded one, has distortion `≤ h`.
  have hdis : @distortion X X m.toPseudoMetricSpace (m.roundUp hh).toPseudoMetricSpace
      (Function.graph id) ≤ 2 * ENNReal.ofReal (h / 2) := by
    rw [@distortion_le_iff X X m.toPseudoMetricSpace (m.roundUp hh).toPseudoMetricSpace, h2]
    rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy
    obtain rfl : x = x' := Function.mem_graph.1 hx
    obtain rfl : y = y' := Function.mem_graph.1 hy
    exact ENNReal.ofReal_le_ofReal <| abs_sub_le_iff.2
      ⟨by linarith [m.dist_le_dist_roundUp hh x y], by linarith [m.dist_roundUp_lt_add hh x y]⟩
  -- In the coupling given by this graph the two copies of a point are at distance `h / 2`, so no
  -- set loses mass.
  have hd := @isMetricCoupling_biInf_of_distortion_le X X m.toPseudoMetricSpace
    (m.roundUp hh).toPseudoMetricSpace _ _ hdis
  have hself (x : X) := @ENNReal.biInf_edist_add_add_edist_eq_of_mem X X
    m.toEMetricSpace.toPseudoEMetricSpace (m.roundUp hh).toEMetricSpace.toPseudoEMetricSpace
    (Function.graph id) x x (ENNReal.ofReal (h / 2)) (Function.mem_graph.2 rfl)
  refine (@ghpEDist_le_ghpCost X X m.toEMetricSpace.toPseudoEMetricSpace _
    (m.roundUp hh).toEMetricSpace.toPseudoEMetricSpace _ _ hd μ μ).trans ?_
  rw [@ghpCost_def X X m.toEMetricSpace.toPseudoEMetricSpace _
    (m.roundUp hh).toEMetricSpace.toPseudoEMetricSpace, ← h2, two_mul]
  refine add_le_add (@hausdorffEDist_le_of_isCorrespondence X X m.toPseudoMetricSpace
    (m.roundUp hh).toPseudoMetricSpace _ (isCorrespondence_graph Function.surjective_id) _ hdis) ?_
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦
    @levyProkhorovEDist_map_inl_inr_le_of_isMetricCoupling X X
      m.toEMetricSpace.toPseudoEMetricSpace (m.roundUp hh).toEMetricSpace.toPseudoEMetricSpace
      _ _ μ μ _ δ hd (fun A _ ↦ ?_) fun A _ ↦ ?_
  all_goals exact le_add_right (measure_mono fun x hx ↦ ⟨x, hx, (hself x).trans_lt hδ⟩)

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] {Y : Type v} [MetricSpace Y]
  [MeasurableSpace Y]

namespace GHPSpace

/-- The classes of finite metric spaces with rational distances, with a probability measure giving
every point a rational mass, possibly `0`. The conditions are stated for the chosen space of a
class; `MeasureTheory.ProbabilityMeasure.toGHPSpace_mem_finiteRational_iff` states them for any
space in the class. -/
def finiteRational : Set GHPSpace :=
  {p | Finite p.Rep ∧ (∀ x y : p.Rep, ∃ q : ℚ, dist x y = q) ∧
    ∀ x : p.Rep, ∃ q : ℚ, (p.measure : Measure p.Rep).real {x} = q}

/-- The defining conditions of `finiteRational`, for the chosen space of a class. -/
theorem mem_finiteRational_iff {p : GHPSpace} :
    p ∈ finiteRational ↔ Finite p.Rep ∧ (∀ x y : p.Rep, ∃ q : ℚ, dist x y = q) ∧
      ∀ x : p.Rep, ∃ q : ℚ, (p.measure : Measure p.Rep).real {x} = q :=
  Iff.rfl

/-- The conditions defining `finiteRational` pass along measured isometries. -/
private theorem finite_and_rational_of_areMeasuredIsometric [MeasurableSingletonClass Y]
    {μ : Measure X} {ν : Measure Y} (h : AreMeasuredIsometric μ ν)
    (hμ : Finite X ∧ (∀ x y : X, ∃ q : ℚ, dist x y = q) ∧ ∀ x, ∃ q : ℚ, μ.real {x} = q) :
    Finite Y ∧ (∀ x y : Y, ∃ q : ℚ, dist x y = q) ∧ ∀ y, ∃ q : ℚ, ν.real {y} = q := by
  obtain ⟨e, he⟩ := areMeasuredIsometric_iff.1 h
  obtain ⟨hfin, hdist, hmass⟩ := hμ
  refine ⟨.of_equiv X e.toEquiv, e.surjective.forall₂.2 fun x y ↦ ?_,
    e.surjective.forall.2 fun x ↦ ?_⟩
  · rw [e.dist_eq]
    exact hdist x y
  · rw [← he.measureReal_preimage (measurableSet_singleton _).nullMeasurableSet,
      ← image_singleton, e.injective.preimage_image]
    exact hmass x

/-- The class of `(X, μ)` belongs to `TauCeti.GHPSpace.finiteRational` exactly when `X` is finite,
its distances are rational and `μ` gives every point a rational mass. -/
@[simp]
theorem _root_.MeasureTheory.ProbabilityMeasure.toGHPSpace_mem_finiteRational_iff [CompactSpace X]
    [Nonempty X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    toGHPSpace X μ ∈ finiteRational ↔ Finite X ∧ (∀ x y : X, ∃ q : ℚ, dist x y = q) ∧
      ∀ x, ∃ q : ℚ, (μ : Measure X).real {x} = q :=
  ⟨finite_and_rational_of_areMeasuredIsometric μ.areMeasuredIsometric_measure_toGHPSpace,
    finite_and_rational_of_areMeasuredIsometric μ.areMeasuredIsometric_measure_toGHPSpace.symm⟩

/-- There are countably many classes of finite metric spaces with rational distances and rational
weights. -/
theorem countable_finiteRational : finiteRational.Countable := by
  -- A class is determined by the matrix of distances and the weights of an enumeration.
  let S (c : Σ n : ℕ, (Fin n → Fin n → ℚ) × (Fin n → ℚ)) : Set GHPSpace :=
    {p | ∃ e : Fin c.1 ≃ p.Rep, (∀ i j, dist (e i) (e j) = c.2.1 i j) ∧
      ∀ i, (p.measure : Measure p.Rep).real {e i} = c.2.2 i}
  have hS (c) : (S c).Subsingleton := by
    rintro p ⟨e, hed, hem⟩ q ⟨e', hed', hem'⟩
    have : Finite p.Rep := .of_equiv _ e
    have : Finite q.Rep := .of_equiv _ e'
    let g : p.Rep ≃ᵢ q.Rep := ⟨e.symm.trans e', .of_dist_eq <| e.surjective.forall₂.2 fun i j ↦ by
      simp [hed, hed']⟩
    have hg (i) : g (e i) = e' i := by simp [g]
    have hmp : MeasurePreserving g (p.measure : Measure p.Rep) (q.measure : Measure q.Rep) := by
      refine ⟨g.continuous.measurable, Measure.ext_of_measureReal_singleton <|
        e'.surjective.forall.2 fun i ↦ ?_⟩
      rw [map_measureReal_apply g.continuous.measurable (measurableSet_singleton _), hem', ← hg,
        ← image_singleton, g.injective.preimage_image, hem]
    rw [← p.toGHPSpace_rep, ← q.toGHPSpace_rep]
    exact toGHPSpace_eq_toGHPSpace_iff.2 (areMeasuredIsometric_iff.2 ⟨g, hmp⟩)
  refine (countable_iUnion fun c ↦ (hS c).countable).mono fun p ⟨_, hdist, hmass⟩ ↦ ?_
  choose d hd using hdist
  choose w hw using hmass
  let e := (Finite.equivFin p.Rep).symm
  exact mem_iUnion.2 ⟨⟨_, fun i j ↦ d (e i) (e j), fun i ↦ w (e i)⟩, e, fun _ _ ↦ hd _ _,
    fun _ ↦ hw _⟩

/-- Rounding the distances of a finite metric space up to multiples of a rational mesh `h` gives a
space with rational distances at distance at most `h`. -/
private theorem exists_finite_rational_edist_toGHPSpace_le {X : Type u} [m : MetricSpace X]
    [MeasurableSpace X] [Finite X] [Nonempty X] [BorelSpace X] (μ : ProbabilityMeasure X)
    (hμ : ∀ x, ∃ q : ℚ, 0 < q ∧ (μ : Measure X).real {x} = q) {h : ℚ} (hh : 0 < (h : ℝ)) :
    ∃ p ∈ finiteRational ∩ {p | (p.measure : Measure p.Rep).IsOpenPosMeasure},
      edist (toGHPSpace X μ) p ≤ ENNReal.ofReal h := by
  have hm := (μ : Measure X).ghpEDist_roundUp_le hh
  have hrat (x y : X) : ∃ q : ℚ, (m.roundUp hh).dist x y = q :=
    ⟨h * ⌈m.dist x y / h⌉, by simp⟩
  -- The finite space `X` is discrete for both metrics, so its σ-algebra is the Borel one for both.
  have : DiscreteMeasurableSpace X := inferInstance
  have hB : @BorelSpace X (m.roundUp hh).toUniformSpace.toTopologicalSpace _ :=
    letI := m.roundUp hh
    DiscreteMeasurableSpace.toBorelSpace
  -- Only these three facts about the rounded metric matter, so forget how it was built.
  revert hm hrat hB
  generalize m.roundUp hh = m'
  intro hm hrat hB
  refine ⟨@toGHPSpace X m' (@Finite.compactSpace X _ _) _ _ hB μ, ⟨?_, ?_⟩, ?_⟩
  · rw [@ProbabilityMeasure.toGHPSpace_mem_finiteRational_iff X m' _ _ _ _]
    exact ⟨inferInstance, hrat, fun x ↦ (hμ x).imp fun _ h ↦ h.2⟩
  · rw [mem_ofPred_eq, @ProbabilityMeasure.isOpenPosMeasure_measure_toGHPSpace_iff X m' _ _ _ _]
    refine Measure.isOpenPosMeasure_of_measure_singleton_ne_zero fun x hx ↦ ?_
    obtain ⟨q, hq, hxq⟩ := hμ x
    rw [measureReal_def, hx] at hxq
    exact hq.ne (by exact_mod_cast hxq)
  · exact (@ProbabilityMeasure.edist_toGHPSpace X m _ _ _ _ X m' _ _ _ hB μ μ).trans_le hm

/-- Every compact metric probability space is within any `ε > 0` of a finite metric space with
rational distances and positive rational weights. -/
private theorem exists_finite_rational_edist_toGHPSpace_lt [CompactSpace X] [Nonempty X]
    [BorelSpace X] (μ : ProbabilityMeasure X) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ p ∈ finiteRational ∩ {p | (p.measure : Measure p.Rep).IsOpenPosMeasure},
      edist (toGHPSpace X μ) p < ε := by
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * ENNReal.ofReal δ < ε := by
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 4) (by simp) hε.ne'
    exact ⟨δ, hδ, by simpa [mul_comm] using hδε⟩
  -- A finite `δ`-net `s`, with a probability measure `ν₀` on it.
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hδ
  lift t to Finset X using ht with s
  have hs (x : X) : ∃ y ∈ s, edist x y ≤ ENNReal.ofReal δ := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover (mem_univ x))
    exact ⟨y, hy, (edist_lt_ofReal.2 hxy).le⟩
  obtain ⟨ν₀, hν₀⟩ := (μ : Measure X).exists_probabilityMeasure_levyProkhorovEDist_map_le hs
  have : Nonempty s := nonempty_of_isProbabilityMeasure (ν₀ : Measure s)
  -- Rational weights `ν` on `s`, and rational distances.
  obtain ⟨ν, hν, hνq, hνδ⟩ := (ν₀ : Measure s).exists_rat_tvDist_lt hδ
  obtain ⟨ν, rfl⟩ : ∃ ν' : ProbabilityMeasure s, (ν' : Measure s) = ν :=
    ⟨ν.toProbabilityMeasure, ν.coe_toProbabilityMeasure⟩
  obtain ⟨h, hh, hhδ⟩ := exists_rat_btwn hδ
  obtain ⟨p, hp, hνp⟩ := exists_finite_rational_edist_toGHPSpace_le ν hνq hh
  have hμν₀ : edist (toGHPSpace X μ) (toGHPSpace s ν₀) ≤
      ENNReal.ofReal δ + ENNReal.ofReal δ := by
    rw [edist_comm, ν₀.edist_toGHPSpace]
    refine (ghpEDist_le_of_isometry (S := id) isometry_subtypeVal isometry_id
      measurable_subtypeVal.aemeasurable aemeasurable_id).trans (add_le_add ?_ ?_)
    · rw [Subtype.range_coe]
      exact hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, ⟨x, rfl⟩, by simp⟩) fun x _ ↦ hs x
    · rwa [Measure.map_id]
  have hν₀ν : edist (toGHPSpace s ν₀) (toGHPSpace s ν) ≤ ENNReal.ofReal δ := by
    rw [ν₀.edist_toGHPSpace]
    refine (ghpEDist_le_levyProkhorovEDist _ _).trans
      ((Measure.levyProkhorovEDist_le_etvDist _ _).trans ?_)
    rw [← ofReal_tvDist]
    exact ENNReal.ofReal_le_ofReal hνδ.le
  refine ⟨p, hp, lt_of_le_of_lt ?_ hδε⟩
  calc edist (toGHPSpace X μ) p
      ≤ edist (toGHPSpace X μ) (toGHPSpace s ν₀) +
          edist (toGHPSpace s ν₀) (toGHPSpace s ν) + edist (toGHPSpace s ν) p :=
        edist_triangle4 _ _ _ _
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by
        gcongr
        exact hνp.trans (ENNReal.ofReal_le_ofReal hhδ.le)
    _ = 4 * ENNReal.ofReal δ := by ring

/-- The classes of finite metric spaces with rational distances and *positive* rational weights are
dense. In particular the classes of the compact metric probability spaces whose measure has full
support are dense. -/
theorem dense_finiteRational_inter_isOpenPosMeasure :
    Dense (finiteRational ∩ {p | (p.measure : Measure p.Rep).IsOpenPosMeasure}) := fun p ↦
  EMetric.mem_closure_iff.2 fun ε hε ↦ by
    simpa using exists_finite_rational_edist_toGHPSpace_lt p.measure hε

/-- The classes of finite metric spaces with rational distances and rational weights are dense. -/
theorem dense_finiteRational : Dense finiteRational :=
  dense_finiteRational_inter_isOpenPosMeasure.mono inter_subset_left

/-- **The Gromov–Hausdorff–Prokhorov space is second countable**, hence separable. -/
instance secondCountableTopology : SecondCountableTopology GHPSpace :=
  have : TopologicalSpace.SeparableSpace GHPSpace :=
    ⟨finiteRational, countable_finiteRational, dense_finiteRational⟩
  UniformSpace.secondCountable_of_separable GHPSpace

end GHPSpace

end TauCeti
