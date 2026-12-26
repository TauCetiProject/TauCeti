/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Separable
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space.Polish
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov.Support

/-!
# Two topologies on the compact spaces whose measure has full support

Up to isometries of the supports of their measures, compact metric probability spaces are the
classes in `TauCeti.GHPSpace` whose measure has full support. They form a Polish space for the
Gromov–Hausdorff–Prokhorov distance, but not for the Gromov–Prokhorov distance.

Indeed the classes of diameter at most `n` form a closed set for the Gromov–Prokhorov distance,
since the diameter of the support is lower semicontinuous. This set has empty interior: a space `X`
is at distance `0` from `X × [0, L]` with the same measure on `X × {0}`, and spaces with a measure
of full support and a large diameter approximate the latter. The whole space is the union of these
sets over `n`, so it is not a Baire space, and Polish spaces are Baire spaces.

## References

* S. Athreya, W. Löhr and A. Winter, *The gap between Gromov-vague and Gromov–Hausdorff-vague
  topology*, Stochastic Process. Appl. 126 (2016), 2527–2553; read in arXiv:1407.6309v2,
  Corollary 5.6, p. 19, for the first statement, and Corollary 4.9, p. 16, for the second, both for
  rooted spaces with finite measures. The proof of the second given here, with diameters, is
  different.
* H. He and M. Winkel, *Gromov–Hausdorff–Prokhorov convergence of vertex cut-trees of n-leaf
  Galton–Watson trees*, arXiv:1704.00044v1, Appendix A, p. 19, where the two statements are
  quoted.
-/

public section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.GromovHausdorffProkhorov

/-- The classes whose measure has full support form a Polish space for the
Gromov–Hausdorff–Prokhorov distance. -/
example : PolishSpace {p : GHPSpace | (p.measure : Measure p.Rep).IsOpenPosMeasure} :=
  GHPSpace.isGδ_setOf_isOpenPosMeasure.polishSpace

/-- The classes of compact metric probability spaces whose measure has full support, as a separate
type that carries the Gromov–Prokhorov distance. -/
structure FullSupport : Type where
  /-- The class in the Gromov–Hausdorff–Prokhorov space. -/
  toGHPSpace : GHPSpace
  /-- Its measure has full support. -/
  isOpenPosMeasure : (toGHPSpace.measure : Measure toGHPSpace.Rep).IsOpenPosMeasure

/-- The Gromov–Prokhorov distance on the classes whose measure has full support. -/
noncomputable instance : PseudoEMetricSpace FullSupport where
  edist p q := gromovProkhorovEDist (p.toGHPSpace.measure : Measure p.toGHPSpace.Rep)
    (q.toGHPSpace.measure : Measure q.toGHPSpace.Rep)
  edist_self _ := gromovProkhorovEDist_self _
  edist_comm _ _ := gromovProkhorovEDist_comm _ _
  edist_triangle _ _ _ := gromovProkhorovEDist_triangle _ _ _

/-- The distance of two elements is the Gromov–Prokhorov distance of their measures. -/
theorem FullSupport.edist_def (p q : FullSupport) :
    edist p q = gromovProkhorovEDist (p.toGHPSpace.measure : Measure p.toGHPSpace.Rep)
      (q.toGHPSpace.measure : Measure q.toGHPSpace.Rep) :=
  (rfl)

/-- For the Gromov–Prokhorov distance, the classes of diameter at least `L` are dense, for every
`L`. -/
theorem dense_setOf_le_ediam (L : ℝ≥0) :
    Dense {q : FullSupport | L ≤ ediam (univ : Set q.toGHPSpace.Rep)} := by
  refine fun p ↦ EMetric.mem_closure_iff.2 fun ε hε ↦ ?_
  -- Embed the space `X` of `p` in `X × [0, L + 1]`. This is a change of the carrier only, which the
  -- Gromov–Prokhorov distance does not see.
  have : Nonempty (Icc 0 (L + 1)) := ⟨⟨0, by simp⟩⟩
  let i (x : p.toGHPSpace.Rep) : p.toGHPSpace.Rep × Icc 0 (L + 1) := (x, ⟨0, by simp⟩)
  have hi : Isometry i := fun x y ↦ by simp [i, Prod.edist_eq]
  let μ : ProbabilityMeasure (p.toGHPSpace.Rep × Icc 0 (L + 1)) := p.toGHPSpace.measure.map i
  have hμ : gromovProkhorovEDist (p.toGHPSpace.measure : Measure p.toGHPSpace.Rep)
      (μ : Measure (p.toGHPSpace.Rep × Icc 0 (L + 1))) = 0 := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact gromovProkhorovEDist_map_eq_zero hi hi.continuous.aemeasurable
  have hdiam : (L + 1 : ℝ) ≤ diam (univ : Set (p.toGHPSpace.Rep × Icc 0 (L + 1))) := by
    obtain ⟨x⟩ : Nonempty p.toGHPSpace.Rep := inferInstance
    calc (L + 1 : ℝ) = dist (i x) (x, ⟨L + 1, by simp⟩) := by
          have hL : (0 : ℝ) ≤ L + 1 := by positivity
          rw [dist_comm]
          simp [i, Prod.dist_eq, Subtype.dist_eq, NNReal.dist_eq, abs_of_nonneg hL, hL]
      _ ≤ _ := dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ _) (mem_univ _)
  -- Approximate the result by a space whose measure has full support. In the
  -- Gromov–Hausdorff–Prokhorov space the diameter is continuous, so it stays above `L`.
  obtain ⟨q, ⟨-, hq⟩, hqμ⟩ := EMetric.mem_closure_iff.1
    (GHPSpace.dense_finiteRational_inter_isOpenPosMeasure (toGHPSpace _ μ))
    (min ε (.ofReal (1 / 2))) (lt_min hε (by simp))
  obtain ⟨hqε, hq2⟩ := lt_min_iff.1 hqμ
  rw [← q.toGHPSpace_rep, μ.edist_toGHPSpace] at hqε hq2
  refine ⟨⟨q, hq⟩, ?_, ?_⟩
  · have hle := (abs_le.1 (abs_diam_sub_diam_le_two_mul_ghpDist
      (μ : Measure (p.toGHPSpace.Rep × Icc 0 (L + 1))) (q.measure : Measure q.Rep))).2
    have hlt : ghpDist (μ : Measure (p.toGHPSpace.Rep × Icc 0 (L + 1)))
        (q.measure : Measure q.Rep) < 1 / 2 := by
      rw [ghpDist_def]
      exact ENNReal.toReal_lt_of_lt_ofReal hq2
    refine (ENNReal.ofReal_coe_nnreal (p := L)).symm.trans_le (ENNReal.ofReal_le_of_le_toReal ?_)
    rw [← Metric.diam]
    linarith
  · rw [FullSupport.edist_def]
    refine (gromovProkhorovEDist_triangle _
      (μ : Measure (p.toGHPSpace.Rep × Icc 0 (L + 1))) _).trans_lt ?_
    rw [hμ, zero_add]
    exact (gromovProkhorovEDist_le_ghpEDist _ _).trans_lt hqε

/-- For the Gromov–Prokhorov distance, the diameter is lower semicontinuous on the classes whose
measure has full support. -/
theorem lowerSemicontinuous_ediam :
    LowerSemicontinuous fun q : FullSupport ↦ ediam (univ : Set q.toGHPSpace.Rep) := by
  refine lowerSemicontinuous_iff_le_liminf.2 fun p ↦ ?_
  have hsupp (q : FullSupport) :
      (q.toGHPSpace.measure : Measure q.toGHPSpace.Rep).support = univ :=
    have := q.isOpenPosMeasure
    Measure.support_eq_univ
  have hlim := tendsto_iff_edist_tendsto_0.1 (tendsto_id (x := 𝓝 p))
  simp only [id_eq, FullSupport.edist_def] at hlim
  simpa only [hsupp] using hlim.ediam_support_le_liminf_of_gromovProkhorovEDist

/-- For the Gromov–Prokhorov distance, the classes whose measure has full support do not even form a
Baire space. -/
theorem not_baireSpace_fullSupport : ¬ BaireSpace FullSupport := by
  intro
  have : Nonempty FullSupport := by
    have : Nonempty GHPSpace := ⟨toGHPSpace Unit (diracProba ())⟩
    obtain ⟨q, -, hq⟩ := GHPSpace.dense_finiteRational_inter_isOpenPosMeasure.nonempty
    exact ⟨q, hq⟩
  -- Every class has finite diameter, so some closed set `{diameter ≤ n}` has nonempty interior.
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n : ℕ ↦ lowerSemicontinuous_ediam.isClosed_preimage n) <|
      eq_univ_of_forall fun p ↦ mem_iUnion.2 <|
        (ENNReal.exists_nat_gt (BoundedSpace.bounded_univ (α := p.toGHPSpace.Rep)).ediam_ne_top).imp
          fun _ ↦ le_of_lt
  obtain ⟨p, hp, hpn⟩ := (dense_setOf_le_ediam (n + 1)).inter_open_nonempty _ isOpen_interior hn
  have h : ((n + 1 : ℝ≥0) : ℝ≥0∞) ≤ n := hpn.trans (interior_subset hp)
  exact h.not_gt (by exact_mod_cast n.lt_succ_self)

/-- So they do not form a Polish space for the Gromov–Prokhorov distance. -/
example : ¬ PolishSpace FullSupport :=
  fun _ ↦ not_baireSpace_fullSupport inferInstance

end TauCeti.Examples.GromovHausdorffProkhorov
