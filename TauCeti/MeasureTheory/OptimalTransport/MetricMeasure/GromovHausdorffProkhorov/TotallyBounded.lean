/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
import TauCeti.MeasureTheory.Function.MeasurableSelection
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric.FiniteNet
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Parametrization
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.GromovHausdorff.Compactness

/-!
# Finite nets and total boundedness for the Gromov–Hausdorff–Prokhorov distance

A finite `ε`-net of a space with a probability measure carries a probability measure at
Gromov–Hausdorff–Prokhorov distance at most `2 * ε` from the space. Finite nets with a bounded
number of points are described by finitely many bounded real numbers, namely the distances between
the net points and the masses attached to them, and nearby numbers give nearby spaces. So a family
of spaces with uniformly bounded distances and masses, which can be covered for every `ε > 0` by a
uniformly bounded number of balls of radius `ε`, is totally bounded: up to `ε`, finitely many
members represent all of them. Apart from the bound on their total masses, which holds for
probability measures, the measures are not restricted.

The family is indexed, and total boundedness is stated with `TauCeti.ghpEDist`, so that the spaces
may be given in any form and need be neither compact nor separated.

For compact metric probability spaces, the criterion is a statement on the metric space
`TauCeti.GHPSpace` of their classes. There the measures play no role at all: a set of classes is
totally bounded exactly when the Gromov–Hausdorff classes of the carriers form a totally bounded
set.

## Main results

* `MeasureTheory.Measure.exists_probabilityMeasure_ghpCost_le`: a probability measure on a finite
  net, at small cost for the metric coupling that glues each point of the net to itself.
* `MeasureTheory.Measure.exists_probabilityMeasure_ghpEDist_le`: approximation by a probability
  measure on a finite net.
* `TauCeti.exists_finite_forall_exists_ghpEDist_le`: a uniform bound on the covering numbers at
  one radius `r` gives finitely many members of the family within `3 * r + δ` of all others.
* `TauCeti.exists_finite_forall_exists_ghpEDist_lt`: uniform bounds at every radius give total
  boundedness.
* `TauCeti.totallyBounded_range_toGHPSpace_iff`,
  `TauCeti.GHPSpace.totallyBounded_image_toGHSpace_iff`: a family, or a set, of classes in
  `TauCeti.GHPSpace` is totally bounded exactly when the Gromov–Hausdorff classes of its carriers
  form a totally bounded set.
* `TauCeti.GHPSpace.totallyBounded`: a set of classes is totally bounded if the carriers have
  uniformly bounded diameters and, at each radius of a sequence tending to `0`, are covered by a
  uniformly bounded number of balls.
* `Pairwise.finite_and_natCard_le_of_ghpEDist_lt`: a space with `δ`-separated points at distance
  less than `δ / 2` from a finite space is finite, with at most as many points. So the covering
  hypothesis of the criterion cannot be dropped.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1: proof of Lemma 4.3, p. 8, for the finite nets, and Theorem 2.4, p. 4,
  for the compactness criterion with uniformly bounded masses.
* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781; read in arXiv:0712.3688v2, Proposition 8 (ii), p. 42, for the reduction to the
  carriers, stated there for relatively compact sets.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- **Gluing a finite net to its points.** If every point of `X` is within `ε` of the finite set
`s`, some probability measure on `s` has Gromov–Hausdorff–Prokhorov cost at most `2 * ε` to the
probability measure `μ`, for the metric coupling of `s` and `X` that glues each point of `s` to
itself. The set `s` need not be assumed nonempty, and some of its points may receive mass `0`. The
open sets of `X` need not be measurable. -/
theorem _root_.MeasureTheory.Measure.exists_probabilityMeasure_ghpCost_le {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {s : Finset X} {ε : ℝ≥0∞} (hε : ∀ x, ∃ y ∈ s, edist x y ≤ ε) :
    ∃ ν : ProbabilityMeasure s,
      ghpCost (.of_isometry (T := ((↑) : s → X)) isometry_subtypeVal isometry_id)
        (ν : Measure s) μ ≤ 2 * ε := by
  classical
  obtain ⟨x⟩ := μ.nonempty_of_neZero
  obtain ⟨x₀, hx₀, -⟩ := hε x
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
  let g : t → s := Sum.elim id (fun _ ↦ ⟨x₀, hx₀⟩) ∘ Subtype.val
  have hg : Measurable g := (measurable_id.sumElim measurable_const).comp measurable_subtypeVal
  have hgt : Sum.inl ∘ g = (Subtype.val : t → s ⊕ X) := by
    ext ⟨z, hz⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
    simp [g]
  refine ⟨ν.map g, ?_⟩
  rw [ghpCost_def, two_mul, IsMetricCoupling.hausdorffEDist_range_inl_inr,
    ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_inl hg, hgt]
  refine add_le_add (max_le (iSup_le fun a ↦ ?_) (iSup_le fun x ↦ ?_)) hν
  · exact iInf_le_of_le (a : X) (by simp)
  · obtain ⟨y, hy, hxy⟩ := hε x
    exact iInf_le_of_le ⟨y, hy⟩ (by simpa [edist_comm] using hxy)

/-- **Finite nets.** If every point of `X` is within `ε` of the finite set `s`, some probability
measure on `s` is at distance at most `2 * ε` from the probability measure `μ`. The set `s` need not
be assumed nonempty, and some of its points may receive mass `0`. The open sets of `X` need not be
measurable. -/
theorem _root_.MeasureTheory.Measure.exists_probabilityMeasure_ghpEDist_le {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {s : Finset X} {ε : ℝ≥0∞} (hε : ∀ x, ∃ y ∈ s, edist x y ≤ ε) :
    ∃ ν : ProbabilityMeasure s, ghpEDist (ν : Measure s) μ ≤ 2 * ε :=
  (μ.exists_probabilityMeasure_ghpCost_le hε).imp fun ν ↦
    (ghpEDist_le_ghpCost _ (ν : Measure s) μ).trans

/-- Two spaces with labelled nets of `n` points: if every point is within `r` of the net point with
its label, and both the distances between net points and the masses of the labels differ by at most
`c`, then the spaces are at distance at most `3 * r + c * (2 + n)`. -/
private theorem _root_.Measurable.ghpEDist_le_of_forall_abs_le {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {n : ℕ} {a : X → Fin n} {b : Y → Fin n} {p : Fin n → X} {q : Fin n → Y}
    (ha : Measurable a) (hb : Measurable b) {r : ℝ≥0∞} (hpa : ∀ x, edist x (p (a x)) ≤ r)
    (hqb : ∀ y, edist y (q (b y)) ≤ r) {c : ℝ≥0}
    (hd : ∀ k l, |dist (p k) (p l) - dist (q k) (q l)| ≤ c)
    (hw : ∀ k, |(μ.map a).real {k} - (ν.map b).real {k}| ≤ c) :
    ghpEDist μ ν ≤ 3 * r + c * (2 + n) := by
  have htv : etvDist (μ.map a) (ν.map b) ≤ n * c := by
    rw [← ofReal_tvDist]
    simpa [ENNReal.ofReal_mul] using
      ENNReal.ofReal_le_ofReal (tvDist_le_card_mul_of_forall_abs_sub_le hw)
  refine (ha.ghpEDist_le_of_forall_edist_le hb (measurable_of_finite p) (measurable_of_finite q)
    (η := c) (ε := n * c) hpa hqb (fun k l ↦ ?_)
    (fun A _ ↦ A.measure_le_add_etvDist.trans (by gcongr))
    fun A _ ↦ A.measure_le_add_etvDist.trans (by rw [etvDist_comm]; gcongr)).trans ?_
  · refine (ENNReal.ofReal_le_ofReal (hd k l)).trans ?_
    rw [ENNReal.ofReal_coe_nnreal]
    exact le_mul_of_one_le_left' one_le_two
  · rw [add_assoc]
    gcongr
    calc (c : ℝ≥0∞) + max (c : ℝ≥0∞) (n * c) ≤ c + (c + n * c) := by
          gcongr
          exact max_le_add_of_nonneg zero_le zero_le
      _ = c * (2 + n) := by ring

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, OpensMeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}

/-- `TauCeti.exists_finite_forall_exists_ghpEDist_le` for a family of spaces covered by exactly `n`
labelled closed balls. -/
private theorem exists_finite_forall_exists_ghpEDist_le_of_fin {M : ℝ≥0} (hM : ∀ i, μ i univ ≤ M)
    {C : ℝ} (hC : ∀ i (x y : X i), dist x y ≤ C) {r δ : ℝ≥0∞} (hδ : δ ≠ 0) {n : ℕ}
    {p : ∀ i, Fin n → X i} (hp : ∀ i x, ∃ k, edist x (p i k) ≤ r) :
    ∃ t : Set ι, t.Finite ∧ ∀ i, ∃ j ∈ t, ghpEDist (μ i) (μ j) ≤ 3 * r + δ := by
  have (i : ι) : IsFiniteMeasure (μ i) := ⟨(hM i).trans_lt ENNReal.coe_lt_top⟩
  choose a ha hpa using fun i ↦ exists_measurable_mem_fin_cover
    (F := fun k ↦ closedEBall (p i k) r) (fun k ↦ isClosed_closedEBall.measurableSet)
    fun x ↦ (hp i x).imp fun _ ↦ mem_closedEBall.2
  -- The numbers describing a labelled net: the distances between its points and their masses.
  let F (i : ι) : (Fin n × Fin n → ℝ) × (Fin n → ℝ) :=
    (fun k ↦ dist (p i k.1) (p i k.2), fun k ↦ ((μ i).map (a i)).real {k})
  have hF : TotallyBounded (range F) := by
    refine totallyBounded_range_of_dist_le (c := 0) (M := max C M) fun i ↦ ?_
    have hCM : 0 ≤ max C M := le_max_of_le_right M.coe_nonneg
    rw [Prod.dist_eq]
    refine max_le ((dist_pi_le_iff hCM).2 fun k ↦ ?_) ((dist_pi_le_iff hCM).2 fun k ↦ ?_)
    · have h : dist (p i k.1) (p i k.2) ≤ max C M := le_max_of_le_left (hC i _ _)
      simpa only [F, Prod.fst_zero, Pi.zero_apply, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg dist_nonneg] using h
    · have h : ((μ i).map (a i)).real {k} ≤ max C M := by
        rw [map_measureReal_apply (ha i) (.singleton k)]
        refine le_max_of_le_right ?_
        exact ENNReal.toReal_le_coe_of_le_coe ((measure_mono (subset_univ _)).trans (hM i))
      simpa only [F, Prod.snd_zero, Pi.zero_apply, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg measureReal_nonneg] using h
  obtain ⟨c, hc, hcδ⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2 + n) (by finiteness) hδ
  obtain ⟨t, ht, hcov⟩ := totallyBounded_range_iff.1 hF c hc
  refine ⟨t, ht, fun i ↦ ?_⟩
  obtain ⟨j, hj, hij⟩ := hcov i
  rw [Prod.dist_eq] at hij
  obtain ⟨hd, hw⟩ := max_lt_iff.1 hij
  refine ⟨j, hj, ((ha i).ghpEDist_le_of_forall_abs_le (c := c) (ha j)
    (fun x ↦ mem_closedEBall.1 (hpa i x)) (fun x ↦ mem_closedEBall.1 (hpa j x))
    (fun k l ↦ ?_) fun k ↦ ?_).trans ?_⟩
  · simpa only [F, Real.dist_eq] using (dist_le_pi_dist (F i).1 (F j).1 (k, l)).trans hd.le
  · simpa only [F, Real.dist_eq] using (dist_le_pi_dist (F i).2 (F j).2 k).trans hw.le
  gcongr

/-- **Total boundedness at one scale.** Consider a family of spaces with uniformly bounded
distances and total masses, each covered by at most `N` closed balls of radius `r`. For every
`δ > 0`, finitely many members of the family are such that every member is at distance at most
`3 * r + δ` from one of them. -/
theorem exists_finite_forall_exists_ghpEDist_le {M : ℝ≥0} (hM : ∀ i, μ i univ ≤ M) {C : ℝ}
    (hC : ∀ i (x y : X i), dist x y ≤ C) {r : ℝ≥0∞} {N : ℕ}
    (hN : ∀ i, ∃ s : Finset (X i), s.card ≤ N ∧ ∀ x, ∃ y ∈ s, edist x y ≤ r)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ t : Set ι, t.Finite ∧ ∀ i, ∃ j ∈ t, ghpEDist (μ i) (μ j) ≤ 3 * r + δ := by
  choose s hs hsr using hN
  -- Split the family according to the number of points of the net.
  have key (n : ℕ) : ∃ t : Set ι, t.Finite ∧
      ∀ i, (s i).card = n → ∃ j ∈ t, ghpEDist (μ i) (μ j) ≤ 3 * r + δ := by
    obtain ⟨t, ht, h⟩ := exists_finite_forall_exists_ghpEDist_le_of_fin
      (ι := {i // (s i).card = n}) (fun i ↦ hM i) (fun i ↦ hC i) hδ
      (p := fun i k ↦ ((s i).equivFinOfCardEq i.property).symm k) (r := r) fun i x ↦ by
        obtain ⟨y, hy, hxy⟩ := hsr i x
        exact ⟨(s i).equivFinOfCardEq i.property ⟨y, hy⟩, by simpa using hxy⟩
    refine ⟨Subtype.val '' t, ht.image _, fun i hi ↦ ?_⟩
    obtain ⟨j, hj, hij⟩ := h ⟨i, hi⟩
    exact ⟨j, mem_image_of_mem _ hj, hij⟩
  choose t ht h using key
  refine ⟨⋃ n ∈ Iic N, t n, (finite_Iic N).biUnion fun n _ ↦ ht n, fun i ↦ ?_⟩
  obtain ⟨j, hj, hij⟩ := h _ i rfl
  exact ⟨j, mem_iUnion₂.2 ⟨_, hs i, hj⟩, hij⟩

/-- **Total boundedness.** Consider a family of spaces with uniformly bounded distances and total
masses, such as compact probability spaces of uniformly bounded diameters. If for every `r > 0` its
members are covered by a uniformly bounded number of closed balls of radius `r`, then for every
`ε > 0` finitely many members are such that every member is at distance less than `ε` from one of
them. -/
theorem exists_finite_forall_exists_ghpEDist_lt {M : ℝ≥0} (hM : ∀ i, μ i univ ≤ M) {C : ℝ}
    (hC : ∀ i (x y : X i), dist x y ≤ C)
    (hN : ∀ r : ℝ≥0∞, r ≠ 0 → ∃ N : ℕ, ∀ i, ∃ s : Finset (X i),
      s.card ≤ N ∧ ∀ x, ∃ y ∈ s, edist x y ≤ r)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ t : Set ι, t.Finite ∧ ∀ i, ∃ j ∈ t, ghpEDist (μ i) (μ j) < ε := by
  obtain ⟨c, hc, hcε⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 4) (by finiteness) hε
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  obtain ⟨N, hN⟩ := hN c hc'
  obtain ⟨t, ht, h⟩ := exists_finite_forall_exists_ghpEDist_le hM hC hN hc'
  refine ⟨t, ht, fun i ↦ (h i).imp fun j hj ↦ ⟨hj.1, (hj.2.trans_eq ?_).trans_lt hcε⟩⟩
  ring

/-- **Separated points.** A space whose distinct points are at mutual distance at least `δ`, and
which is at Gromov–Hausdorff–Prokhorov distance less than `δ / 2` from a finite space, is finite and
has at most as many points as that space: a point of the finite space cannot be close to two of its
points. -/
theorem _root_.Pairwise.finite_and_natCard_le_of_ghpEDist_lt {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y] [Finite Y] {δ : ℝ≥0∞}
    (hX : Pairwise fun x x' : X ↦ δ ≤ edist x x') {μ : Measure X} {ν : Measure Y}
    (h : ghpEDist μ ν < δ / 2) : Finite X ∧ Nat.card X ≤ Nat.card Y := by
  obtain ⟨f, hf, hlt⟩ := ghpEDist_lt_iff.1 h
  obtain ⟨r, hfr, hr⟩ := exists_between hlt
  rw [ghpCost_def] at hfr
  obtain ⟨hC, hD⟩ := isCorrespondence_and_distortion_le_two_mul_of_hausdorffEDist_lt hf
    (le_self_add.trans_lt hfr)
  choose g hg using (isCorrespondence_iff.1 hC).1
  suffices hinj : Function.Injective g from
    ⟨.of_injective g hinj, Nat.card_le_card_of_injective g hinj⟩
  refine fun x x' hxx' ↦ by_contra fun hne ↦ ?_
  have h1 : edist x x' ≤ 2 * r := by
    simpa [hxx', edist_dist] using (ofReal_abs_dist_sub_dist_le_distortion (hg x) (hg x')).trans hD
  have h2 : 2 * r < δ := by
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (by simp) (by simp)).1 hr
  exact ((hX hne).trans h1).not_gt h2

section Classes

open GromovHausdorff

/-- **Total boundedness only depends on the carriers.** The classes of a family of compact metric
probability spaces form a totally bounded set in the Gromov–Hausdorff–Prokhorov space exactly when
the classes of their carriers form one in the Gromov–Hausdorff space, whatever the probability
measures. -/
@[simp]
theorem totallyBounded_range_toGHPSpace_iff {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {μ : ∀ i, ProbabilityMeasure (X i)} :
    TotallyBounded (range fun i ↦ toGHPSpace (X i) (μ i)) ↔
      TotallyBounded (range fun i ↦ toGHSpace (X i)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hL : LipschitzWith 1 GHPSpace.toGHSpace := .mk_one fun p q ↦ by
      simpa only [GHPSpace.toGHSpace_def, GHPSpace.dist_def, ghDist] using
        ghDist_le_ghpDist (p.measure : Measure p.Rep) (q.measure : Measure q.Rep)
    simpa only [← range_comp, Function.comp_def, ProbabilityMeasure.toGHSpace_toGHPSpace] using
      h.image hL.uniformContinuous
  · obtain ⟨⟨C, hC⟩, hN⟩ := totallyBounded_range_toGHSpace_iff.1 h
    have hcov (r : ℝ≥0∞) (hr : r ≠ 0) : ∃ N : ℕ, ∀ i, ∃ s : Finset (X i),
        s.card ≤ N ∧ ∀ x, ∃ y ∈ s, edist x y ≤ r := by
      obtain ⟨c, hc, hcr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hr)
      obtain ⟨N, hN⟩ := hN c (by exact_mod_cast hc)
      refine ⟨N, fun i ↦ (hN i).imp fun s hs ↦ ⟨hs.1, fun x ↦ ?_⟩⟩
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs.2 (mem_univ x))
      exact ⟨y, hy, ((edist_lt_coe.2 (mem_ball.1 hxy)).trans hcr).le⟩
    refine EMetric.totallyBounded_range_iff.2 fun ε hε ↦ ?_
    simpa only [ProbabilityMeasure.edist_toGHPSpace] using
      exists_finite_forall_exists_ghpEDist_lt (M := 1) (fun i ↦ prob_le_one)
        (fun i x y ↦ (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)).trans
          (hC i)) hcov hε.ne'

namespace GHPSpace

/-- **Total boundedness only depends on the carriers**, for a set of classes: a set of the
Gromov–Hausdorff–Prokhorov space is totally bounded exactly when its image in the Gromov–Hausdorff
space, obtained by forgetting the measures, is totally bounded. -/
@[simp]
theorem totallyBounded_image_toGHSpace_iff {t : Set GHPSpace} :
    TotallyBounded (toGHSpace '' t) ↔ TotallyBounded t := by
  simpa only [toGHPSpace_rep, ← toGHSpace_def, Subtype.range_coe, ← image_eq_range] using
    (totallyBounded_range_toGHPSpace_iff (μ := fun p : t ↦ p.val.measure)).symm

/-- The classes whose carriers lie in a totally bounded set of the Gromov–Hausdorff space, with any
probability measures, form a totally bounded set of the Gromov–Hausdorff–Prokhorov space. -/
theorem _root_.TotallyBounded.preimage_toGHSpace {A : Set GHSpace} (hA : TotallyBounded A) :
    TotallyBounded (toGHSpace ⁻¹' A) :=
  totallyBounded_image_toGHSpace_iff.1 (hA.subset (image_preimage_subset _ _))

/-- **Total boundedness criterion.** A set of classes of compact metric probability spaces is
totally bounded if the carriers have uniformly bounded diameters and, for a sequence of radii `r n`
tending to `0`, are covered by at most `N n` balls of radius `r n`. The measures are not
restricted. -/
theorem totallyBounded {t : Set GHPSpace} {C : ℝ} {r : ℕ → ℝ} {N : ℕ → ℕ}
    (hr : Tendsto r atTop (𝓝 0)) (hdiam : ∀ p ∈ t, diam (univ : Set p.Rep) ≤ C)
    (hcov : ∀ p ∈ t, ∀ n, ∃ s : Finset p.Rep, s.card ≤ N n ∧ univ ⊆ ⋃ x ∈ s, ball x (r n)) :
    TotallyBounded t := by
  have h := totallyBounded_range_toGHSpace_of_uniform_finite_cover (fun p : t ↦ p.val.Rep) hr
    (fun p ↦ hdiam p p.property) fun p ↦ hcov p p.property
  simp only [← toGHSpace_def, ← image_eq_range] at h
  exact totallyBounded_image_toGHSpace_iff.1 h

end GHPSpace

end Classes

end TauCeti
