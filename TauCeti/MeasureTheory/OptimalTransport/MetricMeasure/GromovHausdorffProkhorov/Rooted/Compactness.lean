/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.MeasureTheory.Measure.Tight.ProperMap
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Compactness
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.TotallyBounded
import TauCeti.Topology.Maps.Proper.CompactClosure
import TauCeti.Topology.UniformSpace.Complete

/-!
# Compactness and tightness for the rooted Gromov–Hausdorff–Prokhorov distance

The compactness properties of the rooted Gromov–Hausdorff–Prokhorov distance follow from those of
the unrooted one, because the roots range over compact spaces. When measured spaces `(X n, μ n)`
converge to `(Y, ν)` for the unrooted distance, each root of `X n` is matched with a point of `Y`,
and compactness of `Y` gives a limit root. In these convergence statements only the limit has to be
compact; for total boundedness, each space of the family has to be totally bounded. Nothing is
assumed on the roots, which need not lie in the supports of the measures.

The first statements are about sequences and indexed families of spaces, with
`TauCeti.rootedGHPEDist` and `TauCeti.ghpEDist`, so that the spaces may be given in any form.

On the space `TauCeti.RootedGHPSpace` of rooted classes, compactness says that the map to
`TauCeti.GHPSpace` that forgets the root is proper. So a set of rooted classes has compact closure
exactly when its set of unrooted classes has (`IsProperMap.isCompact_closure_image_iff`), and the
space of rooted classes is complete because `TauCeti.GHPSpace` is. Forgetting the measure as well
is again a proper map, to Mathlib's Gromov–Hausdorff space. So compactness is read on the carriers,
and, for the Borel σ-algebras, a set of laws of random rooted compact metric probability spaces is
tight exactly when the laws of the carriers are.

## Main results

* `Filter.Tendsto.exists_subseq_tendsto_rootedGHPEDist`: if the unrooted spaces converge to a
  compact one, then any choice of roots converges along a subsequence. So a set of rooted compact
  spaces is relatively compact as soon as the set of unrooted spaces is, among compact spaces.
* `Filter.Tendsto.exists_tendsto_rootedGHPEDist_of_cauchy`: if moreover the rooted spaces form a
  Cauchy sequence, and their open sets are measurable, then they converge. So, for such compact
  spaces, completeness for the unrooted distance gives completeness for the rooted one.
* `TauCeti.forall_exists_finite_rootedGHPEDist_lt_iff`: a family of totally bounded rooted spaces
  with measurable open sets is totally bounded for the rooted distance if and only if it is for the
  unrooted one.
* `TauCeti.exists_finite_forall_exists_rootedGHPEDist_lt`: when open sets are measurable,
  uniform bounds on the distances, the total masses and the covering numbers at every radius give
  total boundedness.
* `TauCeti.RootedGHPSpace.isProperMap_forgetRoot`: forgetting the root is a proper map. In
  particular the preimage of a compact set of classes is compact (`IsCompact.preimage_forgetRoot`).
* `TauCeti.RootedGHPSpace.isProperMap_toGHSpace_forgetRoot`: forgetting the root and the measure is
  a proper map. In particular the rooted classes whose carrier lies in a compact subset of the
  Gromov–Hausdorff space form a compact set (`IsCompact.preimage_toGHSpace_forgetRoot`).
* `TauCeti.isCompact_closure_range_toRootedGHPSpace_of_uniform_finite_cover`: the classes of a
  family of rooted compact metric probability spaces with uniformly bounded diameters and uniform
  finite covers form a set with compact closure, whatever the roots and the measures.
* `TauCeti.RootedGHPSpace.completeSpace`: the space of rooted classes is complete.
* `TauCeti.RootedGHPSpace.isTightMeasureSet_iff`: a set of measures on the space of rooted classes
  is tight if and only if the set of their images on the Gromov–Hausdorff space is.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1: Theorem 2.3 (ii) and Theorem 2.4, p. 4, for completeness and the
  compactness criterion, which are stated there for rooted spaces.
* S. N. Evans, J. Pitman and A. Winter, *Rayleigh processes, real trees, and root growth with
  re-grafting*, Probab. Theory Related Fields 134 (2006), 81–126; arXiv:math/0402293v2, Lemma 2.5,
  p. 13, for the compactness criterion for rooted compact real trees and the rooted
  Gromov–Hausdorff distance.
* H. He and M. Winkel, *Gromov–Hausdorff–Prokhorov convergence of vertex cut-trees of n-leaf
  Galton–Watson trees*, arXiv:1704.00044v1, proof of Theorem 1.5, §2.4, p. 10, for tightness read on
  the carriers.
* See also random-trees-lean v1.0.1, `BGW/MetricMeasure/RootedGHPCompleteness.lean`, for the
  completeness of the rooted class space.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

section Sequence

variable {X : ℕ → Type*} [∀ n, PseudoEMetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
  {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y] [CompactSpace Y]
  {μ : ∀ n, Measure (X n)} {ν : Measure Y}

/-- **Roots converge along a subsequence.** If the measured spaces `(X n, μ n)` converge to `(Y, ν)`
for the Gromov–Hausdorff–Prokhorov distance, with `Y` compact, then for any roots `x n` some root of
`Y` is such that the rooted spaces `(X n, x n, μ n)` converge to the rooted limit along a
subsequence. The whole sequence need not converge, since the roots may oscillate. -/
theorem _root_.Filter.Tendsto.exists_subseq_tendsto_rootedGHPEDist
    (h : Tendsto (fun n ↦ ghpEDist (μ n) ν) atTop (𝓝 0)) (x : ∀ n, X n) :
    ∃ (y : Y) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ rootedGHPEDist (μ (φ n)) ν (x (φ n)) y) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n ↦ 2 * ghpEDist (μ n) ν) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (.inr ENNReal.ofNat_ne_top)
  -- The limit is nonempty, since the spaces approaching it are.
  obtain ⟨n, hn⟩ := (h2.eventually_lt_const ENNReal.zero_lt_top).exists
  have : Nonempty Y := (dense_univ.exists_mem_rootedGHPEDist_lt hn (x n)).nonempty
  choose y hy using fun n ↦ (μ n).exists_rootedGHPEDist_le_two_mul_ghpEDist ν (x n)
  obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq y
  refine ⟨z, φ, hφ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (g := fun _ ↦ 0) (h := fun n ↦ 2 * ghpEDist (μ (φ n)) ν + edist (y (φ n)) z) ?_
    (fun _ ↦ zero_le) fun n ↦ ?_⟩
  · simpa using (h2.comp hφ.tendsto_atTop).add (tendsto_iff_edist_tendsto_0.1 hz)
  · refine ((μ (φ n)).rootedGHPEDist_le_edist_add_add_edist ν _ (x (φ n)) _ (y (φ n))).trans ?_
    rw [edist_self, zero_add]
    exact add_le_add_left (hy (φ n)) _

/-- **Cauchy sequences of rooted spaces.** Let the open sets of the spaces `X n` be measurable. If
the measured spaces `(X n, μ n)` converge to `(Y, ν)` for the Gromov–Hausdorff–Prokhorov distance,
with `Y` compact, and the rooted spaces `(X n, x n, μ n)` form a Cauchy sequence for the rooted
distance, then the latter converge to `(Y, y, ν)` for some root `y` of `Y`. -/
theorem _root_.Filter.Tendsto.exists_tendsto_rootedGHPEDist_of_cauchy
    [∀ n, OpensMeasurableSpace (X n)] (h : Tendsto (fun n ↦ ghpEDist (μ n) ν) atTop (𝓝 0))
    {x : ∀ n, X n}
    (hx : ∀ ε > 0, ∃ N, ∀ m, N ≤ m → ∀ n, N ≤ n → rootedGHPEDist (μ m) (μ n) (x m) (x n) < ε) :
    ∃ y : Y, Tendsto (fun n ↦ rootedGHPEDist (μ n) ν (x n) y) atTop (𝓝 0) := by
  obtain ⟨y, φ, hφ, hy⟩ := h.exists_subseq_tendsto_rootedGHPEDist x
  refine ⟨y, ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hx (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨k, hk, hNk⟩ := ((hy.eventually_lt_const (ENNReal.half_pos hε.ne')).and
    (hφ.tendsto_atTop.eventually_ge_atTop N)).exists
  filter_upwards [eventually_ge_atTop N] with n hn
  calc rootedGHPEDist (μ n) ν (x n) y
      ≤ rootedGHPEDist (μ n) (μ (φ k)) (x n) (x (φ k)) + rootedGHPEDist (μ (φ k)) ν (x (φ k)) y :=
        rootedGHPEDist_triangle _ _ _ _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN n hn _ hNk).le hk.le
    _ = ε := ENNReal.add_halves ε

end Sequence

section Family

variable {ι : Type*} {X : ι → Type*}

/-- **Rooted and unrooted total boundedness.** Consider a family of rooted measured spaces, each of
them totally bounded, for instance compact, and with measurable open sets. For the rooted distance,
finitely many members approximate all members at every scale if and only if this holds for the
unrooted distance, whatever the roots. -/
theorem forall_exists_finite_rootedGHPEDist_lt_iff [∀ i, PseudoEMetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    (hX : ∀ i, TotallyBounded (univ : Set (X i))) (x : ∀ i, X i) :
    (∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ t : Set ι, t.Finite ∧
        ∀ i, ∃ j ∈ t, rootedGHPEDist (μ i) (μ j) (x i) (x j) < ε) ↔
      ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ t : Set ι, t.Finite ∧ ∀ i, ∃ j ∈ t, ghpEDist (μ i) (μ j) < ε := by
  refine ⟨fun h ε hε ↦ (h ε hε).imp fun t ht ↦ ⟨ht.1, fun i ↦ (ht.2 i).imp fun j hj ↦
    ⟨hj.1, (ghpEDist_le_rootedGHPEDist _ _ _ _).trans_lt hj.2⟩⟩, fun h ε hε ↦ ?_⟩
  have hη : ε / 2 / 2 ≠ 0 := by simpa using hε
  obtain ⟨t, ht, hcov⟩ := h (ε / 2 / 2 / 2) (by simpa using hε)
  choose s hs hscov using fun j ↦ EMetric.totallyBounded_iff.1 (hX j) (ε / 2 / 2) hη.bot_lt
  -- Give `i` a label `(j, z)`: a member `j ∈ t` close to `i`, and a point `z` of a finite net of
  -- `X j` that is a good root for the comparison with `i`.
  have key (i : ι) : ∃ p : Σ j, X j, (p.1 ∈ t ∧ p.2 ∈ s p.1) ∧
      rootedGHPEDist (μ i) (μ p.1) (x i) p.2 < ε / 2 := by
    obtain ⟨j, hj, hij⟩ := hcov i
    obtain ⟨y, -, hy⟩ := dense_univ.exists_mem_rootedGHPEDist_lt (r := ε / 2 / 2)
      (ENNReal.mul_lt_of_lt_div' hij) (x i)
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hscov j (mem_univ y))
    refine ⟨⟨j, z⟩, ⟨hj, hz⟩, ?_⟩
    calc rootedGHPEDist (μ i) (μ j) (x i) z
        ≤ edist (x i) (x i) + rootedGHPEDist (μ i) (μ j) (x i) y + edist y z :=
          (μ i).rootedGHPEDist_le_edist_add_add_edist (μ j) _ _ _ _
      _ < ε / 2 / 2 + ε / 2 / 2 := by
          rw [edist_self, zero_add]
          exact ENNReal.add_lt_add hy (Metric.mem_eball.1 hyz)
      _ = ε / 2 := ENNReal.add_halves _
  choose p hp hlt using key
  -- There are finitely many labels, and members with the same label are close.
  have hfin : (range p).Finite :=
    (ht.sigma fun j _ ↦ hs j).subset (range_subset_iff.2 hp)
  have := hfin.to_subtype
  refine ⟨range (rangeSplitting p), finite_range _, fun i ↦ ⟨_, mem_range_self ⟨p i, i, rfl⟩, ?_⟩⟩
  set k := rangeSplitting p ⟨p i, i, rfl⟩
  have hk : p k = p i := apply_rangeSplitting p _
  calc rootedGHPEDist (μ i) (μ k) (x i) (x k)
      ≤ rootedGHPEDist (μ i) (μ (p i).1) (x i) (p i).2 +
          rootedGHPEDist (μ (p i).1) (μ k) (p i).2 (x k) := rootedGHPEDist_triangle _ _ _ _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [rootedGHPEDist_comm (μ (p i).1), ← hk]
        exact ENNReal.add_lt_add (hk ▸ hlt i) (hlt k)
    _ = ε := ENNReal.add_halves ε

/-- **Total boundedness of rooted spaces.** Consider a family of rooted spaces with measurable open
sets and with uniformly bounded distances and total masses, such as rooted compact Borel probability
spaces of uniformly bounded diameters. If for every `r > 0` its members are covered by a uniformly
bounded number of closed balls of radius `r`, then for every `ε > 0` finitely many members are such
that every member is at rooted distance less than `ε` from one of them. Neither the measures nor the
roots are otherwise restricted. -/
theorem exists_finite_forall_exists_rootedGHPEDist_lt [∀ i, PseudoMetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    {M : ℝ≥0} (hM : ∀ i, μ i univ ≤ M) {C : ℝ} (hC : ∀ i (x y : X i), dist x y ≤ C)
    (hN : ∀ r : ℝ≥0∞, r ≠ 0 → ∃ N : ℕ, ∀ i, ∃ s : Finset (X i),
      s.card ≤ N ∧ ∀ x, ∃ y ∈ s, edist x y ≤ r)
    (x : ∀ i, X i) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ t : Set ι, t.Finite ∧ ∀ i, ∃ j ∈ t, rootedGHPEDist (μ i) (μ j) (x i) (x j) < ε := by
  refine (forall_exists_finite_rootedGHPEDist_lt_iff (fun i ↦ ?_) x).2
    (fun δ hδ ↦ exists_finite_forall_exists_ghpEDist_lt hM hC hN hδ) ε hε
  refine EMetric.totallyBounded_iff.2 fun δ hδ ↦ ?_
  obtain ⟨r, hr, hrδ⟩ := exists_between hδ
  obtain ⟨N, hN⟩ := hN r hr.ne'
  obtain ⟨s, -, hs⟩ := hN i
  refine ⟨s, s.finite_toSet, fun y _ ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := hs y
  exact mem_iUnion₂.2 ⟨z, hz, Metric.mem_eball.2 (hyz.trans_lt hrδ)⟩

end Family

section Classes

/-- **Compactness is inherited from the unrooted classes.** The rooted classes whose unrooted class
lies in a compact set form a compact set, with no condition on the roots. -/
theorem _root_.IsCompact.preimage_forgetRoot {A : Set GHPSpace} (hA : IsCompact A) :
    IsCompact (RootedGHPSpace.forgetRoot ⁻¹' A) := by
  refine isCompact_iff_isSeqCompact.2 fun p hp ↦ ?_
  obtain ⟨q, hq, φ, hφ, h⟩ := hA.tendsto_subseq hp
  have hlim : Tendsto (fun n ↦ ghpEDist ((p (φ n)).measure : Measure (p (φ n)).Rep)
      (q.measure : Measure q.Rep)) atTop (𝓝 0) := by
    simpa only [← ProbabilityMeasure.edist_toGHPSpace, ← RootedGHPSpace.forgetRoot_def,
      GHPSpace.toGHPSpace_rep, Function.comp_apply] using tendsto_iff_edist_tendsto_0.1 h
  obtain ⟨y, ψ, hψ, hy⟩ := hlim.exists_subseq_tendsto_rootedGHPEDist fun n ↦ (p (φ n)).root
  refine ⟨toRootedGHPSpace q.Rep y q.measure, by simpa using hq, φ ∘ ψ, hφ.comp hψ,
    tendsto_iff_edist_tendsto_0.2 ?_⟩
  simpa only [← edist_toRootedGHPSpace, RootedGHPSpace.toRootedGHPSpace_rep, Function.comp_apply]
    using hy

/-- **Forgetting the root is a proper map** to the Gromov–Hausdorff–Prokhorov space. In particular,
a set of rooted classes has compact closure exactly when its set of unrooted classes has
(`IsProperMap.isCompact_closure_image_iff`). -/
theorem RootedGHPSpace.isProperMap_forgetRoot : IsProperMap RootedGHPSpace.forgetRoot :=
  isProperMap_iff_isCompact_preimage.2
    ⟨RootedGHPSpace.continuous_forgetRoot, fun _ ↦ .preimage_forgetRoot⟩

/-- **Compactness is read on the carriers.** The classes of rooted compact metric probability spaces
whose carrier lies in a compact subset of the Gromov–Hausdorff space form a compact set, with no
condition on the roots and the probability measures. -/
theorem _root_.IsCompact.preimage_toGHSpace_forgetRoot {A : Set GromovHausdorff.GHSpace}
    (hA : IsCompact A) : IsCompact ((fun p : RootedGHPSpace ↦ p.forgetRoot.toGHSpace) ⁻¹' A) :=
  hA.preimage_toGHSpace.preimage_forgetRoot

/-- **Forgetting the root and the measure is a proper map** to the Gromov–Hausdorff space. In
particular, a set of rooted classes has compact closure exactly when its set of carriers has
(`IsProperMap.isCompact_closure_image_iff`). -/
theorem RootedGHPSpace.isProperMap_toGHSpace_forgetRoot :
    IsProperMap fun p : RootedGHPSpace ↦ p.forgetRoot.toGHSpace :=
  GHPSpace.isProperMap_toGHSpace.comp RootedGHPSpace.isProperMap_forgetRoot

/-- **The compactness criterion for rooted classes.** The classes of a family of rooted compact
metric probability spaces have compact closure in the rooted Gromov–Hausdorff–Prokhorov space if the
diameters are uniformly bounded and the carriers have uniform finite covers by balls at each radius
of a sequence tending to zero. The roots and the probability measures are arbitrary. -/
theorem isCompact_closure_range_toRootedGHPSpace_of_uniform_finite_cover {ι : Type*}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] (x : ∀ i, X i)
    (μ : ∀ i, ProbabilityMeasure (X i)) {D : ℝ} {r : ℕ → ℝ} {N : ℕ → ℕ}
    (hr : Tendsto r atTop (𝓝 0)) (hdiam : ∀ i, Metric.diam (univ : Set (X i)) ≤ D)
    (hcover : ∀ i n, ∃ C : Finset (X i), C.card ≤ N n ∧ univ ⊆ ⋃ z ∈ C, Metric.ball z (r n)) :
    IsCompact (closure (range fun i ↦ toRootedGHPSpace (X i) (x i) (μ i))) := by
  have (i : ι) : Nonempty (X i) := ⟨x i⟩
  rw [← RootedGHPSpace.isProperMap_forgetRoot.isCompact_closure_image_iff, ← range_comp]
  simpa only [Function.comp_def, RootedGHPSpace.forgetRoot_toRootedGHPSpace] using
    isCompact_closure_range_toGHPSpace_of_uniform_finite_cover μ hr hdiam hcover

/-- **The rooted Gromov–Hausdorff–Prokhorov space is complete.** -/
instance RootedGHPSpace.completeSpace : CompleteSpace RootedGHPSpace :=
  RootedGHPSpace.isProperMap_forgetRoot.completeSpace_of_uniformContinuous
    RootedGHPSpace.lipschitzWith_forgetRoot.uniformContinuous

/-- **Tightness is read on the carriers.** Let the Gromov–Hausdorff space carry its Borel σ-algebra.
A set of measures on the rooted Gromov–Hausdorff–Prokhorov space, for instance of laws of random
rooted compact metric probability spaces, is tight if and only if the set of their images on the
Gromov–Hausdorff space, the laws of the carriers, is tight. There is no condition on the roots and
the probability measures of these spaces. -/
theorem RootedGHPSpace.isTightMeasureSet_iff {_ : MeasurableSpace GromovHausdorff.GHSpace}
    [BorelSpace GromovHausdorff.GHSpace] {S : Set (Measure RootedGHPSpace)} :
    IsTightMeasureSet S ↔
      IsTightMeasureSet (Measure.map (fun p ↦ p.forgetRoot.toGHSpace) '' S) :=
  RootedGHPSpace.isProperMap_toGHSpace_forgetRoot.isTightMeasureSet_image_map_iff.symm

end Classes

end TauCeti
