/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.MeasureTheory.Measure.Tight.ProperMap
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.Topology.Maps.Proper.CompactClosure
import TauCeti.Topology.MetricSpace.GromovHausdorff.Compactness

/-!
# Compactness, completeness and tightness for the Gromov–Hausdorff–Prokhorov distance

For probability measures on compact metric spaces, compactness for the Gromov–Hausdorff–Prokhorov
distance is inherited from the carriers. If compact metric spaces `X n` converge to a compact metric
space `Y` in the Gromov–Hausdorff sense, then any probability measures `μ n` on them have a
subsequence converging, together with the carriers, to some probability measure on `Y`
(`TauCeti.exists_subseq_tendsto_ghpEDist_of_tendsto_ghDist`). Hence a sequence of compact metric
probability spaces has a convergent subsequence as soon as its carriers lie in a compact subset of
Mathlib's Gromov–Hausdorff space (`IsCompact.exists_subseq_tendsto_ghpEDist`), for instance when
they have uniformly bounded diameters and uniform finite covers
(`TauCeti.exists_subseq_tendsto_ghpEDist_of_uniform_finite_cover`).

Since the distance dominates the Gromov–Hausdorff distance of the carriers, completeness follows:
every Cauchy sequence of compact metric probability spaces converges to one
(`TauCeti.exists_tendsto_ghpEDist_of_cauchy`). In these results the open sets of the spaces `X n`
are measurable, and the limits carry their Borel σ-algebra.

On the space `TauCeti.GHPSpace` of classes, compactness says that the map to the Gromov–Hausdorff
space that forgets the measure is proper (`TauCeti.GHPSpace.isProperMap_toGHSpace`): the preimage of
a compact set is compact (`IsCompact.preimage_toGHSpace`). So a set of classes has compact closure
exactly when its set of carriers has, and a covering criterion follows
(`TauCeti.isCompact_closure_range_toGHPSpace_of_uniform_finite_cover`). Likewise, for the Borel
σ-algebras, a set of laws of random compact metric probability spaces is tight exactly when the laws
of the carriers are (`TauCeti.GHPSpace.isTightMeasureSet_iff`). Moreover `TauCeti.GHPSpace` is a
complete metric space.

The argument moves measures between nearby carriers. Let `X` and `Y` be compact, with measurable
open sets on `X`. If the Hausdorff term of a metric coupling `f` is less than `δ`, there is a
measurable `T : X → Y` with `f x (T x) < δ` for every `x`
(`TauCeti.IsMetricCoupling.exists_measurable_forall_lt`), and the coupling compares each measure
`μ` on `X` with its image `μ.map T` at cost at most its Hausdorff term plus `δ`
(`TauCeti.IsMetricCoupling.ghpCost_map_le`). The images of the measures `μ n` all live on the
compact space `Y`, where probability measures are weakly compact.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, Theorems 2.3 (ii) and 2.4, p. 4, with proofs in §4.2, pp. 9–10, for
  finite measures.
* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781, arXiv:0712.3688v2, Proposition 8, p. 42: completeness, and relative compactness
  read on the carriers.
* H. He and M. Winkel, *Gromov–Hausdorff–Prokhorov convergence of vertex cut-trees of n-leaf
  Galton–Watson trees*, arXiv:1704.00044v1, proof of Theorem 1.5, §2.4, p. 10, for tightness read on
  the carriers.
* See also random-trees-lean v1.0.1, `BGW/MetricMeasure/GHPCompactness.lean`,
  `MeasuredGHSpace.isCompact_preimage_underlyingGH`, and `BGW/MetricMeasure/GHPTightness.lean`,
  `MeasuredGHSpace.isTightMeasureSet_map_underlyingGH_iff`, for the same two results on classes in
  another representation.
-/

public section

open Filter GromovHausdorff MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TauCeti

section Sequences

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
  [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)]

/-- **Convergence of the carriers gives convergent subsequences.** If nonempty compact metric
spaces with measurable open sets converge to a nonempty compact Borel metric space `Y` in the
Gromov–Hausdorff sense, then any probability measures on them converge, along a subsequence, to
some probability measure on `Y`, not necessarily of full support, in the
Gromov–Hausdorff–Prokhorov sense. -/
theorem exists_subseq_tendsto_ghpEDist_of_tendsto_ghDist [∀ n, Nonempty (X n)] {Y : Type*}
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
    (h : Tendsto (fun n ↦ ghDist (X n) Y) atTop (𝓝 0)) :
    ∃ (ν : ProbabilityMeasure Y) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ ghpEDist (μ (φ n)) (ν : Measure Y)) atTop (𝓝 0) := by
  -- Move `μ n` to a probability measure `ν n` on `Y` at vanishing distance from it.
  have hδ (n : ℕ) : ENNReal.ofReal (ghDist (X n) Y) <
      ENNReal.ofReal (ghDist (X n) Y) + (n : ℝ≥0∞)⁻¹ :=
    ENNReal.lt_add_right ENNReal.ofReal_ne_top (by simp)
  choose T hT hle using fun n ↦ exists_measurable_forall_ghpEDist_map_le (hδ n)
  let ν (n : ℕ) : ProbabilityMeasure Y :=
    ⟨(μ n).map (T n), (Measure.isProbabilityMeasure_map_iff (hT n).aemeasurable).2 inferInstance⟩
  have hν : Tendsto (fun n ↦ ghpEDist (μ n) (ν n : Measure Y)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * (ENNReal.ofReal (ghDist (X n) Y) + (n : ℝ≥0∞)⁻¹))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul
        ((ENNReal.tendsto_ofReal h).add ENNReal.tendsto_inv_nat_nhds_zero)
        (.inr ENNReal.ofNat_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun n ↦ hle n (μ n)
  -- Probability measures on `Y` are weakly compact, and the Lévy–Prokhorov distance metrizes
  -- weak convergence.
  obtain ⟨ν₀, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq ν
  have hLP : Tendsto (fun n ↦ levyProkhorovEDist (ν (φ n) : Measure Y) ν₀) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, LevyProkhorov.edist_probabilityMeasure_def] using
      tendsto_iff_edist_tendsto_0.1
        ((LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto ν₀).comp hlim)
  refine ⟨ν₀, φ, hφ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hν.comp hφ.tendsto_atTop).add hLP) (fun _ ↦ zero_le) fun n ↦ ?_⟩
  exact (ghpEDist_triangle _ (ν (φ n) : Measure Y) _).trans
    (add_le_add le_rfl (ghpEDist_le_levyProkhorovEDist _ _))

/-- **Compactness is inherited from the carriers.** If the carriers of a sequence of compact metric
probability spaces with measurable open sets lie in a compact set `A` of the Gromov–Hausdorff space,
a subsequence converges in the Gromov–Hausdorff–Prokhorov sense to a compact Borel metric
probability space whose carrier lies in `A`. -/
theorem _root_.IsCompact.exists_subseq_tendsto_ghpEDist [∀ n, Nonempty (X n)] {A : Set GHSpace}
    (hA : IsCompact A) (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
    (hX : ∀ n, toGHSpace (X n) ∈ A) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (ν : ProbabilityMeasure Y) (φ : ℕ → ℕ),
      toGHSpace Y ∈ A ∧ StrictMono φ ∧
        Tendsto (fun n ↦ ghpEDist (μ (φ n)) (ν : Measure Y)) atTop (𝓝 0) := by
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hA.tendsto_subseq hX
  let : MeasurableSpace a.Rep := borel a.Rep
  have : BorelSpace a.Rep := ⟨rfl⟩
  have hgh : Tendsto (fun n ↦ ghDist (X (φ n)) a.Rep) atTop (𝓝 0) := by
    simpa only [ghDist, a.toGHSpace_rep, Function.comp_apply] using
      tendsto_iff_dist_tendsto_zero.1 hlim
  obtain ⟨ν, ψ, hψ, hν⟩ := exists_subseq_tendsto_ghpEDist_of_tendsto_ghDist (fun n ↦ μ (φ n)) hgh
  exact ⟨a.Rep, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ν,
    φ ∘ ψ, a.toGHSpace_rep.symm ▸ ha, hφ.comp hψ, hν⟩

/-- **The compactness criterion.** A sequence of compact metric probability spaces with measurable
open sets, with uniformly bounded diameters, and with uniform finite covers by balls at each radius
of a sequence tending to zero, has a subsequence converging in the
Gromov–Hausdorff–Prokhorov sense to a compact Borel metric probability space. The probability
measures are arbitrary. -/
theorem exists_subseq_tendsto_ghpEDist_of_uniform_finite_cover
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)] {D : ℝ} {r : ℕ → ℝ} {N : ℕ → ℕ}
    (hr : Tendsto r atTop (𝓝 0)) (hdiam : ∀ n, diam (univ : Set (X n)) ≤ D)
    (hcover : ∀ n k, ∃ C : Finset (X n), C.card ≤ N k ∧ univ ⊆ ⋃ z ∈ C, ball z (r k)) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (ν : ProbabilityMeasure Y) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n ↦ ghpEDist (μ (φ n)) (ν : Measure Y)) atTop (𝓝 0) := by
  have (n : ℕ) : Nonempty (X n) := nonempty_of_isProbabilityMeasure (μ n)
  obtain ⟨Y, _, _, _, _, _, ν, φ, -, hφ, h⟩ :=
    (isCompact_closure_range_toGHSpace_of_uniform_finite_cover X hr hdiam
      hcover).exists_subseq_tendsto_ghpEDist μ fun n ↦ subset_closure (mem_range_self n)
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, ν, φ, hφ, h⟩

/-- **Completeness.** Every sequence of compact metric probability spaces with measurable open
sets that is Cauchy for the Gromov–Hausdorff–Prokhorov distance converges to a compact Borel
metric probability space. The limit is unique up to measured isometry, by
`Filter.Tendsto.areMeasuredIsometric`. -/
theorem exists_tendsto_ghpEDist_of_cauchy (μ : ∀ n, Measure (X n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (h : ∀ ε > 0, ∃ N, ∀ m, N ≤ m → ∀ n, N ≤ n → ghpEDist (μ m) (μ n) < ε) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (ν : ProbabilityMeasure Y),
      Tendsto (fun n ↦ ghpEDist (μ n) (ν : Measure Y)) atTop (𝓝 0) := by
  have (n : ℕ) : Nonempty (X n) := nonempty_of_isProbabilityMeasure (μ n)
  -- The carriers form a Cauchy sequence in the complete Gromov–Hausdorff space.
  have hgh : CauchySeq fun n ↦ toGHSpace (X n) := by
    refine EMetric.cauchySeq_iff.2 fun ε hε ↦ (h ε hε).imp fun N hN m hm n hn ↦ ?_
    simpa only [edist_dist, ghDist] using
      (ofReal_ghDist_le_ghpEDist (μ m) (μ n)).trans_lt (hN m hm n hn)
  obtain ⟨Y, _, _, _, _, _, ν, φ, -, hφ, hν⟩ :=
    (hgh.totallyBounded_range.closure.isCompact_of_isClosed
      isClosed_closure).exists_subseq_tendsto_ghpEDist μ
        fun n ↦ subset_closure (mem_range_self n)
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, ν,
    ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
  -- A Cauchy sequence follows its convergent subsequence.
  obtain ⟨N, hN⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨k, hk, hkN⟩ := ((ENNReal.tendsto_nhds_zero.1 hν _ (ENNReal.half_pos hε.ne')).and
    (hφ.tendsto_atTop.eventually_ge_atTop N)).exists
  filter_upwards [eventually_ge_atTop N] with n hn
  calc ghpEDist (μ n) (ν : Measure Y)
      ≤ ghpEDist (μ n) (μ (φ k)) + ghpEDist (μ (φ k)) (ν : Measure Y) := ghpEDist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN n hn _ hkN).le hk
    _ = ε := ENNReal.add_halves ε

end Sequences

section Classes

/-- **Compactness is read on the carriers.** The classes of compact metric probability spaces whose
carrier lies in a compact subset of the Gromov–Hausdorff space form a compact set, with no condition
on the probability measures. -/
theorem _root_.IsCompact.preimage_toGHSpace {A : Set GHSpace} (hA : IsCompact A) :
    IsCompact (GHPSpace.toGHSpace ⁻¹' A) := by
  refine isCompact_iff_isSeqCompact.2 fun p hp ↦ ?_
  obtain ⟨Y, _, _, _, _, _, ν, φ, hY, hφ, h⟩ :=
    hA.exists_subseq_tendsto_ghpEDist (fun n ↦ ((p n).measure : Measure (p n).Rep))
      fun n ↦ (p n).toGHSpace_def ▸ hp n
  refine ⟨toGHPSpace Y ν, by simpa using hY, φ, hφ, tendsto_iff_edist_tendsto_0.2 ?_⟩
  simpa only [← ProbabilityMeasure.edist_toGHPSpace, GHPSpace.toGHPSpace_rep, Function.comp_apply]
    using h

/-- **Forgetting the measure is a proper map** to the Gromov–Hausdorff space. In particular, a set
of classes has compact closure exactly when its set of carriers has
(`IsProperMap.isCompact_closure_image_iff`). -/
theorem GHPSpace.isProperMap_toGHSpace : IsProperMap GHPSpace.toGHSpace :=
  isProperMap_iff_isCompact_preimage.2 ⟨GHPSpace.continuous_toGHSpace, fun _ ↦ .preimage_toGHSpace⟩

/-- **The compactness criterion for classes.** The classes of a family of compact metric probability
spaces have compact closure in the Gromov–Hausdorff–Prokhorov space if the diameters are uniformly
bounded and the carriers have uniform finite covers by balls at each radius of a sequence tending to
zero. The probability measures are arbitrary. -/
theorem isCompact_closure_range_toGHPSpace_of_uniform_finite_cover {ι : Type*} {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] (μ : ∀ i, ProbabilityMeasure (X i))
    {D : ℝ} {r : ℕ → ℝ} {N : ℕ → ℕ} (hr : Tendsto r atTop (𝓝 0))
    (hdiam : ∀ i, diam (univ : Set (X i)) ≤ D)
    (hcover : ∀ i n, ∃ C : Finset (X i), C.card ≤ N n ∧ univ ⊆ ⋃ z ∈ C, ball z (r n)) :
    IsCompact (closure (range fun i ↦ toGHPSpace (X i) (μ i))) := by
  rw [← GHPSpace.isProperMap_toGHSpace.isCompact_closure_image_iff, ← range_comp]
  simpa only [Function.comp_def, ProbabilityMeasure.toGHSpace_toGHPSpace] using
    isCompact_closure_range_toGHSpace_of_uniform_finite_cover X hr hdiam hcover

/-- **The Gromov–Hausdorff–Prokhorov space is complete.** -/
instance : CompleteSpace GHPSpace := by
  refine EMetric.complete_of_cauchySeq_tendsto fun p hp ↦ ?_
  obtain ⟨Y, _, _, _, _, ν, h⟩ :=
    exists_tendsto_ghpEDist_of_cauchy (fun n ↦ ((p n).measure : Measure (p n).Rep)) <| by
      simpa only [← ProbabilityMeasure.edist_toGHPSpace, GHPSpace.toGHPSpace_rep] using
        EMetric.cauchySeq_iff.1 hp
  have : Nonempty Y := ν.nonempty
  refine ⟨toGHPSpace Y ν, tendsto_iff_edist_tendsto_0.2 ?_⟩
  simpa only [← ProbabilityMeasure.edist_toGHPSpace, GHPSpace.toGHPSpace_rep] using h

/-- **Tightness is read on the carriers.** Let the Gromov–Hausdorff space carry its Borel σ-algebra.
A set of measures on the Gromov–Hausdorff–Prokhorov space, for instance of laws of random compact
metric probability spaces, is tight if and only if the set of their images on the Gromov–Hausdorff
space, the laws of the carriers, is tight. -/
theorem GHPSpace.isTightMeasureSet_iff {_ : MeasurableSpace GHSpace} [BorelSpace GHSpace]
    {S : Set (Measure GHPSpace)} :
    IsTightMeasureSet S ↔ IsTightMeasureSet (Measure.map GHPSpace.toGHSpace '' S) :=
  GHPSpace.isProperMap_toGHSpace.isTightMeasureSet_image_map_iff.symm

end Classes

end TauCeti
