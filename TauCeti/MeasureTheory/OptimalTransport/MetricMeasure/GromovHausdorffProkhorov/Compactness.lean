/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Distance
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.Topology.MetricSpace.GromovHausdorff.Compactness
import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling.Distance

/-!
# Compactness and completeness for the Gromov–Hausdorff–Prokhorov distance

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
(`TauCeti.exists_tendsto_ghpEDist_of_cauchy`). Throughout, the open sets of the spaces `X n` are
measurable, and the limits carry their Borel σ-algebra.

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
-/

public section

open Filter GromovHausdorff MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

section Transfer

variable {X Y : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y]
  [MeasurableSpace Y] {f : X → Y → ℝ≥0∞} {δ : ℝ≥0∞}

/-- If every point of `X` is at cross distance less than `δ` from some point of the separable space
`Y`, such a point can be chosen measurably. -/
theorem IsMetricCoupling.exists_measurable_forall_lt [OpensMeasurableSpace X] [SeparableSpace Y]
    (hf : IsMetricCoupling f) (h : ∀ x, ∃ y, f x y < δ) :
    ∃ T : X → Y, Measurable T ∧ ∀ x, f x (T x) < δ :=
  exists_measurable_forall_mem_of_isOpen (M := fun x ↦ {y | f x y < δ})
    (fun x ↦ isOpen_lt (hf.continuous.comp (.prodMk_right x)) continuous_const) h
    fun y ↦ (isOpen_lt (hf.continuous.comp (.prodMk_left y)) continuous_const).measurableSet

end Transfer

/-- If `X` and `Y` are nonempty compact metric spaces at Gromov–Hausdorff distance less than `δ`,
and the open sets of `X` are measurable, then one measurable map `X → Y` moves every measure on `X`
by at most `2 * δ` for the Gromov–Hausdorff–Prokhorov distance. -/
theorem exists_measurable_forall_ghpEDist_map_le {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y]
    [Nonempty Y] [MeasurableSpace Y] {δ : ℝ≥0∞} (h : ENNReal.ofReal (ghDist X Y) < δ) :
    ∃ T : X → Y, Measurable T ∧ ∀ μ : Measure X, ghpEDist μ (μ.map T) ≤ 2 * δ := by
  rw [ofReal_ghDist_eq_iInf_hausdorffEDist] at h
  obtain ⟨f, hf, hlt⟩ := by simpa only [iInf_lt_iff] using h
  have hC := (isCorrespondence_and_distortion_le_two_mul_of_hausdorffEDist_lt hf hlt).1
  obtain ⟨T, hT, hTlt⟩ := hf.exists_measurable_forall_lt (isCorrespondence_iff.1 hC).1
  refine ⟨T, hT, fun μ ↦ (ghpEDist_le_ghpCost hf _ _).trans ?_⟩
  refine (hf.ghpCost_map_le hT.aemeasurable (.of_forall fun x ↦ (hTlt x).le)).trans ?_
  rw [two_mul]
  gcongr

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

end TauCeti
