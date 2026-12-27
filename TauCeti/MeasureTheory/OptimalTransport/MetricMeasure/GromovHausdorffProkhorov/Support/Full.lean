/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Support.Convergence

import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.CommonSpace

/-!
# Gromov–Hausdorff–Prokhorov convergence and measures of full support

The Gromov–Hausdorff–Prokhorov distance compares the whole carriers of two metric probability
spaces, while measured Gromov–Hausdorff convergence on supports
(`TauCeti.TendstoMeasuredGHOnSupports`) sees a space only through the support of its measure. This
file shows that the two convergences agree for measures of full support, and that one implication
needs much less.

* If all the measures have full support and the limit space is separable, the two convergences are
  equivalent (`TauCeti.tendsto_ghpEDist_zero_iff_of_support_eq_univ`). For compact spaces this is an
  equivalence with convergence in `TauCeti.GHPSpace`
  (`TauCeti.tendsto_toGHPSpace_iff_of_support_eq_univ`).
* If only the limit measure has full support, on a totally bounded space, then
  Gromov–Hausdorff–Prokhorov convergence still implies convergence on supports
  (`Filter.Tendsto.tendstoMeasuredGHOnSupports`). So finitely supported approximations of a compact
  space whose measure has full support also approximate it by their supports.

In general neither convergence implies the other; see
`TauCeti.exists_tendsto_toGHPSpace_not_tendstoMeasuredGHOnSupports` and
`TauCeti.exists_tendstoMeasuredGHOnSupports_not_tendsto_toGHPSpace`.

## References

* H. He and M. Winkel, *Gromov–Hausdorff–Prokhorov convergence of vertex cut-trees of n-leaf
  Galton–Watson trees*, arXiv:1704.00044v1, Appendix A, pp. 19–20, for the comparison of whole
  carriers with supports.
-/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

universe u

namespace TauCeti

section Spaces

variable {X : ℕ → Type u} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
  [∀ n, OpensMeasurableSpace (X n)] {Y : Type u} [MetricSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {μ : ∀ n, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y}

/-- **For measures of full support, Gromov–Hausdorff–Prokhorov convergence is measured
Gromov–Hausdorff convergence on supports.** The carriers are metric spaces whose open sets are
measurable, and the carrier of the limit is separable; no compactness is assumed. -/
theorem tendsto_ghpEDist_zero_iff_of_support_eq_univ [TopologicalSpace.SeparableSpace Y]
    (hμ : ∀ n, (μ n : Measure (X n)).support = univ) (hν : (ν : Measure Y).support = univ) :
    Tendsto (fun n ↦ ghpEDist (μ n : Measure (X n)) (ν : Measure Y)) atTop (𝓝 0) ↔
      TendstoMeasuredGHOnSupports μ ν := by
  rw [tendsto_ghpEDist_zero_iff_exists_isometry, tendstoMeasuredGHOnSupports_iff_tendsto_map]
  simp only [hμ, hν, image_univ]

/-- **Gromov–Hausdorff–Prokhorov convergence to a space whose measure has full support implies
measured Gromov–Hausdorff convergence on supports.** The carriers are metric spaces whose open sets
are measurable, and the limit space `Y` is totally bounded, for instance compact. The measures `μ n`
need not have full support; the spaces `X n` are hereditarily Lindelöf, for instance separable, so
that each `μ n` is carried by its support. -/
theorem _root_.Filter.Tendsto.tendstoMeasuredGHOnSupports
    [∀ n, HereditarilyLindelofSpace (X n)]
    (h : Tendsto (fun n ↦ ghpEDist (μ n : Measure (X n)) (ν : Measure Y)) atTop (𝓝 0))
    (hY : TotallyBounded (univ : Set Y)) (hν : (ν : Measure Y).support = univ) :
    TendstoMeasuredGHOnSupports μ ν := by
  have : TopologicalSpace.SeparableSpace Y :=
    TopologicalSpace.isSeparable_univ_iff.1 hY.isSeparable
  obtain ⟨W, _, _, _, φ, ψ, hφ, hψ, hH, hμν⟩ := tendsto_ghpEDist_zero_iff_exists_isometry.1 h
  refine tendstoMeasuredGHOnSupports_iff_tendsto_map.2
    ⟨W, inferInstance, inferInstance, inferInstance, φ, ψ, hφ, hψ, ?_, hμν⟩
  rw [hν, image_univ]
  -- The images of the carriers `X n` approach that of `Y`, and by weak convergence the images of
  -- the supports approach each of its points.
  refine TotallyBounded.tendsto_hausdorffEDist_of_tendsto_infEDist
    (image_univ ▸ hY.image hψ.uniformContinuous)
    (.of_forall fun n ↦ image_subset_range _ _) hH ?_
  rintro _ ⟨y, rfl⟩
  have hne (n : ℕ) : (φ n '' (μ n : Measure (X n)).support).Nonempty :=
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)).image (φ n)
  refine (ENNReal.tendsto_toReal_zero_iff fun n ↦ infEDist_ne_top (hne n)).1 ?_
  simpa only [infDist] using tendsto_infDist_support μ ν hφ hψ hμν (hν ▸ mem_univ y)

end Spaces

section Classes

variable {X : ℕ → Type u} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)]
  [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)] {Y : Type u} [MetricSpace Y]
  [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : ∀ n, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y}

/-- **For measures of full support on compact spaces, convergence in the Gromov–Hausdorff–Prokhorov
space is measured Gromov–Hausdorff convergence on supports.** -/
theorem tendsto_toGHPSpace_iff_of_support_eq_univ
    (hμ : ∀ n, (μ n : Measure (X n)).support = univ) (hν : (ν : Measure Y).support = univ) :
    Tendsto (fun n ↦ toGHPSpace (X n) (μ n)) atTop (𝓝 (toGHPSpace Y ν)) ↔
      TendstoMeasuredGHOnSupports μ ν :=
  tendsto_toGHPSpace_iff_tendsto_ghpEDist.trans
    (tendsto_ghpEDist_zero_iff_of_support_eq_univ hμ hν)

end Classes

end TauCeti
