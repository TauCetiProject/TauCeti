/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Strong
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Holder
import TauCeti.Analysis.Holder.Jet.Bounds

/-!
# The Christoffel symbols of a strong metric of class `C^{1,α}`

Let `g` be a strong nondegenerate metric of class `C^k`, `k ≥ 1`, of any signature, on a manifold
modelled on a real Banach space, possibly with boundary or corners. In the chart at a point `a`,
the Levi-Civita connection of `g` is the derivative of the chart representative of a vector field
corrected by the Christoffel symbols `christoffelSecondKindWithin (g.chartMetric a) (range I)` of
the chart metric
(`TauCeti.Manifold.ContMDiffNondegenerateMetric.continuousLinearMapAt_chartLeviCivitaConnection`).

This file shows that these coefficients have the Hölder regularity of the first derivative of the
metric, measured by the local Hölder classes
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocallyCkHolder`: if `g` is `C^{1,α}` near `x`,
with `0 < α ≤ 1`, then in every chart around `x` its Christoffel symbols are `α`-Hölder near the
chart point of `x`, within the range of the model. In particular the Christoffel symbols of a
strong metric of class `C^{1,1}_loc` are locally Lipschitz on the target of every chart. This is
the hypothesis under which the geodesic equation `c'' + Γ(c', c') = 0` has unique solutions, by
the Picard–Lindelöf theorem.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `isLocallyCkHolderAt_one_iff_exists_holderOnWith_fderivWithin_chartMetric`: a metric of class
  `C^k`, `k ≥ 1`, is `C^{1,α}` near `x` exactly when the derivative of its chart metric within
  `range I` is `α`-Hölder near the chart point of `x`, in any chart around `x`.
* `IsLocallyCkHolderAt.exists_holderOnWith_christoffelSecondKindWithin_chartMetric`: the
  Christoffel symbols of a metric that is `C^{1,α}` near `x`, with `g x` invertible, are `α`-Hölder
  near the chart point of `x`, in every chart around `x`.
* `IsLocallyCkHolderAt.exists_lipschitzOnWith_christoffelSecondKindWithin_chartMetric` and
  `IsLocallyCkHolder.locallyLipschitzOn_christoffelSecondKindWithin_chartMetric`: the Christoffel
  symbols of a metric of class `C^{1,1}` are Lipschitz near a point where its value is invertible,
  and those of a strong metric of class `C^{1,1}_loc` are locally Lipschitz in every chart.

## References

* M. Bruveris, *Riemannian geometry for shape analysis and computational anatomy*,
  arXiv:1807.11290, §2.3, formula (1), and §2.5: the Christoffel symbols of a strong metric on a
  Banach manifold, and the geodesic equation in a chart.
-/

public section

open Filter Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

-- Use the canonical bilinear-space instances cached for jet regularity: synthesizing the metric on
-- the operator space where the derivative of the chart metric lives fails otherwise.
attribute [local instance] christoffelBilinearNormedAddCommGroup christoffelBilinearNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {α : ℝ≥0} {a x : M}

/-- **The `C^{1,α}` condition in a chart.** For a metric of class `C^k` with `k ≥ 1`, and `α ≤ 1`,
the metric is `C^{1,α}` near `x` exactly when the derivative within `range I` of the chart metric
at `a` is `α`-Hölder on a neighbourhood of the chart point of `x` within `range I`, for any `a`
whose preferred chart contains `x`. -/
theorem isLocallyCkHolderAt_one_iff_exists_holderOnWith_fderivWithin_chartMetric (hk : 1 ≤ k)
    (hα : α ≤ 1) (hx : x ∈ (extChartAt I a).source) :
    g.IsLocallyCkHolderAt 1 α x ↔ ∃ C : ℝ≥0, ∃ t ∈ 𝓝[range I] extChartAt I a x,
      HolderOnWith C α (fderivWithin ℝ (g.chartMetric a) (range I)) t := by
  -- Within `range I`, the first iterated derivative is the derivative, up to an isometry.
  have key {C : ℝ≥0} {t : Set E} (ht : t ⊆ range I) :
      HolderOnWith C α (iteratedFDerivWithin ℝ 1 (g.chartMetric a) (range I)) t ↔
        HolderOnWith C α (fderivWithin ℝ (g.chartMetric a) (range I)) t :=
    (holderOnWith_iteratedFDerivWithin_succ_iff (j := 0) I.uniqueDiffOn ht).trans
      holderOnWith_iteratedFDerivWithin_zero_iff
  rw [g.isLocallyCkHolderAt_iff_exists_mem_nhds_of_mem_source (by exact_mod_cast hk) hα hx]
  constructor
  · rintro ⟨K, hK, C, hC⟩
    exact ⟨C, K ∩ range I, inter_mem (mem_nhdsWithin_of_mem_nhds hK) self_mem_nhdsWithin,
      (key inter_subset_right).1 hC⟩
  · rintro ⟨C, t, ht, hC⟩
    obtain ⟨K, hK, hKt⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ht
    exact ⟨K, hK, C, (key inter_subset_right).2 (hC.mono hKt)⟩

variable [CompleteSpace E] {g}

/-- **The Christoffel symbols of a `C^{1,α}` metric are `α`-Hölder.** Let `g` be a metric of class
`C^k`, `k ≥ 1`, on a manifold modelled on a Banach space, let `g` be `C^{1,α}` near `x`, for
`0 < α ≤ 1`, and let `g x` be invertible, as it is for a strong metric. In the chart at any `a`
whose domain contains `x`, the Christoffel symbols within `range I` of the chart metric, which are
the coefficients of the Levi-Civita connection of a strong metric in that chart
(`continuousLinearMapAt_chartLeviCivitaConnection`), are `α`-Hölder on a neighbourhood of the
chart point of `x` within `range I`. -/
theorem IsLocallyCkHolderAt.exists_holderOnWith_christoffelSecondKindWithin_chartMetric
    (h : g.IsLocallyCkHolderAt 1 α x) (hk : 1 ≤ k) (hinv : (g x).IsInvertible) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hx : x ∈ (extChartAt I a).source) :
    ∃ C : ℝ≥0, ∃ u ∈ 𝓝[range I] extChartAt I a x,
      HolderOnWith C α (christoffelSecondKindWithin (g.chartMetric a) (range I)) u := by
  obtain ⟨C, t, ht, hC⟩ :=
    (g.isLocallyCkHolderAt_one_iff_exists_holderOnWith_fderivWithin_chartMetric hk hα₁ hx).1 h
  have hz := (extChartAt I a).map_source hx
  -- At the chart point of `x`, the chart metric is the invertible value `g x` read in the chart.
  have hinv' : (g.chartMetric a (extChartAt I a x)).IsInvertible :=
    g.isInvertible_chartMetric hz (by rwa [(extChartAt I a).left_inv hx])
  exact exists_holderOnWith_christoffelSecondKindWithin I.convex_range
    (extChartAt_target_subset_range a hz) (g.contDiffWithinAt_chartMetric (n := 1) hk hx) hinv'
    hα₀ hα₁ ht hC

/-- **The Christoffel symbols of a `C^{1,1}` metric are Lipschitz near a point.** Let `g` be a
metric of class `C^k`, `k ≥ 1`, on a manifold modelled on a Banach space, let `g` be `C^{1,1}` near
`x`, and let `g x` be invertible, as it is for a strong metric. In the chart at any `a` whose domain
contains `x`, the Christoffel symbols within `range I` of the chart metric are Lipschitz on a
neighbourhood of the chart point of `x` within `range I`. -/
theorem IsLocallyCkHolderAt.exists_lipschitzOnWith_christoffelSecondKindWithin_chartMetric
    (h : g.IsLocallyCkHolderAt 1 1 x) (hk : 1 ≤ k) (hinv : (g x).IsInvertible)
    (hx : x ∈ (extChartAt I a).source) :
    ∃ K : ℝ≥0, ∃ u ∈ 𝓝[range I] extChartAt I a x,
      LipschitzOnWith K (christoffelSecondKindWithin (g.chartMetric a) (range I)) u := by
  obtain ⟨K, u, hu, hK⟩ :=
    h.exists_holderOnWith_christoffelSecondKindWithin_chartMetric hk hinv one_pos le_rfl hx
  exact ⟨K, u, hu, holderOnWith_one.1 hK⟩

/-- **The Christoffel symbols of a strong `C^{1,1}` metric are locally Lipschitz.** Let `g` be a
strong metric of class `C^k`, `k ≥ 1`, on a manifold modelled on a Banach space, possibly with
boundary or corners. If `g` is of class `C^{1,1}_loc`, then in the chart at every point `a` the
Christoffel symbols within `range I` of the chart metric, the coefficients of the Levi-Civita
connection of `g` in that chart (`continuousLinearMapAt_chartLeviCivitaConnection`), are locally
Lipschitz on the target of the chart. -/
theorem IsLocallyCkHolder.locallyLipschitzOn_christoffelSecondKindWithin_chartMetric
    (h : g.IsLocallyCkHolder 1 1) (hk : 1 ≤ k) (hg : g.IsStrong) (a : M) :
    LocallyLipschitzOn (extChartAt I a).target
      (christoffelSecondKindWithin (g.chartMetric a) (range I)) := fun z hz ↦ by
  have hx := (extChartAt I a).map_target hz
  obtain ⟨K, u, hu, hK⟩ :=
    (h.isLocallyCkHolderAt _).exists_lipschitzOnWith_christoffelSecondKindWithin_chartMetric hk
      (hg.isInvertible _) hx
  rw [(extChartAt I a).right_inv hz] at hu
  exact ⟨K, u, nhdsWithin_mono z (extChartAt_target_subset_range a) hu, hK⟩

end TauCeti.Manifold.ContMDiffNondegenerateMetric
