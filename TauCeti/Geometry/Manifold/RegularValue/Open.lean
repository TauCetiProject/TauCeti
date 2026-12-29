/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Rank
import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# Regular points form an open set

A point is a regular point of a map when its manifold derivative there is surjective
(`TauCeti.IsRegularPoint`). On manifolds modelled on Banach spaces, regularity of a `C¹` map
persists near every regular point. In fixed charts the derivative varies continuously, and
surjectivity is open in the operator norm. This argument allows corners and does not require a
complement to the kernel.

For a finite-dimensional target over a complete field, the source model need not be complete.
In this case the regular points are the points of maximal rank
(`TauCeti.isRegularPoint_iff_mfderivRank_eq`), and the rank of a `C¹` map can only go up near a
point (`TauCeti.eventually_mfderivRank_le_mfderivRank`). So the set of regular points of a `C¹` map
is open, and a dense set of regular points is a dense open set.

For a closed map the image of the closed critical-point set is closed, so the regular values
also form an open set. In particular, this applies to proper maps.

## Main results

* `TauCeti.IsRegularPoint.eventually_isRegularPoint_of_completeSpace` proves persistence of
  regularity for complete source and target models.
* `TauCeti.IsRegularPoint.eventually_isRegularPoint` proves persistence for a finite-dimensional
  target over a complete field. The following two results use the same hypotheses.
* `TauCeti.isOpen_setOf_isRegularPoint`: the regular points of a `C¹` map form an open set.
* `TauCeti.isOpen_setOf_isRegularValue_of_isClosedMap`: the regular values of a closed `C¹`
  map form an open set, in particular for a proper map.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 4.1 (submersion points form an open set).
-/

public section

open Function Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {f : M → N} {x : M} {n : ℕ∞ω}

/-- On manifolds modelled on Banach spaces, regularity of a map which is `C¹` at a point
persists near that point. The kernel of the derivative need not be complemented. -/
theorem IsRegularPoint.eventually_isRegularPoint_of_completeSpace [CompleteSpace E]
    [CompleteSpace E'] (h : IsRegularPoint I J f x) (hf : ContMDiffAt I J n f x) (hn : 1 ≤ n) :
    ∀ᶠ y in 𝓝 x, IsRegularPoint I J f y := by
  have hf₁ := hf.of_le hn
  -- Work in the charts centred at `x` and `f x` throughout the neighbourhood.
  have hderiv := (contMDiffAt_iff.1 hf₁).2.continuousWithinAt_fderivWithin
    I.uniqueDiffOn one_ne_zero (mem_range_self _)
  have hs := (isRegularPoint_iff_surjective_fderivWithin I J hf.continuousAt
    (mem_chart_source H x) (mem_chart_source H' (f x))).1 h
  have hnear := hderiv.eventually (isOpen_setOf_surjective_of_completeSpace.eventually_mem hs)
  rw [← map_extChartAt_nhds, eventually_map] at hnear
  filter_upwards [hnear, (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf₁,
    chart_source_mem_nhds H x, hf.continuousAt.preimage_mem_nhds
      (chart_source_mem_nhds H' (f x))] with y hy hfy hyx hfyx
  exact (isRegularPoint_iff_surjective_fderivWithin I J hfy.continuousAt hyx hfyx).2 hy

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E']

/-- **Regularity is an open condition.** Every point near a regular point of a map which is `C¹`
there is a regular point. -/
theorem IsRegularPoint.eventually_isRegularPoint (h : IsRegularPoint I J f x)
    (hf : ContMDiffAt I J n f x) (hn : 1 ≤ n) : ∀ᶠ y in 𝓝 x, IsRegularPoint I J f y := by
  filter_upwards [eventually_mfderivRank_le_mfderivRank hf hn] with y hy
  rw [isRegularPoint_iff_mfderivRank_eq] at h ⊢
  exact mfderivRank_le_finrank_target.antisymm (h ▸ hy)

/-- **The regular points of a `C¹` map form an open set.** -/
theorem isOpen_setOf_isRegularPoint (hf : ContMDiff I J n f) (hn : 1 ≤ n) :
    IsOpen {x | IsRegularPoint I J f x} :=
  isOpen_iff_mem_nhds.2 fun _ hx ↦ hx.eventually_isRegularPoint (hf _) hn

/-- The regular values of a closed `C¹` map form an open set. This applies in particular to
proper maps, including continuous maps from compact spaces to Hausdorff spaces. -/
theorem isOpen_setOf_isRegularValue_of_isClosedMap (hf : ContMDiff I J n f) (hn : 1 ≤ n)
    (hclosed : IsClosedMap f) : IsOpen {y | IsRegularValue I J f y} := by
  rw [setOf_isRegularValue_eq_compl_image]
  exact (hclosed _ (isOpen_setOf_isRegularPoint hf hn).isClosed_compl).isOpen_compl

end TauCeti
