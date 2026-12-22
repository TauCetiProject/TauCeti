/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Immersion.Basic

/-!
# Local defining functions of an immersion

In the charts in which an immersion `f : M → N` at `x` is the inclusion `u ↦ (u, 0)`, the second
coordinate of the target chart is a function near `f x` that is constant along `f` and has
surjective differential. So, near `x`, the image of `f` lies in a regular level of a function with
values in a space `P` of the codimension, and the tangent image of `f` is the kernel of the
differential of that function (`TauCeti.IsRegularPoint.range_mfderiv_eq_ker_mfderiv`). Nothing is
assumed about boundary or corners of `M` and `N`.

## Main result

* `Manifold.IsImmersionAt.exists_definingFunction`: existence of a local defining function.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 5 (slice charts and local
  defining functions).
-/

public section

open Function Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace Manifold.IsImmersionAt

variable {𝕜 E V P H G M N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} {f : M → N} {x : M}

/-- **Local defining functions.** Near a point `x` at which `f` is an immersion of positive
regularity into a finite-dimensional manifold, `f` has a defining function with values in a space
`P` of the codimension: the second coordinate, read in `P`, of a chart of the target in which `f`
is the inclusion `u ↦ (u, 0)`. -/
theorem exists_definingFunction (h : IsImmersionAt I J n f x) (hn : n ≠ 0)
    (hdim : finrank 𝕜 E + finrank 𝕜 P = finrank 𝕜 V) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ g : N → P,
      (∀ y ∈ U, ContMDiffAt J 𝓘(𝕜, P) n g (f y)) ∧
      (∀ y ∈ U, ∀ᶠ z in 𝓝 y, g (f z) = g (f y)) ∧
      (∀ y ∈ U, IsRegularPoint J 𝓘(𝕜, P) g (f y)) := by
  obtain ⟨c⟩ := h.nonempty_complement_continuousLinearEquiv (Nat.eq_sub_of_add_eq' hdim)
  -- The second coordinate of the chart `h.codChart`, identified with `P`.
  let T : V →L[𝕜] P := c.toContinuousLinearMap ∘L
    ContinuousLinearMap.snd 𝕜 E h.complement ∘L h.equiv.symm.toContinuousLinearMap
  have hT : Surjective T :=
    c.surjective.comp (Prod.snd_surjective.comp h.equiv.symm.surjective)
  have hzero (y : M) (hy : y ∈ h.domChart.source) : (T ∘ h.codChart.extend J) (f y) = 0 := by
    have hw := h.writtenInCharts ((h.domChart.extend I).map_source (by simpa using hy))
    simp only [Function.comp_apply, (h.domChart.extend I).left_inv (by simpa using hy)] at hw
    simp only [T, ContinuousLinearMap.coe_comp, Function.comp_apply, hw]
    simp
  have hmax : h.codChart ∈ IsManifold.maximalAtlas J 1 N :=
    IsManifold.maximalAtlas_subset_of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
      h.codChart_mem_maximalAtlas
  refine ⟨h.domChart.source, h.domChart.open_source, h.mem_domChart_source,
    T ∘ h.codChart.extend J, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact T.contDiff.comp_contMDiffAt (h.codChart.contMDiffAt_extend h.codChart_mem_maximalAtlas
      (h.source_subset_preimage_source hy))
  · filter_upwards [h.domChart.open_source.mem_nhds hy] with z hz
    rw [hzero z hz, hzero y hy]
  · have hfy := h.source_subset_preimage_source hy
    obtain ⟨D, hD⟩ := isInvertible_mfderiv_extend hmax hfy
    rw [isRegularPoint_iff, mfderiv_comp (f y) T.mdifferentiableAt
      (h.codChart.mdifferentiableAt_extend hmax hfy), T.mfderiv_eq, ← hD]
    exact hT.comp D.surjective

end Manifold.IsImmersionAt
