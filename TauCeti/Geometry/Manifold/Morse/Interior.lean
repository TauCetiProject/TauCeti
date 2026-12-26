/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Manifold.Morse.Persistence
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp

/-!
# Critical points at interior points of a manifold with corners

The interior `I.interior M` of a manifold with corners `M`, modelled on a finite-dimensional space
`E`, is a manifold without boundary with its charts in `E`
(`ModelWithCorners.instChartedSpaceInterior`). Its preferred extended charts are those of `M`,
read on the interior of the range of `I`. So for a real function `f` on `M` and an interior point
`x`, the coordinate expressions of `f` at `x` and of its restriction `f ∘ (↑)` to the interior agree
near the chart image of `x`. Hence restriction to the interior preserves critical points
(`TauCeti.criticalPoints_comp_subtypeVal_interior`), nondegenerate critical points
(`TauCeti.isManifoldNondegenerateCriticalPoint_comp_subtypeVal_interior_iff`) and Morse indices
(`TauCeti.manifoldMorseIndex_comp_subtypeVal_interior`). None of this needs any regularity of `f`.

This is how results about Morse functions on boundaryless manifolds are applied at the interior
points of a manifold with boundary or corners, such as a triad. The first instance is persistence
(`IsManifoldNondegenerateCriticalPoint.exists_mem_nhds_eventually_criticalPoint_of_mem_interior`):
a nondegenerate critical point `x` of `f` in the interior of `M` has arbitrarily small compact
neighbourhoods in which every function near `f`, in the weak Whitney topology of `M`, has exactly
one critical point; it is nondegenerate with the Morse index of `x`, and it and its critical value
are close to `x` and `f x`. Restriction to the interior is continuous for the weak Whitney
topologies (`ContMDiffMap.continuous_comp_manifoldWeakWhitney`), so this is the boundaryless
theorem `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_mem_nhds_eventually_criticalPoint`
read on the interior.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §2, for
  Morse functions on manifolds with boundary, whose critical points lie in the interior.
-/

public section

open Filter Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Near the chart image of an interior point `x`, the coordinate expression of the restriction
`f ∘ (↑)` in the preferred chart of the interior is that of `f` in the preferred extended chart
of `M`. -/
private theorem comp_subtypeVal_comp_extChartAt_symm_eventuallyEq (f : M → ℝ)
    (x : I.interior M) :
    (f ∘ Subtype.val) ∘ (extChartAt 𝓘(ℝ, E) x).symm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      f ∘ (extChartAt I (x : M)).symm := by
  have hx : extChartAt 𝓘(ℝ, E) x x ∈ (chartAt E x).target := by
    simpa using (chartAt E x).map_source (mem_chart_source E x)
  filter_upwards [(chartAt E x).open_target.mem_nhds hx] with v hv
  simp only [Function.comp_apply, extChartAt_coe_symm, modelWithCornersSelf_coe_symm, id_eq]
  rw [I.coe_chartAt_interior_symm_apply x hv]

/-- **Critical points of the restriction to the interior.** A point of the interior of `M` is a
critical point of the restriction of `f` to the interior exactly when it is a critical point of
`f`. No regularity of `f` is needed. -/
@[simp]
theorem criticalPoints_comp_subtypeVal_interior (f : M → ℝ) :
    criticalPoints 𝓘(ℝ, E) (f ∘ (Subtype.val : I.interior M → M)) =
      Subtype.val ⁻¹' criticalPoints I f := by
  ext x
  rw [mem_preimage, mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero,
    mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_isInteriorPoint x.property,
    (comp_subtypeVal_comp_extChartAt_symm_eventuallyEq f x).fderiv_eq,
    I.extChartAt_interior_apply]

/-- **Nondegenerate critical points of the restriction to the interior.** A point of the interior
of `M` is a nondegenerate critical point of the restriction of `f` to the interior exactly when
it is a nondegenerate critical point of `f`. -/
@[simp]
theorem isManifoldNondegenerateCriticalPoint_comp_subtypeVal_interior_iff (f : M → ℝ)
    (x : I.interior M) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (f ∘ Subtype.val) x ↔
      IsManifoldNondegenerateCriticalPoint I f x := by
  rw [isManifoldNondegenerateCriticalPoint_iff, isManifoldNondegenerateCriticalPoint_iff,
    (comp_subtypeVal_comp_extChartAt_symm_eventuallyEq f x).isNondegenerateCriticalPoint_iff,
    I.extChartAt_interior_apply]

/-- **Morse indices of the restriction to the interior.** At a point of the interior of `M`, the
Morse index of the restriction of `f` to the interior is the Morse index of `f`. -/
@[simp]
theorem manifoldMorseIndex_comp_subtypeVal_interior (f : M → ℝ) (x : I.interior M) :
    manifoldMorseIndex 𝓘(ℝ, E) (f ∘ Subtype.val) x = manifoldMorseIndex I f x := by
  rw [manifoldMorseIndex_def, manifoldMorseIndex_def,
    morseIndex_congr_of_eventuallyEq (comp_subtypeVal_comp_extChartAt_symm_eventuallyEq f x),
    I.extChartAt_interior_apply]

namespace IsManifoldNondegenerateCriticalPoint

open scoped TauCeti.ManifoldWeakWhitney in
/-- **Persistence of a nondegenerate critical point at an interior point.**

Let `x` be a nondegenerate critical point, in the interior of a finite-dimensional manifold with
corners, of a `C^n` function `f`, `n ≥ 2`. Inside every neighbourhood `V` of `x` there is a compact
neighbourhood `K` of `x` such that every map `g` near `f` in the weak Whitney topology has exactly
one critical point `y` in `K`; it is nondegenerate, has the Morse index of `x`, and it lies in any
prescribed neighbourhood `U` of `x`, with `g y` in any prescribed neighbourhood `W` of `f x`, once
`g` is close enough to `f`. -/
theorem exists_mem_nhds_eventually_criticalPoint_of_mem_interior
    {n : ℕ∞ω} [IsManifold I n M] {f : C^n⟮I, M; 𝓘(ℝ), ℝ⟯} (hn : 2 ≤ n) {x : M}
    (hx : x ∈ I.interior M) (h : IsManifoldNondegenerateCriticalPoint I f x) {V : Set M}
    (hV : V ∈ 𝓝 x) :
    ∃ K ∈ 𝓝 x, K ⊆ V ∧ IsCompact K ∧ ∀ U ∈ 𝓝 x, ∀ W ∈ 𝓝 (f x),
      ∀ᶠ g : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ in 𝓝 f, ∃ y ∈ K ∩ U, g y ∈ W ∧
        IsManifoldNondegenerateCriticalPoint I g y ∧
        manifoldMorseIndex I g y = manifoldMorseIndex I f x ∧
        ∀ z ∈ K, z ∈ criticalPoints I g → z = y := by
  -- Read everything on the interior, a boundaryless manifold.
  set x' : I.interior M := ⟨x, hx⟩
  let ι : C^n⟮𝓘(ℝ, E), I.interior M; I, M⟯ := ⟨Subtype.val, I.contMDiff_subtypeVal_interior⟩
  have hρ : Continuous fun g : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ ↦ g.comp ι :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (continuous_id.prodMk continuous_const)
  have hval {s : Set M} (hs : s ∈ 𝓝 x) : Subtype.val ⁻¹' s ∈ 𝓝 x' :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hs
  obtain ⟨K, hK, hKV, hKc, hKg⟩ :=
    ((isManifoldNondegenerateCriticalPoint_comp_subtypeVal_interior_iff f x').2 h
      ).exists_mem_nhds_eventually_criticalPoint (f := f.comp ι) hn (hval hV)
  refine ⟨Subtype.val '' K, (I.isOpen_interior_of_finiteDimensional M).isOpenMap_subtypeVal
    |>.image_mem_nhds hK, image_subset_iff.2 hKV, hKc.image continuous_subtypeVal,
    fun U hU W hW ↦ ?_⟩
  filter_upwards [(hρ.tendsto f).eventually (hKg _ (hval hU) W hW)]
    with g ⟨y, ⟨hyK, hyU⟩, hyW, hy, hyi, huniq⟩
  refine ⟨y, ⟨mem_image_of_mem _ hyK, hyU⟩, hyW,
    (isManifoldNondegenerateCriticalPoint_comp_subtypeVal_interior_iff g y).1 hy, ?_, ?_⟩
  · rw [← manifoldMorseIndex_comp_subtypeVal_interior g y,
      ← manifoldMorseIndex_comp_subtypeVal_interior f x']
    exact hyi
  · rintro _ ⟨z, hz, rfl⟩ hzc
    refine congrArg Subtype.val (huniq z hz ?_)
    have hcoe : ⇑(g.comp ι) = g ∘ Subtype.val := funext (g.comp_apply ι)
    rw [hcoe, criticalPoints_comp_subtypeVal_interior]
    exact hzc

end IsManifoldNondegenerateCriticalPoint

end TauCeti
