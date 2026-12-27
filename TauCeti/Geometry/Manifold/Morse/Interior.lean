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
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Critical points at interior points of a manifold with corners

The interior `I.interior M` of a manifold with corners `M`, modelled on a finite-dimensional space
`E`, is a manifold without boundary with its charts in `E`
(`ModelWithCorners.instChartedSpaceInterior`). Its preferred extended charts are those of `M`,
read on the interior of the range of `I`. So for a real function `f` on `M` and an interior point
`x`, the coordinate expressions of `f` at `x` and of its restriction `f ∘ (↑)` to the interior agree
near the chart image of `x` (`ModelWithCorners.comp_subtypeVal_comp_extChartAt_symm_eventuallyEq`).
Hence restriction to the interior preserves critical points
(`TauCeti.criticalPoints_comp_subtypeVal_interior`), nondegenerate critical points
(`TauCeti.isManifoldNondegenerateCriticalPoint_comp_subtypeVal_interior_iff`) and Morse indices
(`TauCeti.manifoldMorseIndex_comp_subtypeVal_interior`). None of this needs any regularity of `f`.
If `f` is smooth on the interior, then it is Morse there exactly when its restriction to the
interior is a Morse function (`ContMDiffOn.isMorse_comp_subtypeVal_interior_iff`).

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
    (I.comp_subtypeVal_comp_extChartAt_symm_eventuallyEq f x).fderiv_eq,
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
    (I.comp_subtypeVal_comp_extChartAt_symm_eventuallyEq f x).isNondegenerateCriticalPoint_iff,
    I.extChartAt_interior_apply]

/-- **Morse indices of the restriction to the interior.** At a point of the interior of `M`, the
Morse index of the restriction of `f` to the interior is the Morse index of `f`. -/
@[simp]
theorem manifoldMorseIndex_comp_subtypeVal_interior (f : M → ℝ) (x : I.interior M) :
    manifoldMorseIndex 𝓘(ℝ, E) (f ∘ Subtype.val) x = manifoldMorseIndex I f x := by
  rw [manifoldMorseIndex_def, manifoldMorseIndex_def,
    morseIndex_congr_of_eventuallyEq (I.comp_subtypeVal_comp_extChartAt_symm_eventuallyEq f x),
    I.extChartAt_interior_apply]

/-- **Morse functions on the interior.** A function on `M` is Morse on the interior exactly when
its restriction to the interior is a Morse function. -/
theorem _root_.ContMDiffOn.isMorse_comp_subtypeVal_interior_iff {f : M → ℝ} :
    IsMorse 𝓘(ℝ, E) (f ∘ (Subtype.val : I.interior M → M)) ↔
      IsMorseOn I f (I.interior M) := by
  rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints,
    isMorseOn_iff_criticalPoints_of_subset_interior subset_rfl]
  have hfs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f ∘ (Subtype.val : I.interior M → M)) univ ↔
      ContMDiffOn I 𝓘(ℝ) ∞ f (I.interior M) := by
    constructor
    · intro hf x hx; let xi : I.interior M := ⟨x, hx⟩
      have hcont : ContinuousOn f (I.interior M) :=
        continuousOn_iff_continuous_domRestrict.2 (continuousOn_univ.1 hf.continuousOn)
      have hcat : ContMDiffAt I 𝓘(ℝ) ∞ f x := by
        rw [contMDiffAt_iff]
        refine ⟨hcont.continuousAt ((I.isOpen_interior_of_finiteDimensional M).mem_nhds hx), ?_⟩
        have hd := (contMDiffOn_univ.1 hf).contMDiffAt (x := xi)
        rw [contMDiffAt_iff] at hd
        have hd' := (contDiffWithinAt_iff_contDiffAt
          (mem_of_superset (extChartAt_target_mem_nhds xi)
            (extChartAt_target_subset_range xi))).1 hd.2
        have hd'' : ContDiffAt ℝ ∞ ((f ∘ (Subtype.val : I.interior M → M)) ∘
            (extChartAt 𝓘(ℝ, E) xi).symm) (extChartAt 𝓘(ℝ, E) xi xi) := by
          simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
            Function.id_comp] using hd'
        simpa only [I.extChartAt_interior_apply, extChartAt_model_space_eq_id,
          PartialEquiv.refl_coe, Function.id_comp] using (hd''.congr_of_eventuallyEq
            (I.comp_subtypeVal_comp_extChartAt_symm_eventuallyEq f xi).symm).contDiffWithinAt
              (s := range I)
      exact hcat.contMDiffWithinAt
    · intro hf
      exact contMDiffOn_univ.2
        (hf.comp_contMDiff I.contMDiff_subtypeVal_interior fun x ↦ x.property)
  refine and_congr hfs ?_
  constructor
  · intro h x hx hxc
    exact (isManifoldNondegenerateCriticalPoint_comp_subtypeVal_interior_iff f ⟨x, hx⟩).1
      (h ⟨x, hx⟩ (mem_univ _) ((criticalPoints_comp_subtypeVal_interior f).ge hxc))
  · intro h x _ hxc
    exact (isManifoldNondegenerateCriticalPoint_comp_subtypeVal_interior_iff f x).2
      (h x x.property ((criticalPoints_comp_subtypeVal_interior f).le hxc))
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
  -- The bundled restriction `g.comp ι` of a map `g` to the interior is `g ∘ Subtype.val`.
  have hcomp (g : C^n⟮I, M; 𝓘(ℝ), ℝ⟯) : ⇑(g.comp ι) = g ∘ Subtype.val := funext (g.comp_apply ι)
  have hρ : Continuous fun g : C^n⟮I, M; 𝓘(ℝ), ℝ⟯ ↦ g.comp ι :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (continuous_id.prodMk continuous_const)
  have hval {s : Set M} (hs : s ∈ 𝓝 x) : Subtype.val ⁻¹' s ∈ 𝓝 x' :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hs
  have hf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (f.comp ι) x' := by
    rw [hcomp f, isManifoldNondegenerateCriticalPoint_comp_subtypeVal_interior_iff]
    exact h
  obtain ⟨K, hK, hKV, hKc, hKg⟩ := hf.exists_mem_nhds_eventually_criticalPoint hn (hval hV)
  simp only [hcomp, Function.comp_apply] at hKg
  refine ⟨Subtype.val '' K, (I.isOpen_interior_of_finiteDimensional M).isOpenMap_subtypeVal
    |>.image_mem_nhds hK, image_subset_iff.2 hKV, hKc.image continuous_subtypeVal,
    fun U hU W hW ↦ ?_⟩
  filter_upwards [(hρ.tendsto f).eventually (hKg _ (hval hU) W hW)] with g hg
  simp only [hcomp, Function.comp_apply] at hg
  obtain ⟨y, ⟨hyK, hyU⟩, hyW, hy, hyi, huniq⟩ := hg
  refine ⟨y, ⟨mem_image_of_mem _ hyK, hyU⟩, hyW,
    (isManifoldNondegenerateCriticalPoint_comp_subtypeVal_interior_iff g y).1 hy, ?_, ?_⟩
  · rw [← manifoldMorseIndex_comp_subtypeVal_interior g y,
      ← manifoldMorseIndex_comp_subtypeVal_interior f x']
    exact hyi
  · rintro _ ⟨z, hz, rfl⟩ hzc
    refine congrArg Subtype.val (huniq z hz ?_)
    rw [criticalPoints_comp_subtypeVal_interior]
    exact hzc

end IsManifoldNondegenerateCriticalPoint

end TauCeti
