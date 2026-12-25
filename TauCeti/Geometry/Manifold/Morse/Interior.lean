/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Morse functions on the interior of a manifold with corners

The interior has the same extended charts as the ambient manifold. This file records the resulting
pointwise identifications of critical points and nondegenerate critical points, and their global
Morse-function consequence. No globally boundaryless model is imposed on the ambient manifold.
-/



public section

open Filter Function Set TauCeti
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}

namespace TauCeti

private theorem interior_coord_eventuallyEq (f : M → ℝ) (x : I.interior M) :
    (f ∘ Subtype.val) ∘ (extChartAt 𝓘(ℝ, E) x).symm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      f ∘ (extChartAt I (x : M)).symm := by
  have hx : extChartAt 𝓘(ℝ, E) x x ∈ (extChartAt 𝓘(ℝ, E) x).target :=
    mem_extChartAt_target x
  filter_upwards [(isOpen_extChartAt_target x).mem_nhds hx] with v hv
  simp only [Function.comp_apply]
  congr 1
  have hv' : v ∈ (chartAt E x).target := by
    simpa only [extChartAt, OpenPartialHomeomorph.extend_modelWithCornersSelf] using hv
  simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq]
  rw [I.coe_chartAt_interior_symm_apply x hv']

lemma mem_criticalPoints_interior_iff {x : I.interior M} :
    x ∈ criticalPoints 𝓘(ℝ, E) (f ∘ Subtype.val) ↔ (x : M) ∈ criticalPoints I f := by
  rw [mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint,
    mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero_of_isInteriorPoint x.property,
    ← I.extChartAt_interior_apply x x]
  rw [(interior_coord_eventuallyEq f x).fderiv_eq]

lemma isManifoldNondegenerateCriticalPoint_interior_iff {x : I.interior M} :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (f ∘ Subtype.val) x ↔
      IsManifoldNondegenerateCriticalPoint I f (x : M) := by
  rw [isManifoldNondegenerateCriticalPoint_iff, isManifoldNondegenerateCriticalPoint_iff,
    ← I.extChartAt_interior_apply x x]
  exact (interior_coord_eventuallyEq f x).isNondegenerateCriticalPoint_iff


/-- Morse nondegeneracy on a manifold interior is equivalent to global Morse nondegeneracy of the
restriction to the interior, for a globally smooth function. -/
theorem isMorse_comp_subtypeVal_interior_iff
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    IsMorse 𝓘(ℝ, E) (f ∘ (Subtype.val : I.interior M → M)) ↔
      IsMorseOn I f (I.interior M) := by
  rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints,
    isMorseOn_iff_criticalPoints_of_subset_interior subset_rfl]
  refine and_congr (iff_of_true ((hf.comp I.contMDiff_subtypeVal_interior).contMDiffOn)
    hf.contMDiffOn) ?_
  constructor
  · intro h x hx hxc
    exact isManifoldNondegenerateCriticalPoint_interior_iff.1
      (h ⟨x, hx⟩ (mem_univ _) (mem_criticalPoints_interior_iff.2 hxc))
  · intro h x _ hxc
    exact isManifoldNondegenerateCriticalPoint_interior_iff.2
      (h x x.property (mem_criticalPoints_interior_iff.1 hxc))


variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Smoothness at an interior point is the same before and after restricting a map to the
interior. -/
theorem contMDiffAt_comp_subtypeVal_interior_iff {n : WithTop ℕ∞} [IsManifold I n M]
    {g : M → N} {x : I.interior M} :
    ContMDiffAt 𝓘(ℝ, E) J n (g ∘ (Subtype.val : I.interior M → M)) x ↔
      ContMDiffAt I J n g (x : M) :=
  (I.isLocalDiffeomorph_subtypeVal_interior x).contMDiffAt_comp_iff le_rfl


/-- Extend the difference between a function on the interior and an ambient function by zero. -/
@[expose] noncomputable def interiorExtendSub (g : I.interior M → ℝ) (f : M → ℝ) : M → ℝ :=
  Function.extend Subtype.val (fun x ↦ g x - f x) 0

omit [FiniteDimensional ℝ E] in
/-- The extended difference agrees with its defining function on the interior. -/
theorem interiorExtendSub_apply (g : I.interior M → ℝ) (f : M → ℝ) (x : I.interior M) :
    interiorExtendSub g f (x : M) = g x - f x :=
  Subtype.val_injective.extend_apply (fun x ↦ g x - f x) 0 x

/-- An extended interior difference is smooth whenever its topological support stays in the
interior. -/
theorem contMDiff_interiorExtendSub [IsManifold I ∞ M] {g : I.interior M → ℝ}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hs : tsupport (interiorExtendSub g f) ⊆ I.interior M) :
    ContMDiff I 𝓘(ℝ) ∞ (interiorExtendSub g f) := by
  apply contMDiff_of_tsupport
  intro x hxT
  let xi : I.interior M := ⟨x, hs hxT⟩
  apply (contMDiffAt_comp_subtypeVal_interior_iff (g := interiorExtendSub g f) (x := xi)).1
  have heq : interiorExtendSub g f ∘ (Subtype.val : I.interior M → M) = fun x ↦ g x - f x := by
    funext x
    exact interiorExtendSub_apply g f x
  rw [heq]
  exact (hg.sub (hf.comp I.contMDiff_subtypeVal_interior)).contMDiffAt

end TauCeti
