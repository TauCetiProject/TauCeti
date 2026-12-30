/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.LocallyConvex.WeakDual
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Compact sets and the weak topology

On a compact set the original topology and the weak topology agree, if the weak topology is
Hausdorff. Since the weak topology is locally convex, this transfers statements about compact
convex sets from locally convex spaces to spaces whose continuous linear functionals separate the
points.

## Main results

* `IsCompact.continuousOn_toWeakSpace_symm`: the identity from the weak topology to the original
  one is continuous on the image of a compact set.
* `ConvexOn.exists_affine_le_of_lt_of_isCompact`: a convex function that is lower semicontinuous on
  a compact set has continuous affine minorants whose values at a given point of the set are
  arbitrarily close to that of the function, if the continuous linear functionals separate points.
-/

public section

open Filter Set Topology

/-- The inverse of `toWeakSpace 𝕜 E` is continuous on the weak image of a compact set, if the weak
topology is Hausdorff. -/
theorem IsCompact.continuousOn_toWeakSpace_symm {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] [T2Space (WeakSpace 𝕜 E)] {s : Set E} (hs : IsCompact s) :
    ContinuousOn (toWeakSpace 𝕜 E).symm (toWeakSpace 𝕜 E '' s) := by
  rintro _ ⟨x, -, rfl⟩
  rw [ContinuousWithinAt, LinearEquiv.symm_apply_apply]
  refine TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (𝕜 := 𝕜) hs ?_
    ((tendsto_id.mono_left nhdsWithin_le_nhds).congr fun y ↦
      ((toWeakSpace 𝕜 E).apply_symm_apply y).symm)
  filter_upwards [self_mem_nhdsWithin] with _ ⟨y, hy, h⟩
  rwa [← h, LinearEquiv.symm_apply_apply]

/-- Let `f` be convex and lower semicontinuous on a compact set `s` in a real space whose continuous
linear functionals separate points. For every `x : s` and `a < f x` there is a continuous affine
function `l + c` with `l + c ≤ f` on `s` and `l x + c = a`. -/
theorem ConvexOn.exists_affine_le_of_lt_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [SeparatingDual ℝ E] {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f)
    (hs : IsCompact s) (hfs : LowerSemicontinuousOn f s) {x : s} {a : ℝ}
    (ha : a < f x) :
    ∃ (l : StrongDual ℝ E) (c : ℝ), (∀ y ∈ s, l y + c ≤ f y) ∧ l x + c = a := by
  have hw : IsCompact (toWeakSpace ℝ E '' s) := hs.image (toWeakSpaceCLM ℝ E).continuous
  have hfw : ConvexOn ℝ (toWeakSpace ℝ E '' s) (f ∘ (toWeakSpace ℝ E).symm) := by
    rw [LinearEquiv.image_eq_preimage_symm]
    exact hf.comp_linearMap (toWeakSpace ℝ E).symm.toLinearMap
  have : LocallyConvexSpace ℝ (WeakSpace ℝ E) :=
    LinearMap.IsWeak.locallyConvexSpace (WeakSpace.pairing ℝ E)
  obtain ⟨l, c, hl, hlx⟩ := hfw.exists_affine_le_of_lt (𝕜 := ℝ) (mem_image_of_mem _ x.property)
    (by simpa using ha) hw.isClosed
    (hfs.comp hs.continuousOn_toWeakSpace_symm (by rintro _ ⟨y, hy, rfl⟩; simpa using hy))
  exact ⟨l.comp (toWeakSpaceCLM ℝ E), c,
    fun y hy ↦ by simpa using hl ⟨_, mem_image_of_mem _ hy⟩, by simpa using hlx⟩
