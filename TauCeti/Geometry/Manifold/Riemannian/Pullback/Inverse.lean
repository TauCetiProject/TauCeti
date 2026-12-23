/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Transporting bilinear forms by an invertible differential

Where the differential of `f : M → N` is invertible, a bilinear form on `TM` gives a bilinear
form on `TN` along `f` by applying the inverse differential to both arguments. Its regularity
follows from `Bundle.contMDiffAt_trivializationAt_bilinearForm_pullback` and smooth inversion
in tangent coordinates. This works at boundary points where `f` need not have a local inverse
on an open neighbourhood, as for the inclusion of a regular domain.
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

/-- Transport of a `C^k` field of bilinear forms by an invertible differential of a `C^(k+1)`
map gives a `C^k` field along that map at the point in question. -/
theorem ContMDiffAt.bilinearForm_comp_inverse_mfderiv
    {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {k : ℕ∞ω} {f : M → N} {x : M}
    {b : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hb : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (b y)) x)
    (hf : ContMDiffAt I J (k + 1) f x) (hi : (mfderiv I J f x).IsInvertible) :
    ContMDiffAt I (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) k
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun z : N ↦ TangentSpace J z →L[ℝ] TangentSpace J z →L[ℝ] ℝ) (f y)
        ((ContinuousLinearMap.precomp ℝ (mfderiv I J f y).inverse).comp
          ((b y).comp (mfderiv I J f y).inverse))) x := by
  have hinv : (inTangentCoordinates I J id f (mfderiv I J f) x x).IsInvertible :=
    (ContinuousLinearMap.isInvertible_inCoordinates_iff
      (mem_baseSet_trivializationAt E (TangentSpace I) x)
      (mem_baseSet_trivializationAt F (TangentSpace J) (f x))).2 hi
  have hL : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] E) k
      (inTangentCoordinates J I f id (fun y ↦ (mfderiv I J f y).inverse) x) x := by
    refine ((hinv.contDiffAt_map_inverse (n := k)).contMDiffAt.comp x
      (hf.mfderiv_const le_rfl)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y ↦
      ContinuousLinearMap.inCoordinates_inverse (mfderiv I J f y)
  refine contMDiffAt_totalSpace_iff.mpr ⟨hf.of_le le_self_add, ?_⟩
  exact contMDiffAt_trivializationAt_bilinearForm_pullback (f := id) (b := b)
    hf.continuousAt hb hL
