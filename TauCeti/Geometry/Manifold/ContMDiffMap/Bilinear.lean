/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.CLMApply
public import TauCeti.Geometry.Manifold.ContMDiffMap.CompLeftLinearMap
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Pointwise bilinear operations on differentiable maps

A continuous bilinear map acts pointwise on two `C^n` maps with the same source.
The resulting operation is bilinear over the ring of scalar `C^n` maps.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace ContinuousLinearMap

open ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E H M U V W : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] (B : U →L[𝕜] V →L[𝕜] W)

/-- Apply a continuous bilinear map to two differentiable maps pointwise. -/
def pair : C^n⟮I, M; 𝓘(𝕜, U), U⟯ →ₗ[C^n⟮I, M; 𝕜⟯]
    C^n⟮I, M; 𝓘(𝕜, V), V⟯ →ₗ[C^n⟮I, M; 𝕜⟯] C^n⟮I, M; 𝓘(𝕜, W), W⟯ :=
  LinearMap.mk₂ _ (fun u v ↦ clmApplyLinearMap (compLeftLinearMap I M B u) v)
    (fun u v w ↦ by
      ext x
      simp only [coe_add, Pi.add_apply, clmApplyLinearMap_apply, compLeftLinearMap_apply,
        map_add, add_apply])
    (fun c u v ↦ by
      ext x
      simp only [ContMDiffMap.coe_smul', Pi.smul_apply', clmApplyLinearMap_apply,
        compLeftLinearMap_apply, map_smul, smul_apply])
    (fun u v w ↦ map_add (clmApplyLinearMap (compLeftLinearMap I M B u)) v w)
    (fun c u v ↦ by
      ext x
      simp only [ContMDiffMap.coe_smul', Pi.smul_apply', clmApplyLinearMap_apply,
        compLeftLinearMap_apply, map_smul])

@[simp]
theorem pair_apply (u : C^n⟮I, M; 𝓘(𝕜, U), U⟯) (v : C^n⟮I, M; 𝓘(𝕜, V), V⟯) (x : M) :
    pair B u v x = B (u x) (v x) := by
  change clmApplyLinearMap (compLeftLinearMap I M B u) v x = _
  rw [clmApplyLinearMap_apply, compLeftLinearMap_apply]

/-- Scaling the first input scales the pointwise pairing by the same scalar. -/
theorem pair_smul_left (c : 𝕜) (u : C^n⟮I, M; 𝓘(𝕜, U), U⟯)
    (v : C^n⟮I, M; 𝓘(𝕜, V), V⟯) : pair B (c • u) v = c • pair B u v := by
  ext x
  rw [pair_apply, coe_smul, Pi.smul_apply, map_smul, smul_apply,
    coe_smul, Pi.smul_apply, pair_apply]

/-- Scaling the second input scales the pointwise pairing by the same scalar. -/
theorem pair_smul_right (c : 𝕜) (u : C^n⟮I, M; 𝓘(𝕜, U), U⟯)
    (v : C^n⟮I, M; 𝓘(𝕜, V), V⟯) : pair B u (c • v) = c • pair B u v := by
  ext x
  rw [pair_apply, coe_smul, Pi.smul_apply, map_smul, coe_smul, Pi.smul_apply, pair_apply]

end ContinuousLinearMap
