/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Pointwise bilinear operations on differentiable maps

A continuous bilinear map acts pointwise on two `C^n` maps with the same source.
The resulting operation is bilinear over the ring of scalar `C^n` maps.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E H M U V W : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] (B : U →L[𝕜] V →L[𝕜] W)

/-- Apply a continuous bilinear map to two differentiable maps pointwise. -/
def pair : C^n⟮I, M; 𝓘(𝕜, U), U⟯ →ₗ[C^n⟮I, M; 𝕜⟯]
    C^n⟮I, M; 𝓘(𝕜, V), V⟯ →ₗ[C^n⟮I, M; 𝕜⟯] C^n⟮I, M; 𝓘(𝕜, W), W⟯ :=
  LinearMap.mk₂ _ (fun u v ↦ ⟨fun x ↦ B (u x) (v x),
    (B.contMDiff.comp u.contMDiff).clm_apply v.contMDiff⟩)
    (fun u v w ↦ by ext x; exact congrArg (· (w x)) (map_add B (u x) (v x)))
    (fun c u v ↦ by ext x; exact congrArg (· (v x)) (map_smul B (c x) (u x)))
    (fun u v w ↦ by ext x; exact map_add (B (u x)) (v x) (w x))
    (fun c u v ↦ by ext x; exact map_smul (B (u x)) (c x) (v x))

@[simp]
theorem pair_apply (u : C^n⟮I, M; 𝓘(𝕜, U), U⟯) (v : C^n⟮I, M; 𝓘(𝕜, V), V⟯) (x : M) :
    pair B u v x = B (u x) (v x) :=
  (rfl)

@[simp]
theorem pair_smul_left (c : 𝕜) (u : C^n⟮I, M; 𝓘(𝕜, U), U⟯)
    (v : C^n⟮I, M; 𝓘(𝕜, V), V⟯) : pair B (c • u) v = c • pair B u v := by
  ext x
  rw [pair_apply, coe_smul, Pi.smul_apply, map_smul, smul_apply,
    coe_smul, Pi.smul_apply, pair_apply]

@[simp]
theorem pair_smul_right (c : 𝕜) (u : C^n⟮I, M; 𝓘(𝕜, U), U⟯)
    (v : C^n⟮I, M; 𝓘(𝕜, V), V⟯) : pair B u (c • v) = c • pair B u v := by
  ext x
  rw [pair_apply, coe_smul, Pi.smul_apply, map_smul, coe_smul, Pi.smul_apply, pair_apply]

end ContMDiffMap
