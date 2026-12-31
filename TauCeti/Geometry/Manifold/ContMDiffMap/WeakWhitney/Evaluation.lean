/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

/-!
# Pointwise derivatives in the weak Whitney topology

For maps between normed spaces, evaluation of the first Fréchet derivative at a fixed point and
vector is continuous in the weak Whitney topology. This is the pointwise consequence of
continuity of the first jet projection.
-/

public section

open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}

/-- Pointwise Fréchet derivatives vary continuously in the weak Whitney topology. -/
theorem continuous_fderiv_apply (hn : 1 ≤ n) (x : E) (v : E) :
    Continuous (fun f : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯ ↦ fderiv 𝕜 f x v) := by
  rw [manifoldWeakWhitneyTopology_self]
  let w : Fin 1 → E := fun _ ↦ v
  have h := (continuous_eval_const w).comp ((continuous_eval_const x).comp
    (continuous_iteratedFDerivContinuousMap (𝕜 := 𝕜) (F := F) (n := n) 1 hn))
  -- A first iterated derivative at the singleton vector `w` is the Fréchet derivative at `v`.
  convert h using 1
  ext f
  simp only [Function.comp_apply, iteratedFDerivContinuousMap_apply]
  simpa only [w] using (iteratedFDeriv_one_apply w).symm

end ContMDiffMap
