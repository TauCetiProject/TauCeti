/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Pointwise derivatives in the weak Whitney topology

For maps between normed spaces, evaluation of the first Fréchet derivative at a fixed point and
vector is continuous in the weak Whitney topology. This is the pointwise consequence of
continuity of `ContMDiffMap.mvfderivCLM`.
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
  let w : TangentSpace 𝓘(𝕜, E) x := (NormedSpace.fromTangentSpace x).symm v
  refine ((continuous_eval_const w).comp
    (mvfderivCLM (I := 𝓘(𝕜, E)) (F := F) hn x).continuous).congr fun f ↦ ?_
  rw [Function.comp_apply, mvfderivCLM_apply, TauCeti.mvfderiv_eq_fderiv_apply]
  exact congrArg _ (NormedSpace.fromTangentSpace_symm_apply (𝕜 := 𝕜) x v)

end ContMDiffMap
