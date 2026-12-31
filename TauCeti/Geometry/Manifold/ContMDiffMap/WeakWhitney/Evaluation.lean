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
  let z : (extChartAt 𝓘(𝕜, E) x).target := ⟨x, mem_extChartAt_target x⟩
  let w : Fin 1 → E := fun _ ↦ v
  have h := (continuous_eval_const w).comp ((continuous_eval_const z).comp
    (ContMDiffMap.continuous_chartIteratedFDeriv (I := 𝓘(𝕜, E)) (F := F) (n := n)
      x 1 hn))
  convert h using 1
  ext f
  simp only [Function.comp_apply]
  -- Identify the model-space chart derivative with the global iterated derivative.
  change fderiv 𝕜 f x v = (f.chartIteratedFDeriv x 1 _ z) w
  have hz := ContMDiffMap.chartIteratedFDeriv_self_apply f x 1 hn z
  have hv := congrArg (fun A : (E [×1]→L[𝕜] F) ↦ A w) hz
  calc
    fderiv 𝕜 f x v = iteratedFDeriv 𝕜 1 f x w := (iteratedFDeriv_one_apply w).symm
    _ = (f.iteratedFDerivContinuousMap 1 _ (z : E)) w :=
      congrArg (fun A : (E [×1]→L[𝕜] F) ↦ A w)
        (ContMDiffMap.iteratedFDerivContinuousMap_apply f 1 _ (z : E)).symm
    _ = (f.chartIteratedFDeriv x 1 _ z) w := hv.symm

end ContMDiffMap
