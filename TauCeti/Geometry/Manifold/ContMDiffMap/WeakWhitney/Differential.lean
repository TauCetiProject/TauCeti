/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Differential
import TauCeti.Geometry.Manifold.ContMDiffMap.WeakWhitney.Open

/-!
# Continuity of differentiation in the weak Whitney topology

On an open subset of a normed space, `ContMDiffMap.continuous_openFDeriv` gives continuity of the
bundled Fréchet derivative `ContMDiffMap.openFDeriv` from `C^(n+1)` to `C^n` in the weak Whitney
topology. Each jet coefficient of the derivative is obtained by currying the next jet
coefficient of the input map.
-/

public section

noncomputable section

open TopologicalSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (U : Opens E) (n : ℕ∞ω)

/-- Differentiation from `C^(n+1)` to `C^n` is continuous for the weak Whitney topologies. -/
theorem continuous_openFDeriv : Continuous (openFDeriv (𝕜 := 𝕜) (F := F) U n) := by
  refine (isInducing_openWeakWhitneyJet U).continuous_iff.mpr (continuous_pi fun m ↦ ?_)
  have hm : ((m.val + 1 : ℕ) : ℕ∞ω) ≤ n + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using add_le_add_left m.property 1
  let curry := continuousMultilinearCurryRightEquiv' 𝕜 m.val E F
  have hjet := (continuous_apply ⟨m.val + 1, hm⟩).comp
    (continuous_openWeakWhitneyJet (𝕜 := 𝕜) (F := F) (n := n + 1) U)
  refine ((ContinuousMap.continuous_postcomp ⟨curry, curry.continuous⟩).comp hjet).congr
    fun f ↦ ContinuousMap.ext fun z ↦ ?_
  simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    openWeakWhitneyJet_apply, openIteratedFDerivContinuousMap_apply, curry,
    iteratedFDerivWithin_succ_eq_comp_right (𝕜 := 𝕜) U.isOpen.uniqueDiffOn z.property,
    LinearIsometryEquiv.apply_symm_apply]
  exact iteratedFDerivWithin_congr (fun x hx ↦
    ((Subtype.val_injective.extend_apply (openFDeriv U n f) (fun _ ↦ 0) ⟨x, hx⟩).trans
      (openFDeriv_apply U n f ⟨x, hx⟩)).symm) z.property m.val

end ContMDiffMap
