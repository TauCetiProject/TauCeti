/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.ContMDiffMap.WeakWhitney.Open

/-!
# Continuous differentiation on open domains

The Fréchet derivative of a `C^(n+1)` map on an open subset of a normed space gives a bundled
`C^n` map. Differentiation is continuous in the weak Whitney topology because each jet
coefficient of the derivative is obtained by currying the next jet coefficient of the input map.
-/

public section

noncomputable section

open TopologicalSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (U : Opens E) (n : ℕ∞ω)

/-- The Fréchet derivative of a `C^(n+1)` map on an open subset, bundled as a `C^n` map. -/
def openFDeriv (f : C^(n + 1)⟮𝓘(𝕜, E), U; 𝓘(𝕜, F), F⟯) :
    C^n⟮𝓘(𝕜, E), U; 𝓘(𝕜, E →L[𝕜] F), E →L[𝕜] F⟯ :=
  let g := Function.extend Subtype.val f (fun _ ↦ 0)
  have hg := (contMDiffOn_extend U f (fun _ ↦ 0)).contDiffOn
  ⟨fderivWithin 𝕜 g U ∘ Subtype.val,
    (hg.fderivWithin U.isOpen.uniqueDiffOn le_rfl).contMDiff_comp_subtypeVal⟩

/-- Evaluation of the open-domain derivative using the zero extension. -/
@[simp]
theorem openFDeriv_apply (f : C^(n + 1)⟮𝓘(𝕜, E), U; 𝓘(𝕜, F), F⟯) (z : U) :
    openFDeriv U n f z =
      fderivWithin 𝕜 (Function.extend Subtype.val f (fun _ ↦ 0)) U z := by
  rfl

/-- The open-domain derivative agrees with the Fréchet derivative of any ambient extension. -/
theorem openFDeriv_apply_of_eq (f : C^(n + 1)⟮𝓘(𝕜, E), U; 𝓘(𝕜, F), F⟯)
    {g : E → F} (hg : ∀ z : U, f z = g z) (z : U) :
    openFDeriv U n f z = fderiv 𝕜 g z := by
  rw [openFDeriv_apply, ← fderivWithin_of_isOpen U.isOpen z.property]
  exact fderivWithin_congr' (fun x hx ↦
    (Subtype.val_injective.extend_apply f (fun _ ↦ 0) ⟨x, hx⟩).trans (hg ⟨x, hx⟩)) z.property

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
