/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Differentiation on open domains

For a `C^(n+1)` map on an open subset of a normed space, `ContMDiffMap.openFDeriv` bundles its
Fréchet derivative as a `C^n` map. The evaluation formula `ContMDiffMap.openFDeriv_apply` uses the
zero extension, and `ContMDiffMap.openFDeriv_apply_of_eq` allows any ambient extension.
-/

public section

noncomputable section

open TopologicalSpace
open scoped ContDiff Manifold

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

end ContMDiffMap
