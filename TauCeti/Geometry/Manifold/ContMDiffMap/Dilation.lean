/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Topology.Algebra.Support
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Dilations of compactly supported smooth functions

For a scalar `t ≠ 0`, the substitution `ζ ↦ ζ (t • ·)` permutes the compactly supported `C^n`
functions on a normed space, with inverse `ζ ↦ ζ (t⁻¹ • ·)`. A statement about all of them is
therefore equivalent to the same statement about their dilates
(`ContMDiffMap.forall_hasCompactSupport_comp_smul_iff`).
-/

public section

open scoped ContDiff Manifold

namespace ContMDiffMap

variable {𝕜 E V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] {n : ℕ∞ω}

/-- For `t ≠ 0`, a property holds for the dilates `X ↦ ζ (t • X)` of all compactly supported `C^n`
functions `ζ` exactly when it holds for all compactly supported `C^n` functions. -/
theorem forall_hasCompactSupport_comp_smul_iff {t : 𝕜} (ht : t ≠ 0) {P : (E → V) → Prop} :
    (∀ ζ : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, V), V⟯, HasCompactSupport ζ → P fun X ↦ ζ (t • X)) ↔
      ∀ ζ : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, V), V⟯, HasCompactSupport ζ → P ζ := by
  have hs (s : 𝕜) : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) n fun X : E ↦ s • X :=
    (contDiff_const_smul s).contMDiff
  refine ⟨fun h ζ hζ ↦ ?_, fun h ζ hζ ↦ h (ζ.comp ⟨_, hs t⟩) (hζ.comp_smul ht)⟩
  refine (congrArg P (funext fun X ↦ ?_)).mp
    (h (ζ.comp ⟨_, hs t⁻¹⟩) (hζ.comp_smul (inv_ne_zero ht)))
  exact congrArg ζ (inv_smul_smul₀ ht X)

end ContMDiffMap
