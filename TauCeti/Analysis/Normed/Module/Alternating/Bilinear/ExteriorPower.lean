/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.Bilinear

/-!
# Skew bilinear maps as linear maps on bivectors

A skew continuous bilinear map `B : E →L[𝕜] E →L[𝕜] F` is a continuous alternating map in two
arguments, namely half of its alternatization `ContinuousAlternatingMap.alternatizeBilinCLM`. By the
universal property of the exterior power it is a linear map on `⋀² E`, whose value at `v ∧ w` is
`B v w`.

This is separate from `TauCeti.Analysis.Normed.Module.Alternating.Bilinear` so that the users of
that file do not import the exterior power.

## Main results

* `alternatingMapLinearEquiv_inv_two_smul_alternatizeBilinCLM_apply_ιMulti_of_skew`:
  a skew `B`, read as a linear map on bivectors, sends `v ∧ w` to `B v w`.
-/

public section

namespace TauCeti.ContinuousAlternatingMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A skew bilinear map `B`, read as a linear map on bivectors through half its alternatization,
sends `v ∧ w` to `B v w`. -/
lemma alternatingMapLinearEquiv_inv_two_smul_alternatizeBilinCLM_apply_ιMulti_of_skew
    [NeZero (2 : 𝕜)] {B : E →L[𝕜] E →L[𝕜] F} (hB : ∀ v w, B w v = -B v w) (v w : E) :
    exteriorPower.alternatingMapLinearEquiv
        ((2⁻¹ : 𝕜) • alternatizeBilinCLM 𝕜 E F B).toAlternatingMap
        (exteriorPower.ιMulti 𝕜 2 ![v, w]) = B v w := by
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    ContinuousAlternatingMap.coe_toAlternatingMap,
    inv_two_smul_alternatizeBilinCLM_apply_of_skew hB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

end TauCeti.ContinuousAlternatingMap
