/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals of operators composed with continuous linear equivalences

Composing a family `φ` of continuous linear maps with fixed continuous linear equivalences on both
sides commutes with the Bochner integral, `∫ b ∘ φ x ∘ a = b ∘ (∫ φ) ∘ a`
(`ContinuousLinearEquiv.integral_comp_comp`). For general continuous linear maps in place of `a` and
`b` this is `ContinuousLinearMap.integral_comp_comp`
(`TauCeti/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean`), which needs `φ` to be
integrable. For equivalences no integrability is needed, because composing with them is invertible.
-/

public section

open MeasureTheory

namespace ContinuousLinearEquiv

/-- **The integral commutes with composition with fixed equivalences.** For any family `φ` of
continuous linear maps, integrable or not, and continuous linear equivalences `a` and `b`,
`∫ b ∘ φ x ∘ a = b ∘ (∫ φ) ∘ a`. -/
theorem integral_comp_comp {X 𝕜 E F G H : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedSpace ℝ G] [NormedSpace ℝ H]
    (b : G ≃L[𝕜] H) (a : E ≃L[𝕜] F) (φ : X → F →L[𝕜] G) :
    ∫ x, (b : G →L[𝕜] H) ∘L φ x ∘L (a : E →L[𝕜] F) ∂μ =
      (b : G →L[𝕜] H) ∘L (∫ x, φ x ∂μ) ∘L (a : E →L[𝕜] F) := by
  have h (T : F →L[𝕜] G) : a.symm.arrowCongr b T = (b : G →L[𝕜] H) ∘L T ∘L (a : E →L[𝕜] F) := by
    ext v
    simp
  simpa only [h] using (a.symm.arrowCongr b).integral_comp_comm φ

end ContinuousLinearEquiv
