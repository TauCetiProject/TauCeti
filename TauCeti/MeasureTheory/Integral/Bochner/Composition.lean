/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals of operator families composed with fixed operators

Let `φ` be an integrable family of continuous linear maps `F →L[𝕜] G`, and let `P : G →L[𝕜] H` and
`R : E →L[𝕜] F` be fixed continuous linear maps. Then the family `x ↦ P ∘ φ x ∘ R` is integrable
(`MeasureTheory.Integrable.clm_comp_comp`), and its integral is `P ∘ (∫ φ) ∘ R`
(`ContinuousLinearMap.integral_comp_comp`). This moves a Bochner integral of operators through
fixed maps changing the source and the target, for instance the inclusions and isomorphisms by
which operators on Euclidean function spaces are read on a manifold.
-/

public section

open MeasureTheory

variable {X 𝕜 E F G H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
  [NormedSpace 𝕜 H]

/-- Composing an integrable family `φ` of continuous linear maps with fixed continuous linear maps
on both sides gives an integrable family `x ↦ P ∘ φ x ∘ R`. -/
theorem MeasureTheory.Integrable.clm_comp_comp (P : G →L[𝕜] H) (R : E →L[𝕜] F)
    {φ : X → F →L[𝕜] G} (hφ : Integrable φ μ) : Integrable (fun x ↦ P ∘L φ x ∘L R) μ :=
  (ContinuousLinearMap.compL 𝕜 E G H P).integrable_comp
    (((ContinuousLinearMap.compL 𝕜 E F G).flip R).integrable_comp hφ)

end NontriviallyNormedField

variable [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [NormedSpace 𝕜 H]

/-- **The integral commutes with fixed compositions.** For an integrable family `φ` of continuous
linear maps and fixed continuous linear maps `P` and `R`, `∫ P ∘ φ x ∘ R = P ∘ (∫ φ) ∘ R`. -/
theorem ContinuousLinearMap.integral_comp_comp [NormedSpace ℝ G] [NormedSpace ℝ H]
    [CompleteSpace G] [CompleteSpace H] (P : G →L[𝕜] H) (R : E →L[𝕜] F) {φ : X → F →L[𝕜] G}
    (hφ : Integrable φ μ) : ∫ x, P ∘L φ x ∘L R ∂μ = P ∘L (∫ x, φ x ∂μ) ∘L R := by
  ext v
  rw [integral_apply (hφ.clm_comp_comp P R), comp_apply, comp_apply, integral_apply hφ,
    ← P.integral_comp_comm (hφ.apply_continuousLinearMap _)]
  rfl
