/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Contraction
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Interior

/-!
# A lower bound for the component of a two-form along a unit vector field

Let `M` be an oriented Riemannian four-manifold with a smooth unit vector field `T` and its dual
one-form `σ = ⟪T, ·⟫`, and let `F` be a compactly supported two-form. The part `σ ∧ ι_T F` of `F`
along `T` has the pointwise norm of `ι_T F`, so by Cauchy–Schwarz

`(∫_M ⟨σ ∧ ι_T F, η⟩ vol)² ≤ ∫_M |ι_T F|² vol * ∫_M |η|² vol`

for every compactly supported two-form `η`
(`TauCeti.SmoothForm.sq_integralTopForm_inner_wedge_interior_le`). If `ι_T α = 0`, then
`F ∧ α = 2 ⟨σ ∧ ι_T F, α⁺⟩ vol`, and so

`(∫_M F ∧ α)² ≤ 4 ∫_M |ι_T F|² vol * ∫_M |α⁺|² vol`.

On a product `S¹ × Y` with `T = ∂ₛ` the second bound applies to the closed two-forms `α` pulled back
from `Y`. It bounds the energy `∫ |ι_T F|²` of a closed form `F` below by a constant that depends
only on the de Rham class of `F`, and is positive when that class pairs nontrivially with a class
pulled back from `Y`.

## Main results

* `TauCeti.SmoothForm.sq_integralTopForm_wedge_le_of_interior_eq_zero`: the lower bound for
  `∫_M |ι_T F|² vol`.
-/

public section

noncomputable section

open Module Bundle
open scoped RealInnerProductSpace Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M] (o : Manifold.Orientation I M (Fin (2 + 2)))
  {T : (x : M) → TangentSpace I x}

/-- **The component of a two-form along a unit vector field is bounded below by its wedge
products.** On an oriented Riemannian four-manifold, let `T` be a smooth unit vector field, and let
`F` and `α` be compactly supported two-forms with `ι_T α = 0`. Then
`(∫_M F ∧ α)² ≤ 4 ∫_M |ι_T F|² vol * ∫_M |α⁺|² vol`. For closed forms on a closed manifold the left
side only depends on the de Rham classes of `F` and `α`. -/
theorem sq_integralTopForm_wedge_le_of_interior_eq_zero
    (hT : ∀ x, ‖T x‖ = 1) (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    {F α : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedForms I M 2)
    (hα : α ∈ compactlySupportedForms I M 2) (hαT : RoughForm.interior T α.val = 0) :
    integralTopForm o (RoughForm.wedge F.val α.val) ^ 2 ≤
      4 * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 1
        (RoughForm.interior T F.val x) (RoughForm.interior T F.val x) •
          riemannianVolumeForm o x) *
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((selfDualPart o α).val x) ((selfDualPart o α).val x) • riemannianVolumeForm o x) := by
  have h := sq_integralTopForm_inner_wedge_interior_le o hT hTs (fun _ ↦ rfl) hF
    (selfDualPart_mem_compactlySupportedForms o hα)
  rw [← RoughForm.two_smul_inner_wedge_interior_selfDualPart_smul_riemannianVolumeForm_eq_wedge o
    hT (fun _ ↦ rfl) F.val hαT, integralTopForm_smul, ← coe_selfDualPart, mul_pow]
  linarith

end TauCeti.SmoothForm
