/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

/-!
# The codifferential is formally adjoint to `d` in `L²`

Through the embedding `TauCeti.compactlySupportedForms.toL2Form` of compactly supported smooth
forms into `L²Ωᵏ(M)`, the integral identities for the codifferential on an oriented boundaryless
Riemannian manifold become identities in `L²`: the exterior derivative
`d : L²Ωᵏ(M) → L²Ωᵏ⁺¹(M)` and the codifferential `d* : L²Ωᵏ⁺¹(M) → L²Ωᵏ(M)` form a formally
adjoint pair between adjacent degrees on compactly supported smooth forms, and the Hodge
Laplacian `Δ = d*d + dd*`, which preserves degree, is symmetric and nonnegative on the compactly
supported smooth forms in `L²Ωᵏ(M)`. The latter is the starting point for the self-adjoint
extensions of `Δ`.

## Main results

* `TauCeti.compactlySupportedForms.inner_toL2Form_mextDerivₗ`: `⟪dα, β⟫ = ⟪α, d*β⟫` in `L²`.
* `TauCeti.compactlySupportedForms.inner_toL2Form_hodgeLaplacian`: `⟪Δα, β⟫ = ⟪α, Δβ⟫` in `L²`.
* `TauCeti.compactlySupportedForms.inner_toL2Form_hodgeLaplacian_eq_add`:
  `⟪Δα, β⟫ = ⟪dα, dβ⟫ + ⟪d*α, d*β⟫` in `L²`.
* `TauCeti.compactlySupportedForms.inner_toL2Form_hodgeLaplacian_self_nonneg`: `0 ≤ ⟪Δα, α⟫`.
* `TauCeti.SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg`,
  `TauCeti.SmoothForm.sq_integralTopForm_inner_smul_riemannianVolumeForm_le`: the inner product of
  `L²Ωᵏ(M)` gives `0 ≤ ∫_M |α|² vol` and the Cauchy–Schwarz inequality
  `(∫_M ⟨α, β⟩ vol)² ≤ ∫_M |α|² vol * ∫_M |β|² vol` for compactly supported smooth forms.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {k : ℕ}

section Oriented

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {m l : ℕ}

namespace compactlySupportedForms

/-- On an oriented manifold the `L²` inner product of compactly supported smooth forms is the
integral of the top form `⟨α, β⟩ vol`. -/
theorem integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form
    [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin m))
    (α β : compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val.val x) (β.val.val x) •
          riemannianVolumeForm o x) =
      ⟪toL2Form I M k α, toL2Form I M k β⟫_ℝ := by
  have hcont := IsSmoothForm.continuous_alternatingFormInner
    (α.val.isSmoothForm.of_le (by simp)) (β.val.isSmoothForm.of_le (by simp))
  rw [inner_toL2Form, integralTopForm_smul_riemannianVolumeForm o hcont
    (hasCompactSupport_of_compactlySupportedForms α fun x h ↦ by simp [h])]

end compactlySupportedForms

variable [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceL2Form :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

namespace compactlySupportedForms

/-- On a compact oriented manifold, the integral of the top form `|α|² vol` is the squared `L²` norm
of the class of a smooth form `α`. -/
theorem integralTopForm_inner_self_smul_riemannianVolumeForm_eq_norm_toL2Form_sq [CompactSpace M]
    (o : Manifold.Orientation I M (Fin m)) (α : SmoothForm I M ℝ k) :
    integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) • riemannianVolumeForm o x) =
      ‖toL2Form I M k (ofCompactSpace I M k α)‖ ^ 2 := by
  have h := integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o
    (ofCompactSpace I M k α) (ofCompactSpace I M k α)
  simp only [coe_ofCompactSpace, real_inner_self_eq_norm_sq] at h
  exact h

variable [BoundarylessManifold I M] [T2Space M]

/-- **The codifferential is formally adjoint in `L²` to the exterior derivative on compactly
supported smooth forms**: on an oriented boundaryless Riemannian manifold,
`⟪dα, β⟫ = ⟪α, d*β⟫` in `L²` for compactly supported smooth forms `α` of degree `k` and `β` of
degree `k + 1`. -/
theorem inner_toL2Form_mextDerivₗ (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (α : compactlySupportedForms I M k) (β : compactlySupportedForms I M (k + 1)) :
    ⟪toL2Form I M (k + 1) (mextDerivₗ I M k α), toL2Form I M (k + 1) β⟫_ℝ =
      ⟪toL2Form I M k α, toL2Form I M k (codifferential o hkl β)⟫_ℝ := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  rw [← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o,
    ← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o, coe_mextDerivₗ,
    coe_codifferential]
  exact SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential o hkl α β
      (.inl α.property)

/-- **The Hodge Laplacian is symmetric in `L²`**: on an oriented boundaryless Riemannian
manifold, `⟪Δα, β⟫ = ⟪α, Δβ⟫` for compactly supported smooth `k`-forms `α` and `β`. -/
theorem inner_toL2Form_hodgeLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β : compactlySupportedForms I M k) :
    ⟪toL2Form I M k (hodgeLaplacian o hkl α), toL2Form I M k β⟫_ℝ =
      ⟪toL2Form I M k α, toL2Form I M k (hodgeLaplacian o hkl β)⟫_ℝ := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  rw [← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o,
    ← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o, coe_hodgeLaplacian,
    coe_hodgeLaplacian]
  exact SmoothForm.integralTopForm_inner_hodgeLaplacian_eq_inner_hodgeLaplacian o hkl α β
    (.inl α.property)

/-- **The Dirichlet pairing in `L²`**: on an oriented boundaryless Riemannian manifold, strictly
between degree `0` and the top degree, `⟪Δα, β⟫ = ⟪dα, dβ⟫ + ⟪d*α, d*β⟫` for compactly supported
smooth forms `α` and `β`. -/
theorem inner_toL2Form_hodgeLaplacian_eq_add (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + (l + 1) = m) (α β : compactlySupportedForms I M (k + 1)) :
    ⟪toL2Form I M (k + 1) (hodgeLaplacian o hkl α), toL2Form I M (k + 1) β⟫_ℝ =
      ⟪toL2Form I M (k + 1 + 1) (mextDerivₗ I M (k + 1) α),
          toL2Form I M (k + 1 + 1) (mextDerivₗ I M (k + 1) β)⟫_ℝ +
        ⟪toL2Form I M k (codifferential o hkl α), toL2Form I M k (codifferential o hkl β)⟫_ℝ := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  simp only [← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o,
    coe_hodgeLaplacian, coe_mextDerivₗ, coe_codifferential]
  exact SmoothForm.integralTopForm_inner_hodgeLaplacian_add_one_add_one o hkl α β
    (.inl α.property)

/-- **The Hodge Laplacian is nonnegative in `L²`**: on an oriented boundaryless Riemannian
manifold, `0 ≤ ⟪Δα, α⟫` for every compactly supported smooth form `α`. -/
theorem inner_toL2Form_hodgeLaplacian_self_nonneg (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : compactlySupportedForms I M k) :
    0 ≤ ⟪toL2Form I M k (hodgeLaplacian o hkl α), toL2Form I M k α⟫_ℝ := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  rw [← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o, coe_hodgeLaplacian]
  exact SmoothForm.integralTopForm_inner_hodgeLaplacian_self_nonneg o hkl α.property

end compactlySupportedForms

end Oriented

namespace SmoothForm

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M] {m : ℕ}

/-- **The `L²` energy of a compactly supported smooth form is nonnegative**, `0 ≤ ∫_M |α|² vol`, in
every dimension. In positive dimension
`TauCeti.RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg` needs neither
smoothness nor compact support. -/
theorem integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg
    (o : Manifold.Orientation I M (Fin m)) {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) :
    0 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
      riemannianVolumeForm o x) := by
  borelize M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  rw [compactlySupportedForms.integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o
    ⟨α, hα⟩ ⟨α, hα⟩]
  exact real_inner_self_nonneg

/-- **The Cauchy–Schwarz inequality for the `L²` pairing of forms**: compactly supported smooth
`k`-forms satisfy `(∫_M ⟨α, β⟩ vol)² ≤ ∫_M |α|² vol * ∫_M |β|² vol`. -/
theorem sq_integralTopForm_inner_smul_riemannianVolumeForm_le
    (o : Manifold.Orientation I M (Fin m)) {α β : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) (hβ : β ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) •
        riemannianVolumeForm o x) ^ 2 ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
          riemannianVolumeForm o x) *
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (β.val x) (β.val x) •
          riemannianVolumeForm o x) := by
  borelize M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have h := real_inner_mul_inner_self_le (compactlySupportedForms.toL2Form I M k ⟨α, hα⟩)
    (compactlySupportedForms.toL2Form I M k ⟨β, hβ⟩)
  simpa only [sq,
    ← compactlySupportedForms.integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o]
    using h

end SmoothForm

end TauCeti
