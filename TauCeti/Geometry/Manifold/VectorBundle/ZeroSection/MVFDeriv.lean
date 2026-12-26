/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection

/-!
# Derivatives of fibre coordinates along vertical vectors

Let `Φ` be a map from the total space of a vector bundle into a manifold `M`, and `ν : M → G` a
function into a normed space such that `ν ∘ Φ` is linear, `w ↦ Λ w`, on the fibre over `b`. Then
the derivative of `ν` at `Φ 0_b` sends the image under `dΦ` of the vertical vector `w` at `0_b`
to `Λ w` (`TauCeti.Bundle.mvfderiv_mfderiv_zeroSectionTangentEquiv_symm`). The vertical vector is
the velocity of the scalar line `t ↦ t • w` (`TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr`),
along which `ν ∘ Φ` is `t ↦ t • Λ w`.

This reads off the derivative of a fibre coordinate of a tubular neighbourhood, such as
`σ⁻¹ ∘ pr₂ ∘ e ∘ Φ⁻¹` for a trivialization `e` of the bundle, on the image of the fibres.
-/

public section

open Bundle
open scoped Manifold

namespace TauCeti.Bundle

variable {𝕜 B E H F EM HM M G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module 𝕜 (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The derivative of a fibre coordinate along vertical vectors.** Let `Φ` be a map from the
total space of a vector bundle into `M` and `ν : M → G` a function such that `ν ∘ Φ` restricts to
a linear map `Λ` on the fibre over `b`. Then `dν` sends the image under `dΦ` of the vertical vector
`w` at the zero vector over `b` to `Λ w`. -/
theorem mvfderiv_mfderiv_zeroSectionTangentEquiv_symm {Φ : TotalSpace F V → M} {ν : M → G}
    {b : B} (hΦ : MDifferentiableAt (I.prod 𝓘(𝕜, F)) IM Φ (zeroSection F V b))
    (hν : MDifferentiableAt IM 𝓘(𝕜, G) ν (Φ (zeroSection F V b)))
    (Λ : V b →ₗ[𝕜] G) (hΛ : ∀ w, ν (Φ ⟨b, w⟩) = Λ w) (w : V b) :
    mvfderiv IM ν (Φ (zeroSection F V b)) (mfderiv (I.prod 𝓘(𝕜, F)) IM Φ (zeroSection F V b)
      ((zeroSectionTangentEquiv (I := I) b).symm (0, w))) = Λ w := by
  have hcd : MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun t : 𝕜 ↦ (⟨b, t • w⟩ : TotalSpace F V)) 0 := by
    simpa only [one_smul] using (TotalSpace.hasMFDerivAt_smul_curve (IB := I)
      (⟨b, w⟩ : TotalSpace F V) (hasDerivAt_id' (0 : 𝕜))).mdifferentiableAt
  have hc0 : (⟨b, (0 : 𝕜) • w⟩ : TotalSpace F V) = zeroSection F V b := by
    simp [zeroSection]
  -- Along the scalar line through `w`, `ν ∘ Φ` is `t ↦ t • Λ w`.
  have hline : (ν ∘ Φ) ∘ (fun t : 𝕜 ↦ (⟨b, t • w⟩ : TotalSpace F V)) = fun t ↦ t • Λ w :=
    funext fun t ↦ by simp only [Function.comp_apply, hΛ, map_smul]
  have hd : HasFDerivAt (fun t : 𝕜 ↦ t • Λ w) ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (Λ w)) 0 :=
    (hasFDerivAt_id (0 : 𝕜)).smul_const _
  rw [← mvfderiv_comp_apply _ hν hΦ, zeroSectionTangentEquiv_symm_inr]
  refine (mvfderiv_comp_apply_of_eq (0 : 𝕜) (hν.comp _ hΦ) hcd hc0 (1 : 𝕜)).symm.trans ?_
  rw [hline, mvfderiv_eq_fderiv, hd.fderiv]
  -- `NormedSpace.fromTangentSpace 0` is the identity of `𝕜`.
  exact one_smul 𝕜 (Λ w)

end TauCeti.Bundle
