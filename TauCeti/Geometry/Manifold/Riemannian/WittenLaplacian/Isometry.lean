/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.HodgeStar
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Naturality

/-!
# The Witten Laplacian under local isometries

Let `φ : M → N` be an orientation-preserving local Riemannian isometry between oriented
Riemannian manifolds of the same dimension, and `f` a smooth function on `N`. Pullback along `φ`
carries the Witten operators of `f` on `N` to those of `f ∘ φ` on `M`:

* the Witten differential, `d_t^{f ∘ φ} φ^* α = φ^* d_t^f α`, for every smooth map `φ`
  (`TauCeti.wittenExtDerivₗ_mpullback`);
* the Witten codifferential, `d_t^{*, f ∘ φ} φ^* β = φ^* d_t^{*, f} β`
  (`TauCeti.IsLocalRiemannianIsometry.wittenCodifferential_mpullback`), since multiplication by
  `e^{± t f}` and the codifferential both commute with pullback;
* the Witten Laplacian, `Δ_t^{f ∘ φ} φ^* α = φ^* Δ_t^f α`
  (`TauCeti.IsLocalRiemannianIsometry.wittenLaplacian_mpullback`).

If `φ` is moreover an open embedding, the `L²` pairing of forms is preserved as well, so the
quadratic form of the Witten Laplacian is transported:

`∫_M ⟨Δ_t^{f ∘ φ} φ^* α, φ^* α⟩ vol_M = ∫_N ⟨Δ_t^f α, α⟩ vol_N`

for forms `α` with `⟨Δ_t^f α, α⟩` supported in the image of `φ`
(`TauCeti.IsLocalRiemannianIsometry.integralTopForm_inner_wittenLaplacian_mpullback`). In Witten's
analytic proof of the Morse inequalities, the quadratic form of `Δ_t` is localized near the
critical points of a Morse function by the IMS formula
(`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ`). When the metric is Euclidean near
each critical point, this transport along an isometric chart `φ` reduces each localized piece to
the quadratic form of the Witten Laplacian of `f ∘ φ` on the model side. On the whole model space,
in degrees strictly between `0` and the top degree, the Hessian term of that Witten Laplacian is
described by Witten's frame formula (`TauCeti.wittenHessianEnd_model_apply`).

## Main results

* `TauCeti.IsLocalRiemannianIsometry.wittenCodifferential_mpullback`: the Witten codifferential
  commutes with pullback along an orientation-preserving local isometry.
* `TauCeti.IsLocalRiemannianIsometry.wittenLaplacian_mpullback`: so does the Witten Laplacian.
* `TauCeti.IsLocalRiemannianIsometry.integralTopForm_inner_wittenLaplacian_mpullback`: an
  orientation-preserving local isometry which is an open embedding transports the quadratic form
  of the Witten Laplacian.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (the localization of the Witten Laplacian near the critical points).
-/

public section

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsLocalRiemannianIsometry

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)} {o' : Manifold.Orientation J N (Fin m)}
  {φ : M → N}

/-- The Witten codifferential commutes with pullback along an orientation-preserving local
Riemannian isometry `φ`: `d_t^{*, f ∘ φ} φ^* β = φ^* d_t^{*, f} β`. -/
theorem wittenCodifferential_mpullback (hφ : IsLocalRiemannianIsometry I J φ)
    (ho : ∀ x, o.IsOrientationPreservingAt o' φ x) (f : C^∞⟮J, N; ℝ⟯) (t : ℝ)
    (hkl : k + 1 + l = m) (β : SmoothForm J N ℝ (k + 1)) :
    wittenCodifferential o (f.comp ⟨φ, hφ.contMDiff⟩) t hkl
        (SmoothForm.mpullback φ hφ.contMDiff β) =
      SmoothForm.mpullback φ hφ.contMDiff (wittenCodifferential o' f t hkl β) := by
  rw [wittenCodifferential_def, wittenCodifferential_def, expSMulEquiv_mpullback,
    hφ.codifferential_mpullback ho, expSMulEquiv_mpullback]

/-- The Witten Laplacian commutes with pullback along an orientation-preserving local Riemannian
isometry `φ`: `Δ_t^{f ∘ φ} φ^* α = φ^* Δ_t^f α`. -/
theorem wittenLaplacian_mpullback (hφ : IsLocalRiemannianIsometry I J φ)
    (ho : ∀ x, o.IsOrientationPreservingAt o' φ x) (f : C^∞⟮J, N; ℝ⟯) (t : ℝ)
    (hkl : k + l = m) (α : SmoothForm J N ℝ k) :
    wittenLaplacian o (f.comp ⟨φ, hφ.contMDiff⟩) t hkl (SmoothForm.mpullback φ hφ.contMDiff α) =
      SmoothForm.mpullback φ hφ.contMDiff (wittenLaplacian o' f t hkl α) := by
  rw [wittenLaplacian_def, wittenLaplacian_def]
  exact SmoothForm.laplacian_mpullback hφ.contMDiff
    (fun k α ↦ wittenExtDerivₗ_mpullback hφ.contMDiff f t α)
    (fun hkl β ↦ hφ.wittenCodifferential_mpullback ho f t hkl β) hkl α

/-- **An orientation-preserving local Riemannian isometry `φ` which is an open embedding
transports the quadratic form of the Witten Laplacian**:
`∫_M ⟨Δ_t^{f ∘ φ} φ^* α, φ^* α⟩ vol_M = ∫_N ⟨Δ_t^f α, α⟩ vol_N`, provided the top form
`⟨Δ_t^f α, α⟩ vol_N` is supported in the image of `φ`. -/
theorem integralTopForm_inner_wittenLaplacian_mpullback (hφ : IsLocalRiemannianIsometry I J φ)
    (hφ' : Topology.IsOpenEmbedding φ) (ho : ∀ x, o.IsOrientationPreservingAt o' φ x)
    (f : C^∞⟮J, N; ℝ⟯) (t : ℝ) (hkl : k + l = m) {α : SmoothForm J N ℝ k}
    (hα : tsupport (α := F [⋀^Fin m]→L[ℝ] ℝ)
      (fun y ↦ alternatingFormInner (TangentSpace J y) k ((wittenLaplacian o' f t hkl α).val y)
        (α.val y) • riemannianVolumeForm o' y : RoughForm J N ℝ m) ⊆ range φ) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o (f.comp ⟨φ, hφ.contMDiff⟩) t hkl
          (SmoothForm.mpullback φ hφ.contMDiff α)).val x)
        ((SmoothForm.mpullback φ hφ.contMDiff α).val x) • riemannianVolumeForm o x) =
      integralTopForm o' (fun y ↦ alternatingFormInner (TangentSpace J y) k
        ((wittenLaplacian o' f t hkl α).val y) (α.val y) • riemannianVolumeForm o' y) := by
  rw [hφ.wittenLaplacian_mpullback ho]
  simpa only [SmoothForm.coe_mpullback] using hφ.integralTopForm_inner_mpullback hφ' ho hα

end IsLocalRiemannianIsometry

end TauCeti
