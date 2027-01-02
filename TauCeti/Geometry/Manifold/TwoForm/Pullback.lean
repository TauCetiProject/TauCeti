/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TwoForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Kernels of pulled-back smooth two-forms

If the derivative of a smooth map is surjective, the kernel of a pulled-back two-form is the
preimage of the original kernel under that derivative
(`TauCeti.SmoothTwoForm.ker_bilinFormAt_mpullback`), on manifolds of class `C¹`. This holds
pointwise for any map whose derivative carries one form to the other at a point
(`TauCeti.SmoothTwoForm.ker_bilinFormAt_of_eval₂_mfderiv_eq`), such as a partial
diffeomorphism matching two forms on its source. This identity supports the nondegeneracy
criterion for descended symplectic forms. If the derivative is bijective, for instance for a
diffeomorphism, the pullback is nondegenerate at a point exactly when the original form is
nondegenerate at its image (`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_mpullback_iff`).
The same holds pointwise for any map whose differential at a point is bijective and carries one
form to the other there
(`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq`), such as a partial
diffeomorphism which is symplectic at that point.
In particular, a two-form invariant under the translation by `g` of an action by smooth maps is
nondegenerate at `g • y` exactly when it is nondegenerate at `y`
(`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_smul_iff`), and likewise for a two-form invariant
under a diffeomorphism (`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_diffeomorph_iff`).

The pullback of a smooth two-form along a `C¹` map is continuous
(`TauCeti.SmoothTwoForm.isSmoothForm_mpullback`). The pullback of a constant two-form along a map
on an open subset of a normed space evaluates through the Fréchet derivative of the map
(`TauCeti.SmoothTwoForm.eval₂_mpullback_const`).
-/

public section

open Function TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.SmoothTwoForm

variable {E H Z E' H' Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Z] [ChartedSpace H Z]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Q] [ChartedSpace H' Q]
  {p : Z → Q}

section Kernel

variable [IsManifold I 1 Z] [IsManifold J 1 Q]

/-- If the derivative of `p` at `z` is surjective and carries `η` to `θ` at `z`, as tensors on
`T_z Z`, the null space of `θ` at `z` is the preimage under `dp_z` of the null space of `η` at
`p z`. -/
theorem ker_bilinFormAt_of_eval₂_mfderiv_eq {θ : SmoothForm I Z ℝ 2} {η : SmoothForm J Q ℝ 2}
    {z : Z} (hdp : Surjective (mfderiv I J p z))
    (h : ∀ v w : TangentSpace I z,
      η.eval₂ (p z) (mfderiv I J p z v) (mfderiv I J p z w) = θ.eval₂ z v w) :
    LinearMap.ker (θ.bilinFormAt z) =
      (LinearMap.ker (η.bilinFormAt (p z))).comap (mfderiv I J p z).toLinearMap := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
  refine ⟨fun hv ↦ LinearMap.ext fun u ↦ ?_, fun hv ↦ LinearMap.ext fun w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hdp u
    have hw := LinearMap.congr_fun hv w
    simp only [SmoothForm.bilinFormAt_apply, LinearMap.zero_apply] at hw ⊢
    rw [h, hw]
  · have hw := LinearMap.congr_fun hv (mfderiv I J p z w)
    simp only [SmoothForm.bilinFormAt_apply, LinearMap.zero_apply] at hw ⊢
    rw [← h, hw]

/-- If the derivative of `p` at `z` is surjective, the null space of the pullback `p^* η` at `z`
is the preimage under `dp_z` of the null space of `η` at `p z`. -/
theorem ker_bilinFormAt_mpullback (hp : ContMDiff I J ∞ p) (η : SmoothForm J Q ℝ 2) {z : Z}
    (hdp : Surjective (mfderiv I J p z)) :
    LinearMap.ker ((SmoothForm.mpullback p hp η).bilinFormAt z) =
      (LinearMap.ker (η.bilinFormAt (p z))).comap (mfderiv I J p z).toLinearMap :=
  ker_bilinFormAt_of_eval₂_mfderiv_eq hdp fun _ _ ↦ (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm

end Kernel

variable [IsManifold I ∞ Z] [IsManifold J ∞ Q]

/-- If the derivative of `p` at `z` is bijective and carries `η` at `p z` to `θ` at `z`,
`η (dp_z v) (dp_z w) = θ v w`, then `θ` is nondegenerate at `z` exactly when `η` is nondegenerate
at `p z`. Only the derivative at `z` enters, so `p` need not be smooth. -/
theorem nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq {θ : SmoothTwoForm I Z}
    {η : SmoothTwoForm J Q} {z : Z} (hdp : Bijective (mfderiv I J p z))
    (h : ∀ v w : TangentSpace I z,
      η.eval₂ (p z) (mfderiv I J p z v) (mfderiv I J p z w) = θ.eval₂ z v w) :
    (θ.bilinFormAt z).Nondegenerate ↔ (η.bilinFormAt (p z)).Nondegenerate :=
  nondegenerate_bilinFormAt_iff_of_eval₂_eq
    (LinearEquiv.ofBijective (mfderiv I J p z).toLinearMap hdp) fun v w ↦
      (SmoothForm.bilinFormAt_apply _ _ _ _).trans (h v w)

/-- If the derivative of `p` at `z` is bijective, the pullback `p^* η` is nondegenerate at `z`
exactly when `η` is nondegenerate at `p z`. -/
theorem nondegenerate_bilinFormAt_mpullback_iff (hp : ContMDiff I J ∞ p) (η : SmoothTwoForm J Q)
    {z : Z} (hdp : Bijective (mfderiv I J p z)) :
    ((SmoothForm.mpullback p hp η).bilinFormAt z).Nondegenerate ↔
      (η.bilinFormAt (p z)).Nondegenerate :=
  nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq hdp fun _ _ ↦
    (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm

/-- If a two-form `η` is invariant under the translation by `g` of a group acting by smooth maps,
then `η` is nondegenerate at `g • y` exactly when it is nondegenerate at `y`. -/
theorem nondegenerate_bilinFormAt_smul_iff {G : Type*} [Group G] [MulAction G Z]
    [ContMDiffConstSMul I ∞ G Z] {g : G} {η : SmoothTwoForm I Z}
    (hη : SmoothForm.mpullback (fun x ↦ g • x) (contMDiff_const_smul g) η = η) (y : Z) :
    (η.bilinFormAt (g • y)).Nondegenerate ↔ (η.bilinFormAt y).Nondegenerate := by
  have hd : Bijective (mfderiv I I (fun x ↦ g • x) y) :=
    ⟨ContMDiffConstSMul.injective_mfderiv_const_smul (n := ∞) (by simp) g y,
      fun w ↦ ⟨_, ContMDiffConstSMul.mfderiv_smul_mfderiv_inv_smul (n := ∞) (by simp) g y rfl w⟩⟩
  conv_rhs => rw [← hη]
  exact (nondegenerate_bilinFormAt_mpullback_iff _ _ hd).symm

/-- If a two-form `η` is invariant under a diffeomorphism `φ`, then `η` is nondegenerate at `φ z`
exactly when it is nondegenerate at `z`. -/
theorem nondegenerate_bilinFormAt_diffeomorph_iff (φ : Z ≃ₘ⟮I, I⟯ Z) {η : SmoothTwoForm I Z}
    (hη : SmoothForm.mpullback φ φ.contMDiff η = η) (z : Z) :
    (η.bilinFormAt (φ z)).Nondegenerate ↔ (η.bilinFormAt z).Nondegenerate := by
  have hinv := φ.isInvertible_mfderiv (x := z) (by simp)
  conv_rhs => rw [← hη]
  exact (nondegenerate_bilinFormAt_mpullback_iff _ _ ⟨hinv.injective, hinv.surjective⟩).symm

/-- The pullback `p^* η` of a smooth two-form along a `C¹` map is continuous. -/
theorem isSmoothForm_mpullback {η : SmoothTwoForm J Q} (hp : ContMDiff I J 1 p) :
    IsSmoothForm I 0 (mpullback I J p η.val) :=
  ((SmoothForm.isSmoothForm η).of_le (by simp)).mpullback (by simpa using hp)

/-- The pullback of a constant two-form along a map `ψ` on an open subset of a normed space
evaluates through the Fréchet derivative of `ψ`. -/
theorem eval₂_mpullback_const {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : X →L[ℝ] X →L[ℝ] ℝ} (hΩ : ∀ v, Ω v v = 0)
    {ψ : V → X} {U : Opens V} (hψ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, X) ∞ (ψ ∘ (Subtype.val : U → V))) (y : U)
    (v w : TangentSpace 𝓘(ℝ, V) y) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback _ hψ (const Ω)) y v w =
      Ω (fderiv ℝ ψ y v) (fderiv ℝ ψ y w) := by
  rw [SmoothForm.eval₂_mpullback, Manifold.mfderiv_comp_subtype_val_apply_eq_fderiv,
    Manifold.mfderiv_comp_subtype_val_apply_eq_fderiv]
  -- `NormedSpace.fromTangentSpace` on `X` is the identity, by definition of the tangent spaces.
  exact const_model_apply Ω hΩ _ _ _

end TauCeti.SmoothTwoForm
