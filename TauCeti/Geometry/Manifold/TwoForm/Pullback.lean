/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TwoForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.Algebra.SMul

/-!
# Kernels of pulled-back smooth two-forms

If the derivative of a smooth map is surjective, the kernel of a pulled-back two-form is the
preimage of the original kernel under that derivative
(`TauCeti.SmoothTwoForm.ker_bilinFormAt_mpullback`). This holds pointwise for any map whose
derivative carries one form to the other at a point
(`TauCeti.SmoothTwoForm.ker_bilinFormAt_of_eval₂_mfderiv_eq`), such as a partial
diffeomorphism matching two forms on its source. This identity supports the nondegeneracy
criterion for descended symplectic forms. If the derivative is bijective, for instance for a
diffeomorphism, the pullback is nondegenerate at a point exactly when the original form is
nondegenerate at its image (`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_mpullback_iff`).
More generally, a two-form is nondegenerate at a point exactly when a bilinear form carried to it
by a linear isomorphism of the tangent space is nondegenerate
(`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_eval₂_eq`). In particular, the same holds
pointwise for any map whose differential at a point is bijective and carries one form to the other
there
(`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq`), such as a partial
diffeomorphism which is symplectic at that point.
In particular, a two-form invariant under the translation by `g` of an action by smooth maps is
nondegenerate at `g • y` exactly when it is nondegenerate at `y`
(`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_smul_iff`), and likewise for a two-form invariant
under a diffeomorphism (`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_diffeomorph_iff`).
-/

public section

open Function
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.SmoothTwoForm

variable {E H Z E' H' Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {p : Z → Q}

/-- If the derivative of `p` at `z` is surjective and carries `η` to `θ` at `z`, as tensors on
`T_z Z`, the null space of `θ` at `z` is the preimage under `dp_z` of the null space of `η` at
`p z`. -/
theorem ker_bilinFormAt_of_eval₂_mfderiv_eq {θ : SmoothTwoForm I Z} {η : SmoothTwoForm J Q} {z : Z}
    (hdp : Surjective (mfderiv I J p z))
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
theorem ker_bilinFormAt_mpullback (hp : ContMDiff I J ∞ p) (η : SmoothTwoForm J Q) {z : Z}
    (hdp : Surjective (mfderiv I J p z)) :
    LinearMap.ker ((SmoothForm.mpullback p hp η).bilinFormAt z) =
      (LinearMap.ker (η.bilinFormAt (p z))).comap (mfderiv I J p z).toLinearMap :=
  ker_bilinFormAt_of_eval₂_mfderiv_eq hdp fun _ _ ↦ (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm

/-- If a linear isomorphism `e : T_z Z ≃ V` carries a bilinear form `B` on `V` to `θ` at `z`,
`B (e v) (e w) = θ v w`, then `θ` is nondegenerate at `z` exactly when `B` is. -/
theorem nondegenerate_bilinFormAt_iff_of_eval₂_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {θ : SmoothTwoForm I Z} {z : Z} {B : LinearMap.BilinForm ℝ V}
    (e : TangentSpace I z ≃ₗ[ℝ] V) (h : ∀ v w, B (e v) (e w) = θ.eval₂ z v w) :
    (θ.bilinFormAt z).Nondegenerate ↔ B.Nondegenerate := by
  have hB : LinearMap.BilinForm.congr e (θ.bilinFormAt z) = B := by
    ext a b
    obtain ⟨v, rfl⟩ := e.surjective a
    obtain ⟨w, rfl⟩ := e.surjective b
    rw [LinearMap.BilinForm.congr_apply, e.symm_apply_apply, e.symm_apply_apply,
      SmoothForm.bilinFormAt_apply, h]
  rw [← LinearMap.BilinForm.nondegenerate_congr_iff e, hB]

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

end TauCeti.SmoothTwoForm
