/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# Pullbacks of smooth two-forms

If the derivative of a smooth map is surjective, the kernel of a pulled-back two-form is the
preimage of the original kernel under that derivative
(`TauCeti.SmoothTwoForm.ker_bilinFormAt_mpullback`). This holds pointwise for any map whose
derivative carries one form to the other at a point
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
(`TauCeti.SmoothTwoForm.isSmoothForm_mpullback`).

Restriction to open subsets preserves the evaluation of a pullback, even for a map that is
not differentiable (`TauCeti.SmoothTwoForm.eval₂_mfderiv_of_subtype_val_comp_eq`). This applies
to sections of continuous projections (`ContinuousMap.eval₂_mfderiv_restrictSection`).
If a smooth local section pulls the form back to zero at a point, a `C¹` atlas on the base
suffices to preserve that vanishing under restriction
(`ContinuousMap.mpullback_restrictSection_apply_eq_zero`). Under the same pointwise vanishing
hypothesis, a `C²` atlas suffices to compare the difference with the exterior derivative of
a restricted one-form (`ContinuousMap.eval₂_mpullback_restrictSection_sub_mextDerivₗ`).
-/

public section

open Function
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.SmoothTwoForm

section Pullback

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

end Pullback

/-! ### Restriction to open subsets -/

open TopologicalSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F H' B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]

/-- If `f : U → V` is the restriction of `g : B → M` to open subsets, evaluating the restricted
two-form through the differential of `f` gives the same value as evaluating the original form
through the differential of `g`. No differentiability of either map is required. -/
theorem eval₂_mfderiv_of_subtype_val_comp_eq {U : Opens B} {V : Opens M} {f : U → V} {g : B → M}
    (hfg : Subtype.val ∘ f = g ∘ Subtype.val) (σ : SmoothTwoForm I M) (b : U)
    (v w : TangentSpace J b) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal σ)
        (f b) (mfderiv J I f b v) (mfderiv J I f b w) =
      SmoothBundleForm.eval₂ σ (g b) (mfderiv J I g b v) (mfderiv J I g b w) := by
  have e := congrFun (TauCeti.mpullback_mpullback_subtype_val_of_comp_eq (I := J) hfg σ.val) b
  rw [mpullback_subtype_val_apply] at e
  have he := congrArg (fun φ ↦ φ ![v, w]) e
  erw [mpullback_apply_pair, mpullback_apply_pair g] at he
  rw [SmoothBundleForm.eval₂_apply, SmoothForm.coe_mpullback, SmoothBundleForm.eval₂_apply]
  exact he

variable {σ : SmoothTwoForm I M} (p : C(M, B)) {V : Opens B} {s : B → M}

/-- The restricted section pulls the restriction of `σ` back as `s` pulls back `σ`. -/
theorem _root_.ContinuousMap.eval₂_mfderiv_restrictSection (hs : ∀ b ∈ V, p (s b) = b) (b : V)
    (v w : TangentSpace J b) :
    SmoothBundleForm.eval₂
        (SmoothForm.mpullback (Subtype.val : V.comap p → M)
          contMDiff_subtypeVal σ) (Set.restrictSection p hs b)
        (mfderiv (M := V) (M' := V.comap p) J I (Set.restrictSection p hs) b v)
        (mfderiv (M := V) (M' := V.comap p) J I (Set.restrictSection p hs) b w) =
      SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) :=
  SmoothTwoForm.eval₂_mfderiv_of_subtype_val_comp_eq (J := J) (U := V) (V := V.comap p)
    (f := Set.restrictSection p hs) (g := s) (Set.MapsTo.restrict_commutes _ _ _ _) σ b v w

/-- If `s` pulls `σ` back to zero at `b ∈ V`, the restricted section pulls the restriction of
`σ` back to zero at that point. -/
theorem _root_.ContinuousMap.mpullback_restrictSection_apply_eq_zero [IsManifold J 1 B]
    (hsm : ContMDiffOn J I ∞ s V)
    (hs : ∀ b ∈ V, p (s b) = b) {b : B} (hb : b ∈ V)
    (hL : ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0) :
    (SmoothForm.mpullback _ (p.contMDiff_restrictSection hsm hs)
      (SmoothForm.mpullback (Subtype.val : V.comap p → M) contMDiff_subtypeVal σ)).val
        ⟨b, hb⟩ = 0 := by
  refine SmoothBundleForm.apply_eq_of_eval₂_eq (ψ := 0) fun v w ↦ ?_
  refine (SmoothForm.eval₂_mpullback _ (p.contMDiff_restrictSection hsm hs) _ ⟨b, hb⟩ v w).trans ?_
  refine (p.eval₂_mfderiv_restrictSection (σ := σ) (J := J) hs ⟨b, hb⟩ v w).trans ?_
  exact (hL v w).trans (by simp)

/-- If `s` pulls `σ` back to zero at `b ∈ V`, then at that point the form `sV^* σ - dγV`, for
the restricted section `sV` and the restriction `γV` of a one-form `γ` on `B`, evaluates as
`-dγ`. -/
theorem _root_.ContinuousMap.eval₂_mpullback_restrictSection_sub_mextDerivₗ [IsManifold J 2 B]
    (hsm : ContMDiffOn J I ∞ s V)
    (hs : ∀ b ∈ V, p (s b) = b) {b : B} (hb : b ∈ V)
    (hL : ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0)
    (γ : SmoothForm J B ℝ 1) (v w : TangentSpace J b) :
    SmoothBundleForm.eval₂
        (SmoothForm.mpullback _ (p.contMDiff_restrictSection hsm hs)
          (SmoothForm.mpullback (Subtype.val : V.comap p → M) contMDiff_subtypeVal σ) -
          mextDerivₗ J 1 (SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ))
        ⟨b, hb⟩ v w =
      -SmoothBundleForm.eval₂ (mextDerivₗ J 1 γ) b v w := by
  -- The tangent vectors at `⟨b, hb⟩` of `V` are those at `b` of `B`, so the evaluations are
  -- composed as terms rather than rewritten.
  have hP := congrArg (fun φ ↦ φ ![v, w])
    (p.mpullback_restrictSection_apply_eq_zero hsm hs hb hL)
  have hD := (congrArg (fun φ ↦ φ.val (⟨b, hb⟩ : V))
    (SmoothForm.mextDerivₗ_mpullback (Subtype.val : V → B) contMDiff_subtypeVal 1 γ)).trans
    (SmoothForm.coe_mpullback_subtype_val_apply (mextDerivₗ J 1 γ) ⟨b, hb⟩)
  refine (SmoothBundleForm.eval₂_sub _ _ _ _ _).trans ?_
  refine (congrArg (· - _) ((SmoothBundleForm.eval₂_apply _ _ _ _).trans hP)).trans ?_
  refine (congrArg (_ - ·) (SmoothBundleForm.eval₂_apply _ _ _ _)).trans ?_
  rw [hD, SmoothBundleForm.eval₂_apply]
  exact zero_sub _

end TauCeti.SmoothTwoForm
