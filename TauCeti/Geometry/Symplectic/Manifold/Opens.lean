/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# Symplectic forms on open submanifolds

Pullback by the inclusion of an open submanifold does not change the bilinear form of a two-form
at any point, so it preserves nondegeneracy, pointwise and globally, and symplecticity.
The tangent-space symplectic form is transported by the canonical tangent-space equivalence,
so linear symplectic calculations on an open submanifold agree with ambient calculations.
For a local section of a continuous projection, restricting both the section and the form
preserves the evaluation of the pullback (`ContinuousMap.eval₂_mfderiv_restrictSection`).
A `C¹` atlas on the base suffices for vanishing of the restricted pullback, and a `C²` atlas
suffices for the comparison with the exterior derivative of a one-form.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, Section 3.1.
-/

public section

noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-- Restricting a two-form to an open submanifold does not change its bilinear form at any point:
the tangent spaces of the submanifold and of the ambient manifold are the same model space. -/
@[simp]
theorem bilinFormAt_mpullback_subtype_val {U : Opens M} (x : U) :
    (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ).bilinFormAt x =
      σ.bilinFormAt (x : M) := by
  ext v w
  simp only [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply,
    SmoothForm.coe_mpullback_subtype_val_apply]
  exact ((SmoothForm.bilinFormAt_apply σ x v w).trans (SmoothBundleForm.eval₂_apply σ x v w)).symm

/-- Restricting a two-form to an open submanifold does not change its value on a pair of tangent
vectors at any point. -/
theorem eval₂_mpullback_subtype_val {U : Opens M} (x : U) (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ) x
      v w = SmoothBundleForm.eval₂ σ (x : M) v w :=
  (SmoothBundleForm.eval₂_apply _ _ _ _).trans ((congrArg (fun φ ↦ φ ![v, w])
    (SmoothForm.coe_mpullback_subtype_val_apply σ x)).trans
      (SmoothBundleForm.eval₂_apply σ (x : M) _ _).symm)

/-- Pulling a two-form back along a map restricted to an open submanifold evaluates, at a point of
the submanifold, as the two-form at the image point through the differential of the map. -/
theorem eval₂_mpullback_comp_subtype_val {F HN N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace HN] {K : ModelWithCorners ℝ F HN} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold K ∞ N] {U : Opens M} {g : M → N}
    (hg : ContMDiff I K ∞ (g ∘ (Subtype.val : U → M))) (τ : SmoothTwoForm K N) (x : U)
    (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback _ hg τ) x v w =
      SmoothBundleForm.eval₂ τ (g x) (mfderiv I K g x v) (mfderiv I K g x w) := by
  rw [SmoothForm.eval₂_mpullback, Manifold.mfderiv_comp_subtype_val_apply,
    Manifold.mfderiv_comp_subtype_val_apply, Function.comp_apply]

/-- If a map `g` restricts on an open submanifold `U` to a smooth map `f`, then at a point of `U`
the two-form `τ` evaluated through the differential of `g` is the pullback of `τ` along `f`. -/
theorem eval₂_mfderiv_of_comp_subtype_val_eq {F HN N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace HN] {K : ModelWithCorners ℝ F HN} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold K ∞ N] {U : Opens M} {g : M → N} {f : U → N}
    (hf : ContMDiff I K ∞ f) (hgf : g ∘ Subtype.val = f) (τ : SmoothTwoForm K N) (x : U)
    (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ τ (g x) (mfderiv I K g x v) (mfderiv I K g x w) =
      SmoothBundleForm.eval₂ (SmoothForm.mpullback f hf τ) x v w := by
  have hg : ContMDiff I K ∞ (g ∘ (Subtype.val : U → M)) := hgf ▸ hf
  rw [← eval₂_mpullback_comp_subtype_val hg, SmoothForm.mpullback_congr hg hf hgf]

section

variable {F H' B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]
  (p : C(M, B)) {V : Opens B} {s : B → M}

/-- The restricted section pulls the restriction of `σ` back as `s` pulls back `σ`. -/
theorem _root_.ContinuousMap.eval₂_mfderiv_restrictSection (hs : ∀ b ∈ V, p (s b) = b) (b : V)
    (v w : TangentSpace J b) :
    SmoothBundleForm.eval₂
        (SmoothForm.mpullback (Subtype.val : V.comap p → M)
          contMDiff_subtypeVal σ) (Set.restrictSection p hs b)
        (mfderiv (M := V) (M' := V.comap p) J I (Set.restrictSection p hs) b v)
        (mfderiv (M := V) (M' := V.comap p) J I (Set.restrictSection p hs) b w) =
      SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) := by
  have hcomp : Subtype.val ∘ Set.restrictSection p hs = s ∘ Subtype.val :=
    Set.MapsTo.restrict_commutes _ _ _ _
  have e := congrFun (TauCeti.mpullback_mpullback_subtype_val_of_comp_eq
    (I := J) (U := V) (V := V.comap p) hcomp σ.val) b
  rw [mpullback_subtype_val_apply] at e
  have he := congrArg (fun φ ↦ φ ![v, w]) e
  erw [mpullback_apply_pair, mpullback_apply_pair s] at he
  erw [SmoothBundleForm.eval₂_apply, SmoothForm.coe_mpullback, SmoothBundleForm.eval₂_apply]
  exact he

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

end

/-- A two-form restricted to an open submanifold is nondegenerate at a point exactly when the
two-form is nondegenerate there. -/
theorem nondegenerate_bilinFormAt_mpullback_subtype_val_iff {U : Opens M} (x : U) :
    ((SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ).bilinFormAt
        x).Nondegenerate ↔ (σ.bilinFormAt (x : M)).Nondegenerate := by
  rw [bilinFormAt_mpullback_subtype_val]
  -- Both sides are nondegeneracy of the same form, on tangent spaces which are the model space.
  exact Iff.rfl

/-- A two-form which is nondegenerate at every point of an open submanifold restricts to a
nondegenerate form on it. -/
theorem isNondegenerate_mpullback_subtype_val_of_forall {U : Opens M}
    (h : ∀ x : U, (σ.bilinFormAt (x : M)).Nondegenerate) :
    IsNondegenerate (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ) :=
  isNondegenerate_iff_separatingLeft.2 fun x v hv ↦
    ((nondegenerate_bilinFormAt_mpullback_subtype_val_iff x).2 (h x)).1 v fun w ↦
      (SmoothForm.bilinFormAt_apply _ x v w).trans (hv w)

/-- A nondegenerate two-form restricts to a nondegenerate form on every open submanifold. -/
theorem IsNondegenerate.mpullback_subtype_val (hσ : σ.IsNondegenerate) (U : Opens M) :
    IsNondegenerate (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ) :=
  isNondegenerate_mpullback_subtype_val_of_forall fun x ↦ hσ.nondegenerate_bilinFormAt x

/-- Inclusion of an open submanifold transports its tangent-space symplectic form to the
ambient tangent-space form. -/
theorem IsNondegenerate.symplecticFormAt_mpullback_subtype_val_transport
    (hσ : σ.IsNondegenerate) {U : Opens M} (x : U) :
    ((hσ.mpullback_subtype_val U).symplecticFormAt x).transport
        (Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearEquiv =
      hσ.symplecticFormAt (x : M) := by
  rw [← SymplecticForm.isSymplectomorphism_iff_transport_eq,
    SymplecticForm.isSymplectomorphism_iff]
  intro v w
  simp only [IsNondegenerate.symplecticFormAt_apply, SmoothForm.eval₂_mpullback,
    Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.coe_coe]

/-- A symplectic form restricts to a symplectic form on every open submanifold. -/
theorem IsSymplectic.mpullback_subtype_val (hσ : σ.IsSymplectic) (U : Opens M) :
    IsSymplectic (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ) :=
  ⟨hσ.isClosed.mpullback _ _, hσ.isNondegenerate.mpullback_subtype_val U⟩

end TauCeti.SmoothTwoForm
