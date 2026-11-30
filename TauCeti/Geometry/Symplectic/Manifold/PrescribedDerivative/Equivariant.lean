/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.PrescribedDerivative
public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Equivariant
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Equivariant symplectic neighbourhood germs with a prescribed ambient derivative

Let a compact Lie group `G` act smoothly on manifolds `M` and `N` preserving closed two-forms `θ`
on `M` and `σ` on `N`, let `f : Q → M` be a compact embedded submanifold with `G`-invariant image,
such as a compact submanifold of fixed points, along which `θ` is nondegenerate, and let `Ψ` be a
partial diffeomorphism from `M` to `N`, defined near `f(Q)` and commuting with the action, whose
differential at every point of `f(Q)` is a linear symplectic map:
`σ(dΨ v, dΨ w) = θ(v, w)` for all tangent vectors `v`, `w` of `M` at that point. Then `Ψ` can be
corrected to an equivariant diffeomorphism of invariant neighbourhoods pulling `σ` back to `θ`,
without changing it to first order along `f(Q)`
(`TauCeti.SmoothTwoForm.exists_equivariant_diffeomorph_opens_mfderiv_eq_of_eval₂_eq`).

This is the equivariant form of
`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq_of_eval₂_eq`. The correction is
`φ = Ψ ∘ Θ`, where `Θ` is given by the equivariant relative Moser theorem
(`TauCeti.SmoothTwoForm.exists_equivariant_diffeomorph_fix_embedding_eventually_mpullback_eq`)
applied to `θ` and `Ψ^* σ` on the largest invariant open subset of the source of `Ψ`
(`TopologicalSpace.Opens.invariantCore`). There both forms are invariant, since `Ψ` commutes with
the action, and they agree along `f(Q)`, so `Θ` commutes with the action, fixes `f(Q)` and has
identity differential along it. The neighbourhood on which `Θ` pulls `Ψ^* σ` back to `θ` is
shrunk to its invariant core, so `φ` is defined on an invariant open set, and it commutes with the
action because `Ψ` and `Θ` do.

Combined with an equivariant realization of a bundle isomorphism along `f(Q)` as the differential
of a partial diffeomorphism
(`TauCeti.SmoothEmbedding.exists_equivariant_partialDiffeomorph_mfderiv_eq`), this gives equivariant
symplectic neighbourhood germs along submanifolds of fixed points, the local models of
Hamiltonian group actions near their fixed components.

## Main results

* `TauCeti.SmoothTwoForm.exists_equivariant_diffeomorph_opens_mfderiv_eq_of_eval₂_eq`: an
  equivariant partial diffeomorphism whose differential carries `σ` to `θ` along a compact
  embedded submanifold with invariant image agrees to first order along it with an equivariant
  diffeomorphism of invariant neighbourhoods pulling `σ` back to `θ`.

## References

* V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 22 (equivariant Moser and Darboux theorems).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 7.4 and Homework 21.
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothTwoForm

variable {E F HM HN M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HM] [TopologicalSpace HN]
  {I : ModelWithCorners ℝ E HM} [I.Boundaryless] {K : ModelWithCorners ℝ F HN}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [TopologicalSpace N] [ChartedSpace HN N] [IsManifold K ∞ N]
  {E' HQ Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace HQ] {J : ModelWithCorners ℝ E' HQ} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold J ∞ Q] [CompactSpace Q]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [ChartedSpace HG G] [IsManifold IG ∞ G]
  [MulAction G M] [ContMDiffSMul IG I ∞ G M] [MulAction G N] [ContMDiffConstSMul K ∞ G N]

variable (G IG) in
include IG in
/-- The equivariant Moser step: on the largest invariant open subset `W` of the source of `Ψ`,
there is a diffeomorphism `Θ` of `W` commuting with the action which fixes `f(Q)`, has identity
differential along it, and pulls `Ψ^* σ` back to `θ` near `f(Q)`. -/
private theorem exists_equivariant_diffeomorph_invariantCore_eventually_mpullback_eq
    [ContinuousSMul G M] (f : SmoothEmbedding J I ∞ Q M)
    (hfG : ∀ (a : G) (q : Q), a • f q ∈ range f)
    {θ : SmoothTwoForm I M} (hθ : θ.IsClosed) (hθG : ∀ a : G, mpullback I I (a • ·) θ.val = θ.val)
    (hnd : ∀ q, (θ.bilinFormAt (f q)).Nondegenerate)
    {σ : SmoothTwoForm K N} (hσ : σ.IsClosed) (hσG : ∀ a : G, mpullback K K (a • ·) σ.val = σ.val)
    (Ψ : PartialDiffeomorph I K M N ∞)
    (hfW : ∀ q, f q ∈ (⟨Ψ.source, Ψ.open_source⟩ : Opens M).invariantCore G)
    (hΨG : ∀ (a : G) x, x ∈ Ψ.source → a • x ∈ Ψ.source → Ψ (a • x) = a • Ψ x)
    (heq : ∀ q (v w : TangentSpace I (f q)),
      SmoothBundleForm.eval₂ σ (Ψ (f q)) (mfderiv I K Ψ (f q) v) (mfderiv I K Ψ (f q) w) =
        SmoothBundleForm.eval₂ θ (f q) v w)
    (hΨW : ContMDiff I K ∞
      (Ψ ∘ (Subtype.val : (⟨Ψ.source, Ψ.open_source⟩ : Opens M).invariantCore G → M))) :
    ∃ Θ : (⟨Ψ.source, Ψ.open_source⟩ : Opens M).invariantCore G ≃ₘ⟮I, I⟯
        (⟨Ψ.source, Ψ.open_source⟩ : Opens M).invariantCore G,
      (∀ q, Θ ⟨f q, hfW q⟩ = ⟨f q, hfW q⟩) ∧
      (∀ q, mfderiv I I Θ ⟨f q, hfW q⟩ = ContinuousLinearMap.id ℝ (TangentSpace I (f q))) ∧
      (∀ᶠ z in 𝓝ˢ (range fun q ↦ (⟨f q, hfW q⟩ :
          (⟨Ψ.source, Ψ.open_source⟩ : Opens M).invariantCore G)),
        (SmoothForm.mpullback Θ Θ.contMDiff (SmoothForm.mpullback _ hΨW σ)).val z =
          (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal θ).val z) ∧
      ∀ (a : G) z, Θ (a • z) = a • Θ z := by
  set W := (⟨Ψ.source, Ψ.open_source⟩ : Opens M).invariantCore G
  have hWΨ : (W : Set M) ⊆ Ψ.source := Opens.invariantCore_le G _
  let fW : SmoothEmbedding J I ∞ Q W := f.codRestrict W hfW
  have hfWv : ⇑fW = fun q ↦ ⟨f q, hfW q⟩ := funext fun q ↦ Subtype.ext (by simp [fW])
  set θW := SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal θ
  set σW := SmoothForm.mpullback _ hΨW σ
  -- At `f q`, the forms `θW` and `σW = Ψ^* σ` on `W` evaluate as `θ` and as `σ` through `dΨ`.
  have hθW (q : Q) (v w : TangentSpace I (⟨f q, hfW q⟩ : W)) :
      SmoothBundleForm.eval₂ θW ⟨f q, hfW q⟩ v w = SmoothBundleForm.eval₂ θ (f q) v w :=
    (SmoothBundleForm.eval₂_apply _ _ _ _).trans ((congrArg (fun φ ↦ φ ![v, w])
      (SmoothForm.coe_mpullback_subtype_val_apply θ ⟨f q, hfW q⟩)).trans
        (SmoothBundleForm.eval₂_apply θ (f q) _ _).symm)
  have hσW (q : Q) (v w : TangentSpace I (⟨f q, hfW q⟩ : W)) :
      SmoothBundleForm.eval₂ σW ⟨f q, hfW q⟩ v w = SmoothBundleForm.eval₂ σ (Ψ (f q))
        (mfderiv I K Ψ (f q) v) (mfderiv I K Ψ (f q) w) := by
    rw [SmoothForm.eval₂_mpullback, Manifold.mfderiv_comp_subtype_val_apply,
      Manifold.mfderiv_comp_subtype_val_apply, Function.comp_apply]
  -- Both forms are invariant on `W`: `θ` is, and `Ψ` commutes with the action.
  have hdW (a : G) : MDifferentiable I I fun x : W ↦ a • x :=
    ContMDiffSMul.mdifferentiable_const_smul (I := IG) (n := ∞) (by simp) a
  have hθWG (a : G) : mpullback I I (a • ·) θW.val = θW.val := by
    have hcomp : (Subtype.val : W → M) ∘ (a • ·) = (a • ·) ∘ Subtype.val :=
      funext (Opens.coe_smul_invariantCore _ a)
    have hdM : MDifferentiable I I fun x : M ↦ a • x :=
      ContMDiffSMul.mdifferentiable_const_smul (I := IG) (n := ∞) (by simp) a
    have hval : MDifferentiable I I (Subtype.val : W → M) :=
      (contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero
    rw [SmoothForm.coe_mpullback, ← mpullback_comp (hdW a) hval, hcomp, mpullback_comp hval hdM,
      hθG]
  have hσWG (a : G) : mpullback I I (a • ·) σW.val = σW.val := by
    have hcomp : (Ψ ∘ (Subtype.val : W → M)) ∘ (a • ·) = (a • ·) ∘ Ψ ∘ Subtype.val :=
      funext fun z ↦ by
        simp only [Function.comp_apply]
        exact hΨG a z (hWΨ z.property) (hWΨ (Opens.smul_mem_invariantCore z.property a))
    have hdN : MDifferentiable K K fun y : N ↦ a • y :=
      ContMDiffConstSMul.mdifferentiable_const_smul (n := ∞) (by simp) a
    have hΨd : MDifferentiable I K (Ψ ∘ (Subtype.val : W → M)) := hΨW.mdifferentiable (by simp)
    rw [SmoothForm.coe_mpullback, ← mpullback_comp (hdW a) hΨd, hcomp, mpullback_comp hΨd hdN,
      hσG]
  -- The image of `f` in `W` is invariant, the forms agree along it, and `θW` is nondegenerate.
  have hfWG (a : G) (q : Q) : a • fW q ∈ range fW := by
    obtain ⟨q', hq'⟩ := hfG a q
    exact ⟨q', Subtype.ext (by rw [hfWv, Opens.coe_smul_invariantCore, ← hq'])⟩
  have hndW (q : Q) : (θW.bilinFormAt (fW q)).Nondegenerate :=
    hfWv ▸ (nondegenerate_bilinFormAt_mpullback_subtype_val_iff _).2 (hnd q)
  have heqW (q : Q) : σW.val (fW q) = θW.val (fW q) := by
    rw [hfWv]
    exact SmoothBundleForm.apply_eq_of_eval₂_eq fun v w ↦ by rw [hσW, hθW]; exact heq q v w
  obtain ⟨Θ, hΘf, -, hΘ, hΘ1, hΘG⟩ :=
    exists_equivariant_diffeomorph_fix_embedding_eventually_mpullback_eq G IG fW hfWG
      (hθ.mpullback _ _) (hσ.mpullback _ _) hθWG hσWG hndW heqW
  rw [hfWv] at hΘf hΘ hΘ1
  exact ⟨Θ, hΘf, hΘ1, hΘ, hΘG⟩

variable (G IG) in
include IG in
/-- **Equivariant correction of a partial diffeomorphism to pull `σ` back to `θ` near `f(Q)`,
keeping its differential along `f(Q)`.** Let a compact Lie group `G` act smoothly on `M` and on
`N`, preserving closed two-forms `θ` on `M` and `σ` on `N`, with `M` boundaryless, Hausdorff and
second countable. Let `f : Q → M` be a compact embedded submanifold with invariant image, such as a
compact submanifold of fixed points, along which `θ` is nondegenerate, and let `Ψ` be a partial
diffeomorphism from `M` to `N` whose source contains `f(Q)`, which commutes with the action where
both sides are defined, and whose differential at each point of `f(Q)` carries `σ` to `θ` on the
full ambient tangent space. Then there are invariant open neighbourhoods `U₀` of `f(Q)` and `U₁`
of `Ψ(f(Q))` and an equivariant diffeomorphism `φ : U₀ → U₁` pulling the restriction of `σ` back
to the restriction of `θ`, which agrees with `Ψ` at every point of `f(Q)` and has the same
differential as `Ψ` there. -/
theorem exists_equivariant_diffeomorph_opens_mfderiv_eq_of_eval₂_eq
    (f : SmoothEmbedding J I ∞ Q M) (hfG : ∀ (a : G) (q : Q), a • f q ∈ range f)
    {θ : SmoothTwoForm I M} (hθ : θ.IsClosed) (hθG : ∀ a : G, mpullback I I (a • ·) θ.val = θ.val)
    (hnd : ∀ q, (θ.bilinFormAt (f q)).Nondegenerate)
    {σ : SmoothTwoForm K N} (hσ : σ.IsClosed) (hσG : ∀ a : G, mpullback K K (a • ·) σ.val = σ.val)
    (Ψ : PartialDiffeomorph I K M N ∞) (hsrc : ∀ q, f q ∈ Ψ.source)
    (hΨG : ∀ (a : G) x, x ∈ Ψ.source → a • x ∈ Ψ.source → Ψ (a • x) = a • Ψ x)
    (heq : ∀ q (v w : TangentSpace I (f q)),
      SmoothBundleForm.eval₂ σ (Ψ (f q)) (mfderiv I K Ψ (f q) v) (mfderiv I K Ψ (f q) w) =
        SmoothBundleForm.eval₂ θ (f q) v w) :
    ∃ (U₀ : Opens M) (U₁ : Opens N) (φ : U₀ ≃ₘ⟮I, K⟯ U₁),
      (∀ q, ∃ h : f q ∈ U₀, (φ ⟨f q, h⟩ : N) = Ψ (f q) ∧
        ∀ v, mfderiv I K φ ⟨f q, h⟩ v = mfderiv I K Ψ (f q) v) ∧
      (∀ (a : G) (x : U₀), ∃ h : a • (x : M) ∈ U₀, (φ ⟨a • (x : M), h⟩ : N) = a • (φ x : N)) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → N) contMDiff_subtypeVal σ) =
        SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal θ := by
  have := ContMDiffSMul.continuousSMul (I := IG) (I' := I) (G := G) (M := M) ∞
  set W := (⟨Ψ.source, Ψ.open_source⟩ : Opens M).invariantCore G
  have := ContMDiffSMul.continuousSMul (I := IG) (I' := I) (G := G) (M := W) ∞
  have hWΨ : (W : Set M) ⊆ Ψ.source := Opens.invariantCore_le G _
  have hfW (q : Q) : f q ∈ W := Opens.mem_invariantCore.2 fun a ↦ by
    obtain ⟨q', hq'⟩ := hfG a q
    exact hq' ▸ hsrc q'
  have hΨW : ContMDiff I K ∞ (Ψ ∘ (Subtype.val : W → M)) :=
    Ψ.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun z ↦ hWΨ z.property
  obtain ⟨Θ, hΘf, hΘ1, hΘ, hΘG⟩ :=
    exists_equivariant_diffeomorph_invariantCore_eventually_mpullback_eq G IG f hfG hθ hθG hnd hσ
      hσG Ψ hfW hΨG heq hΨW
  -- Restrict to an invariant open neighbourhood `U₀ ⊆ W` of `f(Q)` on which `Θ` pulls `Ψ^* σ`
  -- back to `θ`, and correct `Ψ` there to `φ = Ψ ∘ Θ`.
  obtain ⟨A, ⟨hA, hfA⟩, hAΘ⟩ := (hasBasis_nhdsSet _).mem_iff.1 hΘ
  let A' : Opens W := (⟨A, hA⟩ : Opens W).invariantCore G
  have hfA' (q : Q) : (⟨f q, hfW q⟩ : W) ∈ A' := Opens.mem_invariantCore.2 fun a ↦ by
    obtain ⟨q', hq'⟩ := hfG a q
    have h : a • (⟨f q, hfW q⟩ : W) = ⟨f q', hfW q'⟩ := Subtype.ext (by
      rw [Opens.coe_smul_invariantCore, ← hq'])
    rw [h]
    exact hfA (mem_range_self q')
  let U₀ : Opens M := ⟨Subtype.val '' (A' : Set W),
    W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ A'.isOpen⟩
  have hU₀ : U₀ ≤ W := Subtype.coe_image_subset (W : Set M) _
  have hιval : Subtype.val ∘ Opens.inclusion hU₀ = Subtype.val := Set.val_comp_inclusion hU₀
  have hι : ContMDiff I I ∞ (Opens.inclusion hU₀) := contMDiff_inclusion hU₀
  have hιA' (z : U₀) : Opens.inclusion hU₀ z ∈ A' := by
    obtain ⟨a, ha, h⟩ := z.property
    rwa [show Opens.inclusion hU₀ z = a from Subtype.ext ((congrFun hιval z).trans h.symm)]
  have hq (q : Q) : f q ∈ U₀ := ⟨⟨f q, hfW q⟩, hfA' q, rfl⟩
  have hιq (q : Q) : Opens.inclusion hU₀ ⟨f q, hq q⟩ = ⟨f q, hfW q⟩ :=
    Subtype.ext (congrFun hιval _)
  obtain ⟨U₁, φ, hφ⟩ := Ψ.exists_diffeomorph_opens_comp_eq hWΨ Θ hU₀
  have hφv (z : U₀) : (φ z : N) = Ψ (Θ (Opens.inclusion hU₀ z)) := congrFun hφ z
  refine ⟨U₀, U₁, φ, fun q ↦ ⟨hq q, ?_, fun v ↦ ?_⟩, fun a z ↦ ?_, ?_⟩
  · rw [hφv, hιq, hΘf]
  · -- By the chain rule, `dφ = dΨ ∘ dΘ ∘ dι`, where `dΘ` and `dι` are identities at `f q`.
    rw [← Manifold.mfderiv_subtype_val_comp_apply, hφ,
      mfderiv_comp_apply _ (hΨW.mdifferentiableAt (by simp))
        ((Θ.contMDiff.comp hι).mdifferentiableAt (by simp)),
      mfderiv_comp_apply _ (Θ.contMDiff.mdifferentiableAt (by simp))
        (hι.mdifferentiableAt (by simp)),
      Manifold.mfderiv_comp_subtype_val_apply, Manifold.mfderiv_inclusion_apply, hιq,
      hΘ1 q]
    -- The base point `Θ (ι ⟨f q, _⟩)` is `f q` only propositionally; `mfderiv_congr_point`
    -- compares the differentials of `Ψ` at the two points as maps of model spaces.
    have hpt : (((Θ ∘ Opens.inclusion hU₀) ⟨f q, hq q⟩ : W) : M) = f q := by
      rw [Function.comp_apply, hιq, hΘf]
    exact DFunLike.congr_fun (mfderiv_congr_point (I := I) (I' := K) (f := Ψ) hpt) v
  · -- `U₀` is the image of the invariant set `A'`, and `φ = Ψ ∘ Θ` commutes with the action.
    have hz : a • Opens.inclusion hU₀ z ∈ A' := Opens.smul_mem_invariantCore (hιA' z) a
    have hmem : a • (z : M) ∈ U₀ := ⟨_, hz, by
      rw [Opens.coe_smul_invariantCore, ← congrFun hιval z, Function.comp_apply]⟩
    refine ⟨hmem, ?_⟩
    have hι' : Opens.inclusion hU₀ ⟨a • (z : M), hmem⟩ = a • Opens.inclusion hU₀ z :=
      Subtype.ext ((congrFun hιval _).trans ((congrArg (a • ·) (congrFun hιval z).symm).trans
        (Opens.coe_smul_invariantCore _ a _).symm))
    have hΘz := (Θ (Opens.inclusion hU₀ z)).property
    rw [hφv, hφv, hι', hΘG, Opens.coe_smul_invariantCore]
    exact hΨG a _ (hWΨ hΘz) (hWΨ (Opens.smul_mem_invariantCore hΘz a))
  · -- On `U₀`, the pullback by `φ` is the pullback along `ι` of the pullback by `Θ` of `Ψ^* σ`.
    rw [SmoothForm.mpullback_mpullback_of_comp_eq φ.contMDiff contMDiff_subtypeVal
      (Θ.contMDiff.comp hι) hΨW hφ, ← SmoothForm.mpullback_mpullback _ _ hι Θ.contMDiff]
    refine Subtype.ext (funext fun z ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    rw [SmoothForm.mpullback_apply _ hι,
      hAΘ (Opens.invariantCore_le G (⟨A, hA⟩ : Opens W) (hιA' z)),
      SmoothForm.coe_mpullback_subtype_val_apply, SmoothForm.coe_mpullback_subtype_val_apply]
    simp only [Manifold.mfderiv_inclusion_apply]
    -- The base point `ι z` of `W` is `z` in `M`, by `hιval`.
    exact congrArg (fun x : M ↦ θ.val x v) (congrFun hιval z)

end TauCeti.SmoothTwoForm
