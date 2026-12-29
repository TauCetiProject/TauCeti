/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Symplectic.Manifold.PrescribedDerivative
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Symplectic submanifolds with framed symplectic normal bundle

Let `i : Q → M` be an embedding in a manifold with a closed nondegenerate two-form `θ`, with a
symplectic normal frame `e a`, `a ∈ ι`: a symplectic normal family
(`TauCeti.SmoothTwoForm.IsNormalFamily`) whose number of vectors is the codimension and whose
matrix of pairings `θ (e a) (e b) = Ω a b` is invertible. The tangent spaces of `Q` and the frame
then span the ambient tangent spaces along `i`
(`TauCeti.SmoothTwoForm.IsNormalFamily.exists_eq_mfderiv_add_sum`), so `i(Q)` is a symplectic
submanifold (`TauCeti.SmoothTwoForm.IsNormalFamily.hasSymplecticTangentImages`).

This file proves that a neighbourhood of `i(Q)` is determined by the induced form on `Q` and the
matrix `Ω`. Let `g : Q → N` be a second map into a manifold of the same dimension with a closed
two-form `σ`, smooth and inducing the topology of `Q`, with `g^* σ = i^* θ`, and let `e'` be a
symplectic normal frame of `g` with the same matrix of pairings. Then there is a diffeomorphism `φ`
from a neighbourhood of `i(Q)` to a neighbourhood of `g(Q)` which pulls `σ` back to `θ` and
satisfies

`φ (i q) = g q`,  `dφ (di_q u) = dg_q u`,  `dφ (e a q) = e' a q`

(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_mfderiv_eq_of_isNormalFamily`).

The differentials of `φ` along `i(Q)` are prescribed on a spanning set of the full ambient tangent
space, so the two ambient bilinear forms are matched along the submanifold, not only their
pullbacks. The prescribed differential is `v ↦ dg (P v) + ∑ a, c a v • e' a`, where `P v` is the
tangential part of `v` (`TauCeti.SmoothEmbedding.symplecticTangentialPart`) and the coefficients
`c a v = ∑ b, θ(v, e b) Ω⁻¹ b a` are those of the normal part of `v` in the frame. It is smooth,
carries `σ` to `θ`, and is therefore injective, hence invertible. The symplectic neighbourhood
theorem with a prescribed ambient derivative
(`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq`) gives `φ`.

Compared with the symplectic neighbourhood theorem
`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_mfderiv_eq_symplecticNormalExtension`, the
isomorphism of the normal bundles is given here by frames, so no vector bundle structure on the
normal spaces occurs in the statement.

## Main results

* `TauCeti.SmoothTwoForm.IsNormalFamily.exists_eq_mfderiv_add_sum`: a symplectic normal frame and
  the tangent spaces of the submanifold span the ambient tangent space.
* `TauCeti.SmoothTwoForm.IsNormalFamily.hasSymplecticTangentImages`: an embedding with a
  symplectic normal frame has symplectic tangent images.
* `TauCeti.SmoothEmbedding.exists_diffeomorph_opens_mfderiv_eq_of_isNormalFamily`: symplectic
  submanifolds with the same induced form and symplectic normal frames with the same pairings have
  symplectomorphic neighbourhoods, by a symplectomorphism matching the frames.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Theorem 3.4.10 (the symplectic neighbourhood theorem).
-/

public section

noncomputable section

open Bundle Manifold Function Module Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

open SmoothTwoForm

variable {E V F H G G' Q M N ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G} {K : ModelWithCorners ℝ F G'}
  [TopologicalSpace Q] [ChartedSpace H Q]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
  [TopologicalSpace N] [ChartedSpace G' N] [IsManifold K ∞ N]
  {θ : SmoothTwoForm J M} {hθ : θ.IsNondegenerate} {σ : SmoothTwoForm K N}
  [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℝ}
  {i : SmoothEmbedding I J ∞ Q M} {g : Q → N}
  {e : ι → ∀ q, TangentSpace J (i q)} {e' : ι → ∀ q, TangentSpace K (g q)}

/-- The coefficient of the normal frame vector `e a` in the normal part of `v`. -/
private def frameCoeff (θ : SmoothTwoForm J M) (Ω : Matrix ι ι ℝ)
    (e : ι → ∀ q, TangentSpace J (i q)) (q : Q) (a : ι) (v : TangentSpace J (i q)) : ℝ :=
  ∑ b, SmoothBundleForm.eval₂ θ (i q) v (e b q) * Ω⁻¹ b a

/-- The linear map which sends `di_q u` to `dg_q u` and the frame vector `e a` to `e' a`. -/
private def frameExtension (θ : SmoothTwoForm J M) (Ω : Matrix ι ι ℝ)
    (e : ι → ∀ q, TangentSpace J (i q)) (e' : ι → ∀ q, TangentSpace K (g q)) (q : Q) :
    TangentSpace J (i q) →L[ℝ] TangentSpace K (g q) :=
  (mfderiv I K g q).comp (symplecticTangentialPart θ i q) +
    ∑ a, ∑ b, (-Ω⁻¹ b a) • (flat θ (i q) (e b q)).smulRight (e' a q)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [IsManifold K ∞ N] in
private theorem frameExtension_apply (q : Q) (v : TangentSpace J (i q)) :
    frameExtension θ Ω e e' q v =
      mfderiv I K g q (symplecticTangentialPart θ i q v) +
        ∑ a, frameCoeff θ Ω e q a v • e' a q := by
  simp only [frameExtension, frameCoeff, add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Finset.sum_smul, flat_apply, smul_smul]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [SmoothBundleForm.eval₂_swap θ _ (e b q)]
  congr 1
  ring

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- A tangent vector of the submanifold has no normal part. -/
private theorem frameCoeff_mfderiv
    (he : θ.IsNormalFamily I i Ω e) (q : Q) (a : ι) (u : TangentSpace I q) :
    frameCoeff θ Ω e q a (mfderiv I J i q u) = 0 :=
  Finset.sum_eq_zero fun b _ ↦ by rw [he.eval₂_mfderiv, zero_mul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The coefficients of a frame vector are those of the standard basis. -/
private theorem frameCoeff_frame (hΩ : IsUnit Ω.det) (he : θ.IsNormalFamily I i Ω e)
    (q : Q) (a b : ι) : frameCoeff θ Ω e q a (e b q) = (1 : Matrix ι ι ℝ) b a := by
  rw [← Matrix.mul_nonsing_inv Ω hΩ, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [he.eval₂_eq]

/-- **Symplectic normal frames span the normal directions.** Let `e` be a symplectic normal family
of an embedding `i` whose matrix of pairings is invertible and whose size is the codimension. Then
every ambient tangent vector at `i q` is `di_q u + ∑ a, c a • e a q` for some tangent vector `u` of
`Q` and coefficients `c`. -/
theorem _root_.TauCeti.SmoothTwoForm.IsNormalFamily.exists_eq_mfderiv_add_sum
    (he : θ.IsNormalFamily I i Ω e) (hΩ : IsUnit Ω.det)
    (hdim : finrank ℝ E + Fintype.card ι = finrank ℝ V) (q : Q) (v : TangentSpace J (i q)) :
    ∃ (u : TangentSpace I q) (c : ι → ℝ), v = mfderiv I J i q u + ∑ a, c a • e a q := by
  -- The sum map from `T_q Q × ℝ^ι` is injective between spaces of the same dimension.
  let L : E × (ι → ℝ) →ₗ[ℝ] V :=
    (mfderiv I J i q).toLinearMap.coprod (Fintype.linearCombination ℝ fun a ↦ e a q)
  -- `LinearMap.coprod_apply` and `Fintype.linearCombination_apply` do not rewrite `L p`, because
  -- `L` is stated on the model spaces `E` and `V`, while `mfderiv I J i q` acts between the tangent
  -- spaces `TangentSpace I q` and `TangentSpace J (i q)`, which are these spaces by definition.
  have hL (p : E × (ι → ℝ)) : L p = mfderiv I J i q p.1 + ∑ a, p.2 a • e a q := rfl
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun ⟨u, c⟩ h ↦ ?_
    rw [hL] at h
    -- Pairing with `e b q` kills `di_q u` and leaves row `b` of `c ᵥ* Ω`, so `c = 0`.
    have hc : c = 0 := by
      refine Matrix.eq_zero_of_vecMul_eq_zero hΩ.ne_zero (funext fun b ↦ ?_)
      have h₀ : θ.flat (i q) (0 : TangentSpace J (i q)) (e b q) = 0 := by
        rw [map_zero, zero_apply]
      have h' := (congrArg (fun x ↦ θ.flat (i q) x (e b q)) h).trans h₀
      simpa only [map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply, flat_apply,
        he.eval₂_mfderiv b q u, he.eval₂_eq, zero_add, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.zero_apply] using h'
    subst hc
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
    exact Prod.ext
      ((injective_iff_map_eq_zero _).1 (i.isImmersion.mfderiv_injective (by simp) q) u h) rfl
  have hfin : finrank ℝ (E × (ι → ℝ)) = finrank ℝ V := by
    rw [finrank_prod, finrank_fintype_fun_eq_card, hdim]
  obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj v
  exact ⟨p.1, p.2, (hp.symm.trans (hL p))⟩

/-- **Submanifolds with a symplectic normal frame are symplectic.** Let `θ` be nondegenerate, and
let `e` be a symplectic normal family of an embedding `i` whose matrix of pairings is invertible and
whose size is the codimension. Then `i` has symplectic tangent images. -/
theorem _root_.TauCeti.SmoothTwoForm.IsNormalFamily.hasSymplecticTangentImages
    (he : θ.IsNormalFamily I i Ω e) (hθ : θ.IsNondegenerate) (hΩ : IsUnit Ω.det)
    (hdim : finrank ℝ E + Fintype.card ι = finrank ℝ V) : hθ.HasSymplecticTangentImages I i := by
  refine IsNondegenerate.hasSymplecticTangentImages_iff.2 fun q u hu ↦
    isNondegenerate_iff_separatingLeft.1 hθ (i q) _ fun v ↦ ?_
  -- `di_q u` pairs to zero with the tangent spaces of `Q` and with the frame, which span.
  obtain ⟨w, c, rfl⟩ := he.exists_eq_mfderiv_add_sum hΩ hdim q v
  simp only [← flat_apply, map_add, map_sum, map_smul]
  simp only [flat_apply, hu, he.eval₂_mfderiv, smul_zero, Finset.sum_const_zero, add_zero]

section Extension

variable (hi : hθ.HasSymplecticTangentImages I i) (hΩ : IsUnit Ω.det)
  (he : θ.IsNormalFamily I i Ω e)

omit [FiniteDimensional ℝ F] [IsManifold K ∞ N] in
include hi he in
private theorem frameExtension_mfderiv (q : Q) (u : TangentSpace I q) :
    frameExtension θ Ω e e' q (mfderiv I J i q u) = mfderiv I K g q u := by
  rw [frameExtension_apply, symplecticTangentialPart_mfderiv i hi q (by simp),
    Finset.sum_eq_zero fun a _ ↦ by rw [frameCoeff_mfderiv he, zero_smul], add_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [IsManifold K ∞ N] in
include hΩ he in
private theorem frameExtension_frame (q : Q) (a : ι) :
    frameExtension θ Ω e e' q (e a q) = e' a q := by
  rw [frameExtension_apply, i.symplecticTangentialPart_eq_zero (he.eval₂_mfderiv a q), map_zero,
    zero_add]
  simp [frameCoeff_frame hΩ he, Matrix.one_apply]

variable (he' : σ.IsNormalFamily I g Ω e')

omit [FiniteDimensional ℝ F] in
include hi hΩ he he' in
/-- The extension carries `σ` to `θ`: both sides agree on the tangent spaces of the submanifold and
the frame vectors, which span. -/
private theorem eval₂_frameExtension (hdim : finrank ℝ E + Fintype.card ι = finrank ℝ V)
    (hgσ : ∀ q u w, SmoothBundleForm.eval₂ σ (g q) (mfderiv I K g q u) (mfderiv I K g q w) =
      SmoothBundleForm.eval₂ θ (i q) (mfderiv I J i q u) (mfderiv I J i q w))
    (q : Q) (v w : TangentSpace J (i q)) :
    SmoothBundleForm.eval₂ σ (g q) (frameExtension θ Ω e e' q v)
        (frameExtension θ Ω e e' q w) = SmoothBundleForm.eval₂ θ (i q) v w := by
  have horth := he.eval₂_mfderiv
  have horth' := he'.eval₂_mfderiv
  have horth₂ (a : ι) (u) : SmoothBundleForm.eval₂ θ (i q) (e a q) (mfderiv I J i q u) = 0 := by
    rw [SmoothBundleForm.eval₂_swap, horth, neg_zero]
  have horth₂' (a : ι) (u) : SmoothBundleForm.eval₂ σ (g q) (e' a q) (mfderiv I K g q u) = 0 := by
    rw [SmoothBundleForm.eval₂_swap, horth', neg_zero]
  have hΩ₁ := he.eval₂_eq
  have hΩ₂ := he'.eval₂_eq
  obtain ⟨u, c, rfl⟩ := he.exists_eq_mfderiv_add_sum hΩ hdim q v
  obtain ⟨u', c', rfl⟩ := he.exists_eq_mfderiv_add_sum hΩ hdim q w
  simp only [map_add, map_sum, map_smul, frameExtension_mfderiv hi he,
    frameExtension_frame hΩ he]
  simp only [← flat_apply] at hgσ horth horth' horth₂ horth₂' hΩ₁ hΩ₂ ⊢
  simp only [map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply, smul_eq_mul, hgσ,
    horth, horth', horth₂, horth₂', hΩ₁, hΩ₂]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- A linear map between the tangent spaces which carries a form to a nondegenerate one is
injective, hence invertible when the dimensions agree. -/
private theorem isInvertible_of_eval₂_eq (hθ : θ.IsNondegenerate)
    (hdim : finrank ℝ F = finrank ℝ V) {q : Q} {A : TangentSpace J (i q) →L[ℝ] TangentSpace K (g q)}
    (hA : ∀ v w, SmoothBundleForm.eval₂ σ (g q) (A v) (A w) = SmoothBundleForm.eval₂ θ (i q) v w) :
    A.IsInvertible := by
  have hinj : Injective A := (injective_iff_map_eq_zero _).2 fun v hv ↦
    isNondegenerate_iff_separatingLeft.1 hθ (i q) v fun w ↦ by
      rw [← hA, hv, SmoothBundleForm.eval₂_zero_left]
  exact (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim.symm).2 hinj

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] in
include hi he he' in
/-- The extension is smooth on the pulled-back ambient tangent bundle. -/
private theorem contMDiff_frameExtension [IsManifold I ∞ Q] (hg : ContMDiff I K ∞ g) :
    ContMDiff (I.prod 𝓘(ℝ, V)) K.tangent ∞
      fun p : TotalSpace V ((i : Q → M) *ᵖ (TangentSpace J)) ↦
        (⟨g p.proj, frameExtension θ Ω e e' p.proj p.snd⟩ : TangentBundle K N) := by
  have hlift : ContMDiff (I.prod 𝓘(ℝ, V)) J.tangent ∞
      fun p : TotalSpace V ((i : Q → M) *ᵖ (TangentSpace J)) ↦
        (⟨i p.proj, p.snd⟩ : TangentBundle J M) :=
    Bundle.Pullback.contMDiff_lift i i.contMDiff
  have hproj : ContMDiff (I.prod 𝓘(ℝ, V)) I ∞
      fun p : TotalSpace V ((i : Q → M) *ᵖ (TangentSpace J)) ↦ p.proj := contMDiff_proj _
  have hcoeff (a : ι) : ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ) ∞
      fun p : TotalSpace V ((i : Q → M) *ᵖ (TangentSpace J)) ↦
        frameCoeff θ Ω e p.proj a p.snd := by
    refine ContMDiff.sum fun b _ ↦ ContMDiff.mul (fun p ↦ ?_) contMDiff_const
    exact (Bundle.Trivial.contMDiffAt_mk_iff.1 (SmoothBundleForm.contMDiffAt_eval₂ θ
      (hlift p) (((he.contMDiff b).comp hproj) p))).2
  refine (ContMDiff.add_sectionAlong
    ((hg.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (contMDiff_symplecticTangentialPart i hi ENat.coe_top_add_one.le
        ENat.coe_top_add_one.le))
    (ContMDiff.sum_sectionAlong Finset.univ
      (fun a (p : TotalSpace V ((i : Q → M) *ᵖ (TangentSpace J))) ↦
        frameCoeff θ Ω e p.proj a p.snd • e' a p.proj) (hg.comp hproj) fun a _ ↦
      (hcoeff a).smul_totalSpace ((he'.contMDiff a).comp hproj))).congr fun p ↦ ?_
  exact congrArg (TotalSpace.mk (g p.proj)) (frameExtension_apply p.proj p.snd)

end Extension

/-- **Symplectic neighbourhoods of submanifolds with framed normal bundle.** Let `i : Q → M` be an
embedding into a manifold with a closed nondegenerate form `θ`, with a symplectic normal frame `e`
whose matrix of pairings `Ω` is invertible and whose size is the codimension. Let
`g : Q → N` be a smooth map inducing the topology of `Q` into a manifold of the same dimension with
a closed form `σ`, with `g^* σ = i^* θ`, and with a symplectic normal frame `e'` with the same
matrix `Ω`. Then there is a diffeomorphism `φ` between open neighbourhoods of `i(Q)` and `g(Q)` with
`φ^* σ = θ` and `φ ∘ i = g`, whose differential along `i(Q)` carries `di` to `dg` and the frame `e`
to the frame `e'`. -/
theorem exists_diffeomorph_opens_mfderiv_eq_of_isNormalFamily [I.Boundaryless] [J.Boundaryless]
    [K.Boundaryless] [IsManifold I ∞ Q] [T2Space M] [SecondCountableTopology M] [T2Space N]
    [SecondCountableTopology N] (hθc : θ.IsClosed) (hθ : θ.IsNondegenerate) (hσ : σ.IsClosed)
    (hg : ContMDiff I K ∞ g) (hgi : Topology.IsInducing g)
    (hgσ : SmoothForm.mpullback g hg σ = SmoothForm.mpullback i i.contMDiff θ)
    (hΩ : IsUnit Ω.det) (he : θ.IsNormalFamily I i Ω e) (he' : σ.IsNormalFamily I g Ω e')
    (hdim : finrank ℝ E + Fintype.card ι = finrank ℝ V) (hdim' : finrank ℝ F = finrank ℝ V) :
    ∃ (U₀ : Opens M) (U₁ : Opens N) (φ : U₀ ≃ₘ⟮J, K⟯ U₁),
      (∀ q, ∃ h : i q ∈ U₀, (φ ⟨i q, h⟩ : N) = g q ∧
        (∀ u, mfderiv J K φ ⟨i q, h⟩ (mfderiv I J i q u) = mfderiv I K g q u) ∧
        ∀ a, mfderiv J K φ ⟨i q, h⟩ (e a q) = e' a q) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → N) contMDiff_subtypeVal σ) =
        SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal θ := by
  have hi := he.hasSymplecticTangentImages hθ hΩ hdim
  have hAσ := eval₂_frameExtension hi hΩ he he' hdim fun q u w ↦ by
    simpa only [SmoothForm.eval₂_mpullback] using
      congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ q u w) hgσ
  obtain ⟨U₀, U₁, φ, hφ, hpull⟩ := exists_diffeomorph_opens_mfderiv_eq i hg hgi hθc
    (fun q ↦ hθ.nondegenerate_bilinFormAt (i q)) hσ (A := frameExtension θ Ω e e')
    (fun q ↦ Bundle.Pullback.contMDiffAt_inCoordinates_of_contMDiffAt i
      (⟨g, hg.continuous⟩ : C(Q, N)) (hg q) _ fun _ ↦ contMDiff_frameExtension hi he he' hg _)
    (fun q ↦ isInvertible_of_eval₂_eq hθ hdim' (hAσ q))
    (fun q ↦ ContinuousLinearMap.ext fun u ↦ frameExtension_mfderiv hi he q u) hAσ
  refine ⟨U₀, U₁, φ, fun q ↦ ?_, hpull⟩
  obtain ⟨h, hφq, hdφ⟩ := hφ q
  exact ⟨h, hφq, fun u ↦ (hdφ _).trans (frameExtension_mfderiv hi he q u),
    fun a ↦ (hdφ _).trans (frameExtension_frame hΩ he q a)⟩

end TauCeti.SmoothEmbedding
