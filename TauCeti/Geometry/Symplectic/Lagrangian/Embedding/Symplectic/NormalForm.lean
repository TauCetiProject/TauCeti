/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Neighborhood
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Connection
public import TauCeti.Geometry.Symplectic.MinimalCoupling.Bundle
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Quotient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Connector
import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connector
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Separation

/-!
# The minimal coupling normal form near a compact symplectic submanifold

Let `θ` be a closed nondegenerate two-form on a Hausdorff, second-countable boundaryless manifold
`M`, and let `i : Q → M` be an embedding of a compact boundaryless manifold with symplectic tangent
images, so that `σ = i^* θ` is a symplectic form on `Q`. The symplectic normal bundle
`TQ^θ → Q`, whose fibre at `q` is the `θ`-orthogonal of `di_q(T_q Q)`
(`TauCeti.SmoothEmbedding.symplecticNormalSpace`), is a smooth vector bundle of rank
`dim M - dim Q` (`TauCeti.SmoothEmbedding.symplecticNormalContMDiffVectorBundle`) whose fibres
carry the restriction `Ω` of `θ` (`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat`). For every
smooth connection `∇` on it, Sternberg's minimal coupling form `ω_∇ = π^* σ + dλ_∇`
(`CovariantDerivative.minimalCouplingForm`) is closed, and nondegenerate on a neighbourhood of the
zero section (`CovariantDerivative.exists_isOpen_nondegenerate_bilinFormAt_minimalCouplingForm`).

This file proves that this model describes `θ` near `i(Q)`
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm_of_isNondegenerate`): for
every smooth connection `∇` on `TQ^θ` and every open neighbourhood `U` of the zero section on which
`ω_∇` is nondegenerate, a neighbourhood `U₀ ⊆ U` of the zero section is symplectomorphic to a
neighbourhood `U₁` of `i(Q)` by a diffeomorphism `φ : (U₀, ω_∇) → (U₁, θ)` sending the zero
vector over `q` to `i q`, whose differential along the zero section is the canonical
identification

`T_(0_q)(TQ^θ) ≅ T_q Q × T_q Q^θ → T_(i q) M`,  `ξ ↦ di_q (dπ ξ) + K ξ`,

where `K ξ`, the connector of `∇` at the zero vector, is the fibre component of `ξ` in the
canonical splitting `TauCeti.Bundle.zeroSectionTangentEquiv`. Such `∇` and `U` exist
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm`), so every compact
symplectic submanifold has a neighbourhood symplectomorphic to the explicit model built from the
symplectic manifold `(Q, σ)`, the symplectic vector bundle `(TQ^θ, Ω)` and a connection on it.

The zero section is a symplectic submanifold of `(U, ω_∇)`, with induced form `σ`, because along
the zero section `ω_∇` is `σ` on base components plus `Ω` on fibre components
(`CovariantDerivative.eval₂_minimalCouplingForm_zeroSection`). So the zero section and `i` are two
symplectic embeddings of `(Q, σ)`, and their normal bundles are identified by the fibre
component `K`: a normal class `[ξ]` of the zero section goes to the normal class `[K ξ]` of `i`.
This identification is symplectic for the normal symplectic forms, invertible, and smooth, since
the connector of a smooth connection is smooth (`CovariantDerivative.contMDiff_connector`). The
symplectic neighbourhood theorem
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_mfderiv_eq_symplecticNormalExtension`) then
gives `φ`, with the ambient extension of the identity of `Q` and of `K` as its differential along
the zero section.

The assembly follows the coisotropic normal form,
`exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl` in
`TauCeti.CotangentBundle` (`Coisotropic/NormalForm.lean`), including its choice of an `Opens` model
neighbourhood of the zero section, since the model form is symplectic only near the zero section.

## Main results

* `TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm_of_isNondegenerate`: for
  every smooth connection on the symplectic normal bundle and every neighbourhood of the zero
  section on which its minimal coupling form is nondegenerate, a neighbourhood of the zero section
  is symplectomorphic to a neighbourhood of the compact symplectic submanifold, the zero section
  going to the submanifold with the canonical differential.
* `TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm`: a compact symplectic
  submanifold has a neighbourhood symplectomorphic to a neighbourhood of the zero section of its
  symplectic normal bundle with a minimal coupling form.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.4 (the symplectic neighbourhood theorem and the symplectic
  normal bundle).
* V. Guillemin, E. Lerman and S. Sternberg, *Symplectic fibrations and multiplicity diagrams*,
  Cambridge University Press, 1996, Section 1.4 (minimal coupling).
-/

public section

noncomputable section

open Bundle Manifold TopologicalSpace Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

open SmoothTwoForm

variable {E V H G Q M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
  {θ : SmoothTwoForm J M} {hθ : θ.IsNondegenerate} {r : ℕ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- A symplectic embedding pulls `θ` back to a nondegenerate form `σ = i^* θ`. -/
private theorem isNondegenerate_mpullback_of_hasSymplecticTangentImages
    {i : SmoothEmbedding I J ∞ Q M} (hi : hθ.HasSymplecticTangentImages I i) :
    SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback i i.contMDiff θ) :=
  ((IsNondegenerate.isSymplecticSubmanifoldEmbedding_iff_of_isSmoothEmbedding
    i.isSmoothEmbedding).2 hi).isNondegenerate_mpullback

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ Q] in
/-- The fibre form `Ω = θ|TQ^θ` of the symplectic normal bundle is skew-symmetric. -/
private theorem symplecticNormalSpaceFlat_neg_eq (i : SmoothEmbedding I J ∞ Q M) (q : Q)
    (hn : (∞ : ℕ∞ω) ≠ 0) (a b : i.symplecticNormalSpace hθ q hn) :
    i.symplecticNormalSpaceFlat hθ q hn a b = -i.symplecticNormalSpaceFlat hθ q hn b a := by
  rw [symplecticNormalSpaceFlat_apply, symplecticNormalSpaceFlat_apply,
    SmoothBundleForm.eval₂_swap]

/-! ### The zero section of the model and its normal bundle -/

section Model

variable [I.Boundaryless] [T2Space Q] {i : SmoothEmbedding I J ∞ Q M} {hn : (∞ : ℕ∞ω) ≠ 0}
  (hi : hθ.HasSymplecticTangentImages I i)
  [FiberBundle (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn]
  [VectorBundle ℝ (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn]
  [ContMDiffVectorBundle ∞ (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) I]
  {cov : CovariantDerivative I (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  {hΩ : ContMDiff I (I.prod 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)) ∞
    (fun q ↦ TotalSpace.mk' ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)
      (E := fun q ↦ i.symplecticNormalSpace hθ q hn →L[ℝ]
        i.symplecticNormalSpace hθ q hn →L[ℝ] ℝ)
      q (i.symplecticNormalSpaceFlat hθ q hn))}
  {U : Opens (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)}
  (hζU : ∀ q, zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q ∈ U)
  (hU : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : U → _)
    contMDiff_subtypeVal (cov.minimalCouplingForm
      (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn) hΩ
      (SmoothForm.mpullback i i.contMDiff θ))))

/-- The zero section of the symplectic normal bundle, as a smooth embedding into the open
neighbourhood `U` of the zero section. -/
private def modelZeroSection : SmoothEmbedding I (I.prod 𝓘(ℝ, Fin r → ℝ)) ∞ Q U :=
  (Bundle.zeroSectionSmoothEmbedding (n := ∞) (I := I) _ (by simp)).codRestrict U fun q ↦ by
    simpa using hζU q

omit [FiniteDimensional ℝ V] [T2Space Q] in
/-- The zero section into `U` sends `q` to the zero vector over `q`. -/
private theorem modelZeroSection_apply (q : Q) : modelZeroSection hζU q = ⟨_, hζU q⟩ :=
  Subtype.ext <| by
    rw [modelZeroSection, SmoothEmbedding.val_codRestrict_apply,
      Bundle.coe_zeroSectionSmoothEmbedding]

omit [FiniteDimensional ℝ V] [T2Space Q] in
/-- Followed by the inclusion of `U`, the zero section into `U` is the zero section. -/
private theorem val_comp_modelZeroSection :
    Subtype.val ∘ modelZeroSection hζU =
      zeroSection (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn :=
  funext fun q ↦ congrArg Subtype.val (modelZeroSection_apply hζU q)

variable (hθ i hn) in
/-- The canonical splitting of the tangent space of the model at the zero vector over `q`. -/
private abbrev modelSplitting (q : Q) :=
  TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := Fin r → ℝ)
    (V := fun q ↦ i.symplecticNormalSpace hθ q hn) q

omit [FiniteDimensional ℝ V] in
/-- The zero section pulls the model form back to `σ = i^* θ`. -/
private theorem mpullback_modelZeroSection :
    SmoothForm.mpullback (modelZeroSection hζU) (modelZeroSection hζU).contMDiff
        (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
          (cov.minimalCouplingForm (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn) hΩ
            (SmoothForm.mpullback i i.contMDiff θ))) =
      SmoothForm.mpullback i i.contMDiff θ := by
  simp only [SmoothForm.mpullback_mpullback, val_comp_modelZeroSection]
  exact cov.mpullback_zeroSection_minimalCouplingForm _ _

omit [FiniteDimensional ℝ V] in
include hi in
/-- The zero section is a symplectic submanifold of the model. -/
private theorem hasSymplecticTangentImages_modelZeroSection :
    hU.HasSymplecticTangentImages I (modelZeroSection hζU) :=
  ((IsNondegenerate.isNondegenerate_mpullback_iff (modelZeroSection hζU).contMDiff).1
    ((mpullback_modelZeroSection (cov := cov) (hΩ := hΩ) hζU).symm ▸
      isNondegenerate_mpullback_of_hasSymplecticTangentImages hi)).1

omit [FiniteDimensional ℝ V] in
/-- Along the zero section, the model form is `σ` on base components plus `θ` on fibre
components. -/
private theorem eval₂_modelZeroSection (q : Q)
    (ξ η : TangentSpace (I.prod 𝓘(ℝ, Fin r → ℝ)) (modelZeroSection hζU q)) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
        (cov.minimalCouplingForm (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn) hΩ
          (SmoothForm.mpullback i i.contMDiff θ))) (modelZeroSection hζU q) ξ η =
      SmoothBundleForm.eval₂ (SmoothForm.mpullback i i.contMDiff θ) q
          (modelSplitting hθ i hn q ξ).1 (modelSplitting hθ i hn q η).1 +
        SmoothBundleForm.eval₂ θ (i q) (modelSplitting hθ i hn q ξ).2
          (modelSplitting hθ i hn q η).2 := by
  rw [SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val_apply,
    Manifold.mfderiv_subtype_val_apply, modelZeroSection_apply]
  exact (cov.eval₂_minimalCouplingForm_zeroSection _ _ (symplecticNormalSpaceFlat_neg_eq i q hn)
    ξ η).trans (congrArg _ (i.symplecticNormalSpaceFlat_apply hθ q hn _ _))

omit [FiniteDimensional ℝ V] [T2Space Q] in
/-- The differential of the zero section is the base summand of the canonical splitting. -/
private theorem modelSplitting_mfderiv_modelZeroSection (q : Q) (u : TangentSpace I q) :
    modelSplitting hθ i hn q (mfderiv I (I.prod 𝓘(ℝ, Fin r → ℝ)) (modelZeroSection hζU) q u) =
      (u, 0) := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply, val_comp_modelZeroSection]
  exact TauCeti.Bundle.zeroSectionTangentEquiv_mfderiv_zeroSection q u

omit [FiniteDimensional ℝ V] in
include hi in
/-- A vector `ω_∇`-orthogonal to the zero section is vertical. -/
private theorem fst_modelSplitting_eq_zero (q : Q)
    {ξ : TangentSpace (I.prod 𝓘(ℝ, Fin r → ℝ)) (modelZeroSection hζU q)}
    (hξ : ξ ∈ (modelZeroSection hζU).symplecticNormalSpace hU q hn) :
    (modelSplitting hθ i hn q ξ).1 = 0 := by
  refine isNondegenerate_iff_separatingLeft.1
    (isNondegenerate_mpullback_of_hasSymplecticTangentImages hi) q _ fun u ↦ ?_
  have h := mem_symplecticNormalSpace_iff.1 hξ u
  rw [eval₂_modelZeroSection, modelSplitting_mfderiv_modelZeroSection, ZeroMemClass.coe_zero,
    SmoothBundleForm.eval₂_zero_left, add_zero] at h
  rw [SmoothBundleForm.eval₂_swap, h, neg_zero]

/-- The fibre component of a tangent vector of the model at the zero vector over `q`: the
connector of `∇` there, which is the second component of the canonical splitting
(`IsCovariantDerivativeOn.connector_zeroSection`). -/
private abbrev modelFiberPart (cov : CovariantDerivative I (Fin r → ℝ)
      fun q ↦ i.symplecticNormalSpace hθ q hn) (q : Q) :
    TangentSpace (I.prod 𝓘(ℝ, Fin r → ℝ)) (modelZeroSection hζU q) →L[ℝ]
      i.symplecticNormalSpace hθ q hn :=
  (cov.isCovariantDerivativeOn (s := univ)).connector
    (zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q)

omit [FiniteDimensional ℝ V] [T2Space Q] [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] in
private theorem modelFiberPart_apply (q : Q) (ξ) :
    modelFiberPart hζU cov q ξ = (modelSplitting hθ i hn q ξ).2 :=
  IsCovariantDerivativeOn.connector_zeroSection _ q ξ

include hi in
/-- The identification of the normal spaces of the zero section with those of `i`, by the fibre
component: the normal class `[ξ]` goes to the normal class `[K ξ]`. -/
private def modelNormalMap (q : Q) :
    (modelZeroSection hζU).isImmersion.NormalSpace q hn →L[ℝ] i.isImmersion.NormalSpace q hn :=
  (i.isImmersion.normalClassL q hn).comp ((i.symplecticNormalSpace hθ q hn).subtypeL.comp
    ((modelFiberPart hζU cov q).comp ((modelZeroSection hζU).symplecticNormalRepresentative
      (hasSymplecticTangentImages_modelZeroSection hi hζU hU) q hn)))

omit [FiniteDimensional ℝ V] in
private theorem modelNormalMap_apply (q : Q) (ν) :
    modelNormalMap hi hζU hU q ν = i.isImmersion.normalClass q hn (modelFiberPart hζU cov q
      ((modelZeroSection hζU).symplecticNormalRepresentative
        (hasSymplecticTangentImages_modelZeroSection hi hζU hU) q hn ν)) := by
  simp [modelNormalMap]

omit [FiniteDimensional ℝ V] in
private theorem modelNormalMap_normalClass (q : Q) (ξ) :
    modelNormalMap hi hζU hU q ((modelZeroSection hζU).isImmersion.normalClass q hn ξ) =
      i.isImmersion.normalClass q hn (modelFiberPart hζU cov q ξ) := by
  rw [modelNormalMap_apply]
  obtain ⟨u, hu⟩ := ((modelZeroSection hζU).isImmersion.normalClass_eq_iff q hn _ _).1
    ((modelZeroSection hζU).normalClass_symplecticNormalRepresentative
      (hasSymplecticTangentImages_modelZeroSection hi hζU hU) q hn
      ((modelZeroSection hζU).isImmersion.normalClass q hn ξ))
  -- The representative differs from `ξ` by a tangent vector of the zero section, which has
  -- no fibre component.
  have h : modelFiberPart hζU cov q ((modelZeroSection hζU).symplecticNormalRepresentative
      (hasSymplecticTangentImages_modelZeroSection hi hζU hU) q hn
        ((modelZeroSection hζU).isImmersion.normalClass q hn ξ)) -
      modelFiberPart hζU cov q ξ = 0 := by
    rw [← map_sub, ← hu, modelFiberPart_apply, ContinuousLinearMap.coe_coe,
      modelSplitting_mfderiv_modelZeroSection]
  rw [sub_eq_zero.1 h]

private theorem symplecticNormalRepresentative_modelNormalMap (q : Q) (ν) :
    i.symplecticNormalRepresentative hi q hn (modelNormalMap hi hζU hU q ν) =
      modelFiberPart hζU cov q ((modelZeroSection hζU).symplecticNormalRepresentative
        (hasSymplecticTangentImages_modelZeroSection hi hζU hU) q hn ν) := by
  rw [modelNormalMap_apply]
  exact i.symplecticNormalRepresentative_normalClass_of_mem hi q hn (Subtype.property _)

/-- The identification of normal spaces is symplectic for the normal symplectic forms. -/
private theorem symplecticNormalForm_modelNormalMap (q : Q) (ν ν') :
    i.symplecticNormalForm hi q hn (modelNormalMap hi hζU hU q ν) (modelNormalMap hi hζU hU q ν') =
      (modelZeroSection hζU).symplecticNormalForm
        (hasSymplecticTangentImages_modelZeroSection hi hζU hU) q hn ν ν' := by
  rw [symplecticNormalForm_apply, symplecticNormalForm_apply,
    symplecticNormalRepresentative_modelNormalMap, symplecticNormalRepresentative_modelNormalMap,
    eval₂_modelZeroSection, fst_modelSplitting_eq_zero hi hζU hU q
      (symplecticNormalRepresentative_mem_symplecticNormalSpace ..),
    fst_modelSplitting_eq_zero hi hζU hU q
      (symplecticNormalRepresentative_mem_symplecticNormalSpace ..),
    modelFiberPart_apply, modelFiberPart_apply]
  simp

/-- The identification of normal spaces is invertible. -/
private theorem isInvertible_modelNormalMap (q : Q) :
    (modelNormalMap hi hζU hU q).IsInvertible := by
  have hz := hasSymplecticTangentImages_modelZeroSection hi hζU hU
  refine ⟨(LinearEquiv.ofBijective (modelNormalMap hi hζU hU q).toLinearMap
    ⟨(injective_iff_map_eq_zero _).2 fun ν hν ↦ ?_,
    fun ν' ↦ ?_⟩).toContinuousLinearEquiv, rfl⟩
  · -- The fibre component of the representative is `θ`-orthogonal to `i` and tangent to it,
    -- hence zero; the representative is vertical, hence zero.
    have h0 := i.symplecticNormalRepresentative_normalClass_of_mem hi q hn (Subtype.property
      (modelFiberPart hζU cov q ((modelZeroSection hζU).symplecticNormalRepresentative
        hz q hn ν)))
    -- `hν` is stated for the underlying linear map of the bijection.
    rw [← modelNormalMap_apply hi hζU hU, show modelNormalMap hi hζU hU q ν = 0 from hν,
      map_zero] at h0
    refine (injective_iff_map_eq_zero _).1
      ((modelZeroSection hζU).symplecticNormalRepresentative_injective hz q hn) ν
      ((modelSplitting hθ i hn q).map_eq_zero_iff.1 (Prod.ext_iff.2
        ⟨fst_modelSplitting_eq_zero hi hζU hU q
          (symplecticNormalRepresentative_mem_symplecticNormalSpace ..), ?_⟩))
    exact (modelFiberPart_apply hζU q _).symm.trans (Subtype.ext h0.symm)
  · -- The class of `w` is the image of the class of the vertical lift of its projection.
    obtain ⟨w, rfl⟩ := i.isImmersion.normalClass_surjective q hn ν'
    refine ⟨(modelZeroSection hζU).isImmersion.normalClass q hn
      ((modelSplitting hθ i hn q).symm (0, i.symplecticNormalProjection hi q hn w)), ?_⟩
    have hp : (modelFiberPart hζU cov q ((modelSplitting hθ i hn q).symm
        (0, i.symplecticNormalProjection hi q hn w)) : TangentSpace J (i q)) =
        i.symplecticNormalProjection hi q hn w :=
      congrArg Subtype.val ((modelFiberPart_apply hζU q _).trans
        (by rw [ContinuousLinearEquiv.apply_symm_apply]))
    refine (modelNormalMap_normalClass hi hζU hU q _).trans ((congrArg _ hp).trans ?_)
    rw [coe_symplecticNormalProjection_apply, normalClass_symplecticNormalRepresentative]

/-- **The identification of normal spaces is smooth**, provided the symplectic normal spaces
include smoothly into the pulled-back ambient tangent bundle. -/
private theorem contMDiff_modelNormalMap
    (hincl : ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, V)) ∞
      (fun v : TotalSpace (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) ↦
        (⟨v.proj, (v.snd : TangentSpace J (i v.proj))⟩ :
          TotalSpace V ((i : Q → M) *ᵖ (TangentSpace J)))))
    (hdim : finrank ℝ (Fin r → ℝ) = finrank ℝ (E × (Fin r → ℝ)) - finrank ℝ E)
    (hdim' : finrank ℝ (Fin r → ℝ) = finrank ℝ V - finrank ℝ E) :
    letI := (modelZeroSection hζU).normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceFiberBundle hn hdim'
    ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, Fin r → ℝ)) ∞
      (fun p : TotalSpace (Fin r → ℝ)
          (fun q ↦ (modelZeroSection hζU).isImmersion.NormalSpace q hn) ↦
        (⟨(Diffeomorph.refl I Q ∞) p.proj, modelNormalMap hi hζU hU p.proj p.snd⟩ :
          TotalSpace (Fin r → ℝ) (fun q' ↦ i.isImmersion.NormalSpace q' hn))) := by
  let := (modelZeroSection hζU).normalSpaceFiberBundle hn hdim
  let := i.normalSpaceFiberBundle hn hdim'
  have : ContMDiffVectorBundle 1 (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) I :=
    .of_le (n := ∞) (by simp)
  -- The symplectic representative along the zero section, read in the tangent bundle of the
  -- total space.
  have h₁ : ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, Fin r → ℝ)).tangent ∞
      (fun p : TotalSpace (Fin r → ℝ)
          (fun q ↦ (modelZeroSection hζU).isImmersion.NormalSpace q hn) ↦
        TotalSpace.mk' (E × (Fin r → ℝ)) (E := TangentSpace (I.prod 𝓘(ℝ, Fin r → ℝ)))
          (zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) p.proj)
          ((modelZeroSection hζU).symplecticNormalRepresentative
            (hasSymplecticTangentImages_modelZeroSection hi hζU hU) p.proj hn p.snd)) :=
    (((contMDiff_subtypeVal (n := ∞) (U := U)).contMDiff_tangentMap (m := ∞) (by simp)).comp
      ((modelZeroSection hζU).contMDiff_symplecticNormalRepresentative
        (hasSymplecticTangentImages_modelZeroSection hi hζU hU) hn (m := ∞) (by simp) (by simp)
        hdim)).congr fun p ↦
      congrArg₂ (fun x (v : E × (Fin r → ℝ)) ↦
          TotalSpace.mk' (E × (Fin r → ℝ)) (E := TangentSpace (I.prod 𝓘(ℝ, Fin r → ℝ))) x v)
        (congrArg Subtype.val (modelZeroSection_apply hζU p.proj)).symm
        (Manifold.mfderiv_subtype_val_apply _ _).symm
  -- Apply the connector, a smooth section of `Hom(T(TQ^θ), π^* TQ^θ)`, and read the result in
  -- the intrinsic normal bundle of `i`.
  have hϕ := (cov.contMDiff_connector (n := ∞)).comp ((contMDiff_zeroSection ℝ _).comp
    (contMDiff_proj (F := Fin r → ℝ) fun q ↦ (modelZeroSection hζU).isImmersion.NormalSpace q hn))
  simp only [Function.comp_def] at hϕ
  have h₂ := hϕ.clm_bundle_apply (F₂ := Fin r → ℝ)
    (E₂ := ((⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
      C(TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn, Q)) :
        TotalSpace (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) → Q) *ᵖ
      fun q ↦ i.symplecticNormalSpace hθ q hn) h₁
  refine ((i.contMDiff_normalQuotientMap hn (m := ∞) (by simp) hdim').comp (hincl.comp
    ((Bundle.Pullback.contMDiff_lift _ (contMDiff_proj _)).comp h₂))).congr fun p ↦ ?_
  simp only [Function.comp_apply, normalQuotientMap_apply, Diffeomorph.coe_refl, id_eq,
    modelNormalMap_apply]
  -- Both sides are the normal class of `K` of the representative, over `p.proj`; they differ
  -- only in reading the base point of the zero section through `Pullback.lift` and the bundle
  -- projection.
  rfl

/-- The ambient extension of the identity of `Q` and of the identification of normal spaces is
`ξ ↦ di_q (dπ ξ) + K ξ`. -/
private theorem symplecticNormalExtension_modelNormalMap_apply (q : Q) (ξ) :
    symplecticNormalExtension (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
        (cov.minimalCouplingForm (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn) hΩ
          (SmoothForm.mpullback i i.contMDiff θ))) (modelZeroSection hζU) i hi
        (Diffeomorph.refl I Q ∞) hn hn (modelNormalMap hi hζU hU) q ξ =
      mfderiv I J i q (modelSplitting hθ i hn q ξ).1 +
        ((modelSplitting hθ i hn q ξ).2 : TangentSpace J (i q)) := by
  let L : TangentSpace (I.prod 𝓘(ℝ, Fin r → ℝ)) (modelZeroSection hζU q) →L[ℝ]
      TangentSpace J (i q) :=
    (mfderiv I J i q).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (modelSplitting hθ i hn q).toContinuousLinearMap) +
      (i.symplecticNormalSpace hθ q hn).subtypeL.comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (modelSplitting hθ i hn q).toContinuousLinearMap)
  have hL (ξ) : L ξ = mfderiv I J i q (modelSplitting hθ i hn q ξ).1 +
      ((modelSplitting hθ i hn q ξ).2 : TangentSpace J (i q)) := rfl
  refine (DFunLike.congr_fun (eq_symplecticNormalExtension (modelZeroSection hζU)
    (hasSymplecticTangentImages_modelZeroSection hi hζU hU) i hi (Diffeomorph.refl I Q ∞) hn hn
    _ q L (fun u ↦ ?_) (fun ν ↦ ?_)) ξ).symm.trans (hL ξ)
  · refine (hL _).trans ?_
    rw [modelSplitting_mfderiv_modelZeroSection]
    -- `id` acts on `TangentSpace I q`, which `simp` sees only as the model space `E`.
    simp only [ZeroMemClass.coe_zero, add_zero, Diffeomorph.coe_refl, mfderiv_id]
    rfl
  · refine (hL _).trans ((symplecticNormalRepresentative_modelNormalMap hi hζU hU q ν).symm ▸ ?_)
    rw [fst_modelSplitting_eq_zero hi hζU hU q
      (symplecticNormalRepresentative_mem_symplecticNormalSpace ..), modelFiberPart_apply, map_zero,
      zero_add]

end Model

/-- **The minimal coupling normal form near a compact symplectic submanifold.** Let `θ` be a
closed nondegenerate two-form on a Hausdorff, second-countable boundaryless manifold `M`, and let
`i : Q → M` be an embedding of a compact nonempty boundaryless manifold with symplectic tangent
images, of codimension `r`. Let `∇` be a smooth connection on the symplectic normal bundle
`TQ^θ`, and `U` an open neighbourhood of its zero section on which the minimal coupling form
`ω_∇` of `∇`, of the fibre forms `Ω = θ|TQ^θ` and of `σ = i^* θ` is nondegenerate. Then a
neighbourhood `U₀ ⊆ U` of the zero section is symplectomorphic to a neighbourhood `U₁` of `i(Q)`
by a diffeomorphism `φ : U₀ → U₁` with `φ^* θ = ω_∇`, sending the zero vector over `q` to `i q`,
whose differential there is `ξ ↦ di_q (dπ ξ) + K ξ`, for the canonical splitting
`ξ ↦ (dπ ξ, K ξ)` of `T_(0_q)(TQ^θ)` (`TauCeti.Bundle.zeroSectionTangentEquiv`). -/
theorem exists_diffeomorph_opens_minimalCouplingForm_of_isNondegenerate [I.Boundaryless]
    [J.Boundaryless] [CompactSpace Q] [Nonempty Q] [T2Space M] [SecondCountableTopology M]
    (hθc : θ.IsClosed) (i : SmoothEmbedding I J ∞ Q M) (hi : hθ.HasSymplecticTangentImages I i)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hr : finrank ℝ V = finrank ℝ E + r) :
    haveI : T2Space Q := i.isEmbedding.t2Space
    letI := i.symplecticNormalFiberBundle hi hn (m := ∞) (by simp) (by simp) hr
    letI := i.symplecticNormalVectorBundle hi hn (m := ∞) (by simp) (by simp) hr
    haveI := i.symplecticNormalContMDiffVectorBundle hi hn (m := ∞) (by simp) (by simp) hr
    ∀ (cov : CovariantDerivative I (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)
      [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
      (U : Opens (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn))
      (hζU : ∀ q, zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q ∈ U),
      SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : U → _)
        contMDiff_subtypeVal (cov.minimalCouplingForm
          (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn)
          (i.contMDiff_symplecticNormalSpaceFlat hi hn (by simp) (by simp) hr)
          (SmoothForm.mpullback i i.contMDiff θ))) →
      ∃ (U₀ : Opens U) (U₁ : Opens M) (φ : U₀ ≃ₘ⟮I.prod 𝓘(ℝ, Fin r → ℝ), J⟯ U₁),
        (∀ q, ∃ h : (⟨_, hζU q⟩ : U) ∈ U₀, (φ ⟨_, h⟩ : M) = i q ∧
          ∀ ξ, mfderiv (I.prod 𝓘(ℝ, Fin r → ℝ)) J φ ⟨_, h⟩ ξ =
            mfderiv I J i q (TauCeti.Bundle.zeroSectionTangentEquiv (I := I)
                (V := fun q ↦ i.symplecticNormalSpace hθ q hn) q ξ).1 +
              ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I)
                (V := fun q ↦ i.symplecticNormalSpace hθ q hn) q ξ).2 : TangentSpace J (i q))) ∧
        SmoothForm.mpullback φ φ.contMDiff
            (SmoothForm.mpullback (Subtype.val : U₁ → M) contMDiff_subtypeVal θ) =
          SmoothForm.mpullback (Subtype.val : U₀ → U) contMDiff_subtypeVal
            (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
              (cov.minimalCouplingForm (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn)
                (i.contMDiff_symplecticNormalSpaceFlat hi hn (by simp) (by simp) hr)
                (SmoothForm.mpullback i i.contMDiff θ))) := by
  have : T2Space Q := i.isEmbedding.t2Space
  have : SecondCountableTopology Q := i.isEmbedding.secondCountableTopology
  let := i.symplecticNormalFiberBundle hi hn (m := ∞) (by simp) (by simp) hr
  let := i.symplecticNormalVectorBundle hi hn (m := ∞) (by simp) (by simp) hr
  have := i.symplecticNormalContMDiffVectorBundle hi hn (m := ∞) (by simp) (by simp) hr
  intro cov _ U hζU hU
  have hdim : finrank ℝ (Fin r → ℝ) = finrank ℝ (E × (Fin r → ℝ)) - finrank ℝ E := by
    simp [Module.finrank_prod]
  have hdim' : finrank ℝ (Fin r → ℝ) = finrank ℝ V - finrank ℝ E := by
    rw [Module.finrank_fin_fun]
    omega
  -- The zero section of `(U, ω_∇)` and `i` are symplectic embeddings of `(Q, σ)` with normal
  -- bundles identified by the fibre component; apply the symplectic neighbourhood theorem.
  obtain ⟨U₀, U₁, φ, hφ, hpull⟩ := exists_diffeomorph_opens_mfderiv_eq_symplecticNormalExtension
    (hθ := hU) (hσ := hθ) ((cov.isClosed_minimalCouplingForm _ (hθc.mpullback _ _)).mpullback _ _)
    hθc (modelZeroSection hζU) (hasSymplecticTangentImages_modelZeroSection hi hζU hU) i hi
    (Diffeomorph.refl I Q ∞) (mpullback_modelZeroSection hζU).symm hn (modelNormalMap hi hζU hU)
    (isInvertible_modelNormalMap hi hζU hU) (symplecticNormalForm_modelNormalMap hi hζU hU) hdim
    hdim'
    (contMDiff_modelNormalMap hi hζU hU
      (i.contMDiff_symplecticNormalSpace_inclusion hi hn (m := ∞) (by simp) (by simp) hr) hdim
      hdim')
  refine ⟨U₀, U₁, φ, fun q ↦ ?_, hpull⟩
  obtain ⟨h, hφq, hdφ⟩ := modelZeroSection_apply hζU q ▸ hφ q
  exact ⟨h, hφq, fun ξ ↦
    (hdφ ξ).trans (symplecticNormalExtension_modelNormalMap_apply hi hζU hU q ξ)⟩

/-- **A neighbourhood of a compact symplectic submanifold is a minimal coupling model.** Let `θ` be
a closed nondegenerate two-form on a Hausdorff, second-countable boundaryless manifold `M`, and let
`i : Q → M` be an embedding of a compact nonempty boundaryless manifold with symplectic tangent
images, of codimension `r`. Then the symplectic normal bundle `TQ^θ` carries a smooth connection
`∇`, and its zero section an open neighbourhood `U` on which the minimal coupling form `ω_∇` of
`∇`, of the fibre forms `Ω = θ|TQ^θ` and of `σ = i^* θ` is symplectic, such that a neighbourhood
`U₀ ⊆ U` of the zero section is symplectomorphic to a neighbourhood `U₁` of `i(Q)` by a
diffeomorphism `φ : U₀ → U₁` sending the zero vector over `q` to `i q`, with differential
`ξ ↦ di_q (dπ ξ) + K ξ` there. Every such `∇` and `U` will do
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm_of_isNondegenerate`). -/
theorem exists_diffeomorph_opens_minimalCouplingForm [I.Boundaryless]
    [J.Boundaryless] [CompactSpace Q] [Nonempty Q] [T2Space M] [SecondCountableTopology M]
    (hθc : θ.IsClosed) (i : SmoothEmbedding I J ∞ Q M) (hi : hθ.HasSymplecticTangentImages I i)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hr : finrank ℝ V = finrank ℝ E + r) :
    haveI : T2Space Q := i.isEmbedding.t2Space
    letI := i.symplecticNormalFiberBundle hi hn (m := ∞) (by simp) (by simp) hr
    letI := i.symplecticNormalVectorBundle hi hn (m := ∞) (by simp) (by simp) hr
    haveI := i.symplecticNormalContMDiffVectorBundle hi hn (m := ∞) (by simp) (by simp) hr
    ∃ (cov : CovariantDerivative I (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)
      (_ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
      (U : Opens (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn))
      (hζU : ∀ q, zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q ∈ U),
      SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U → _)
        contMDiff_subtypeVal (cov.minimalCouplingForm
          (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn)
          (i.contMDiff_symplecticNormalSpaceFlat hi hn (by simp) (by simp) hr)
          (SmoothForm.mpullback i i.contMDiff θ))) ∧
      ∃ (U₀ : Opens U) (U₁ : Opens M) (φ : U₀ ≃ₘ⟮I.prod 𝓘(ℝ, Fin r → ℝ), J⟯ U₁),
        (∀ q, ∃ h : (⟨_, hζU q⟩ : U) ∈ U₀, (φ ⟨_, h⟩ : M) = i q ∧
          ∀ ξ, mfderiv (I.prod 𝓘(ℝ, Fin r → ℝ)) J φ ⟨_, h⟩ ξ =
            mfderiv I J i q (TauCeti.Bundle.zeroSectionTangentEquiv (I := I)
                (V := fun q ↦ i.symplecticNormalSpace hθ q hn) q ξ).1 +
              ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I)
                (V := fun q ↦ i.symplecticNormalSpace hθ q hn) q ξ).2 : TangentSpace J (i q))) ∧
        SmoothForm.mpullback φ φ.contMDiff
            (SmoothForm.mpullback (Subtype.val : U₁ → M) contMDiff_subtypeVal θ) =
          SmoothForm.mpullback (Subtype.val : U₀ → U) contMDiff_subtypeVal
            (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
              (cov.minimalCouplingForm (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn)
                (i.contMDiff_symplecticNormalSpaceFlat hi hn (by simp) (by simp) hr)
                (SmoothForm.mpullback i i.contMDiff θ))) := by
  have : T2Space Q := i.isEmbedding.t2Space
  let := i.symplecticNormalFiberBundle hi hn (m := ∞) (by simp) (by simp) hr
  let := i.symplecticNormalVectorBundle hi hn (m := ∞) (by simp) (by simp) hr
  have := i.symplecticNormalContMDiffVectorBundle hi hn (m := ∞) (by simp) (by simp) hr
  -- A smooth connection exists, and its minimal coupling form is nondegenerate near the zero
  -- section.
  obtain ⟨cov, _, -⟩ :=
    i.exists_contMDiffCovariantDerivative_derivBilinearTensor_symplecticNormalSpaceFlat_eq_zero hi
      hn le_rfl hr
  obtain ⟨U, hUo, hζ, hnd⟩ := cov.exists_isOpen_nondegenerate_bilinFormAt_minimalCouplingForm
    (i.contMDiff_symplecticNormalSpaceFlat hi hn (by simp) (by simp) hr)
    (isNondegenerate_mpullback_of_hasSymplecticTangentImages hi)
    (fun q ↦ symplecticNormalSpaceFlat_neg_eq i q hn)
    (fun q a ha ↦ (injective_iff_map_eq_zero _).1 (i.symplecticNormalSpaceFlat_injective hi q hn) a
      (ContinuousLinearMap.ext ha))
  have hU : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : (⟨U, hUo⟩ :
      Opens _) → _) contMDiff_subtypeVal (cov.minimalCouplingForm
        (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn)
        (i.contMDiff_symplecticNormalSpaceFlat hi hn (by simp) (by simp) hr)
        (SmoothForm.mpullback i i.contMDiff θ))) :=
    isNondegenerate_iff_separatingLeft.2 fun z v hv ↦
      ((nondegenerate_bilinFormAt_mpullback_subtype_val_iff z).2 (hnd z z.property)).1 v
        fun w ↦ (SmoothForm.bilinFormAt_apply _ z v w).trans (hv w)
  exact ⟨cov, inferInstance, ⟨U, hUo⟩, fun q ↦ hζ ⟨q, rfl⟩,
    ⟨(cov.isClosed_minimalCouplingForm _ (hθc.mpullback _ _)).mpullback _ _, hU⟩,
    exists_diffeomorph_opens_minimalCouplingForm_of_isNondegenerate hθc i hi hn hr cov ⟨U, hUo⟩
      (fun q ↦ hζ ⟨q, rfl⟩) hU⟩

end TauCeti.SmoothEmbedding
