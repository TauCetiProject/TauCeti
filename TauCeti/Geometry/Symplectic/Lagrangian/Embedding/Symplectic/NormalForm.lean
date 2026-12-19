/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Neighborhood
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Action
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Connection
public import TauCeti.Geometry.Symplectic.MinimalCoupling.Bundle
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LinearBundleAction.Connector
import TauCeti.Geometry.Manifold.VectorBundle.LinearAction
import TauCeti.Geometry.Symplectic.MinimalCoupling.Bundle.Invariant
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
`TauCeti.SmoothTwoForm.IsSymplectic` (`Coisotropic/NormalForm.lean`), including its choice of an
`Opens` model neighbourhood of the zero section, since the model form is symplectic only near the
zero section.

**Submanifolds of fixed points.** Let a compact Lie group `Γ` act smoothly on `M` preserving `θ`
and fix `i(Q)` pointwise, acting trivially on `Q`. It acts on `TQ^θ` by the differentials of its
action on `M` (`TauCeti.SmoothEmbedding.symplecticNormalAction`), which fix the zero section, and
`TQ^θ` carries a smooth invariant connection, a Haar average
(`TauCeti.SmoothEmbedding.exists_contMDiffCovariantDerivative_symplecticNormalAction`), whose
minimal coupling form is invariant (`CovariantDerivative.mpullback_minimalCouplingForm_inv_smul`).
On the invariant core of a neighbourhood of the zero section where it is nondegenerate
(`TopologicalSpace.Opens.invariantCore`), the action restricts, and the identification `[ξ] ↦ [K ξ]`
of normal spaces intertwines the isotropy representations: at the zero vector the connector
carries the differential of the action on `TQ^θ` to the differential of the action on `M`
(`TauCeti.LinearBundleAction.connector_mfderiv_inv_smul`). The equivariant symplectic neighbourhood
theorem (`exists_equivariant_diffeomorph_opens_mfderiv_eq_symplecticNormalExtension`, in the
namespace `TauCeti.SmoothEmbedding`) then makes `φ` equivariant
(`TauCeti.SmoothEmbedding.exists_equivariant_diffeomorph_opens_minimalCouplingForm`). So near a
compact symplectic submanifold of fixed points, the action is equivariantly symplectomorphic to the
linear action on the symplectic normal bundle with an invariant minimal coupling form.

## Main results

* `TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm_of_isNondegenerate`: for
  every smooth connection on the symplectic normal bundle and every neighbourhood of the zero
  section on which its minimal coupling form is nondegenerate, a neighbourhood of the zero section
  is symplectomorphic to a neighbourhood of the compact symplectic submanifold, the zero section
  going to the submanifold with the canonical differential.
* `TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm`: a compact symplectic
  submanifold has a neighbourhood symplectomorphic to a neighbourhood of the zero section of its
  symplectic normal bundle with a minimal coupling form.
* `TauCeti.SmoothEmbedding.exists_equivariant_diffeomorph_opens_minimalCouplingForm`: near a
  compact symplectic submanifold of fixed points of a compact Lie group of symplectomorphisms, the
  neighbourhood is equivariantly symplectomorphic to a neighbourhood of the zero section of the
  symplectic normal bundle, with the linear action and the minimal coupling form of an invariant
  connection.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.4 (the symplectic neighbourhood theorem and the symplectic
  normal bundle).
* V. Guillemin, E. Lerman and S. Sternberg, *Symplectic fibrations and multiplicity diagrams*,
  Cambridge University Press, 1996, Section 1.4 (minimal coupling).
* V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 22 (equivariant normal forms near invariant submanifolds).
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
      hi.isNondegenerate_mpullback i.isSmoothEmbedding)).1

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
  exact (cov.eval₂_minimalCouplingForm_zeroSection _ _ (i.symplecticNormalSpaceFlat_swap hθ q hn)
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
    (hi.isNondegenerate_mpullback i.isSmoothEmbedding) q _ fun u ↦ ?_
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
    (hi.isNondegenerate_mpullback i.isSmoothEmbedding)
    (fun q ↦ i.symplecticNormalSpaceFlat_swap hθ q hn)
    (fun q a ha ↦ (injective_iff_map_eq_zero _).1 (i.symplecticNormalSpaceFlat_injective hi q hn) a
      (ContinuousLinearMap.ext ha))
  have hU : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : (⟨U, hUo⟩ :
      Opens _) → _) contMDiff_subtypeVal (cov.minimalCouplingForm
        (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn)
        (i.contMDiff_symplecticNormalSpaceFlat hi hn (by simp) (by simp) hr)
        (SmoothForm.mpullback i i.contMDiff θ))) :=
    isNondegenerate_mpullback_subtype_val_of_forall fun z ↦ hnd z z.property
  exact ⟨cov, inferInstance, ⟨U, hUo⟩, fun q ↦ hζ ⟨q, rfl⟩,
    ⟨(cov.isClosed_minimalCouplingForm _ (hθc.mpullback _ _)).mpullback _ _, hU⟩,
    exists_diffeomorph_opens_minimalCouplingForm_of_isNondegenerate hθc i hi hn hr cov ⟨U, hUo⟩
      (fun q ↦ hζ ⟨q, rfl⟩) hU⟩

/-! ### Equivariance along submanifolds of fixed points -/

section Equivariant

variable {EΓ HΓ Γ : Type*} [NormedAddCommGroup EΓ] [NormedSpace ℝ EΓ] [TopologicalSpace HΓ]
  {IΓ : ModelWithCorners ℝ EΓ HΓ} [Group Γ] [TopologicalSpace Γ] [ChartedSpace HΓ Γ]
  [LieGroup IΓ ∞ Γ] [MulAction Γ Q] [MulAction Γ M] [ContMDiffSMul IΓ J ∞ Γ M]
  [I.Boundaryless] [T2Space Q] {i : SmoothEmbedding I J ∞ Q M} {hn : (∞ : ℕ∞ω) ≠ 0}
  {hf : ∀ (g : Γ) q, i (g • q) = g • i q}
  {hθΓ : ∀ g : Γ, SmoothForm.mpullback (fun y : M ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := IΓ) g) θ = θ}
  [FiberBundle (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn]
  [VectorBundle ℝ (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn]
  [ContMDiffVectorBundle ∞ (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) I]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ Q] [I.Boundaryless] [T2Space Q]
  [FiberBundle (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn]
  [VectorBundle ℝ (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn]
  [ContMDiffVectorBundle ∞ (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) I] in
/-- When `Γ` acts trivially on `Q`, its action on the symplectic normal bundle fixes the zero
section. -/
private theorem smul_zeroSection_eq_self (hQ : ∀ (g : Γ) (q : Q), g • q = q) (g : Γ) (q : Q) :
    letI := (i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn).totalSpaceMulAction
    g • zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q =
      zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q := by
  rw [LinearBundleAction.smul_zeroSection, hQ]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ Q] [IsManifold J ∞ M]
  [TopologicalSpace Γ] [I.Boundaryless] [T2Space Q] in
variable (hf) in
include hf in
/-- When `Γ` acts trivially on `Q` and `i` is equivariant, `Γ` fixes the image of `i`. -/
private theorem smul_apply_eq_self (hQ : ∀ (g : Γ) (q : Q), g • q = q) (g : Γ) (q : Q) :
    g • i q = i q := by
  rw [← hf, hQ]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [I.Boundaryless] [T2Space Q] in
/-- **The connector along the zero section intertwines the actions.** Let `Γ` act trivially on
`Q`, and let `∇` be invariant under its action on the symplectic normal bundle. At the zero vector
over `q`, the connector `K` of `∇` carries the differential of the action of `a` on the total
space to the differential of the action of `a` on `M` at `i q`: `K (d(a •) ξ) = d(a •) (K ξ)`. -/
private theorem coe_connector_mfderiv_smul_zeroSection (hQ : ∀ (g : Γ) (q : Q), g • q = q)
    (cov : CovariantDerivative I (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)
    (hΦ : ∀ g : Γ, MDifferentiable (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, Fin r → ℝ))
      fun v : TotalSpace (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun q ↦ i.symplecticNormalSpace hθ q hn) (g⁻¹ • v.proj)
          ((i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g v.proj).symm v.snd))
    (hinv : ∀ (g : Γ) {s : Π q : Q, i.symplecticNormalSpace hθ q hn} {y : Q},
      MDifferentiableAt I (I.prod 𝓘(ℝ, Fin r → ℝ)) (fun x ↦ TotalSpace.mk' (Fin r → ℝ)
        (E := fun q ↦ i.symplecticNormalSpace hθ q hn) x (s x)) (g⁻¹ • y) →
      cov (fun z ↦ i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g z (s (g⁻¹ • z))) y =
        (i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g y :
            i.symplecticNormalSpace hθ (g⁻¹ • y) hn →L[ℝ] i.symplecticNormalSpace hθ y hn) ∘L
          cov s (g⁻¹ • y) ∘L mfderiv I I (fun z : Q ↦ g⁻¹ • z) y)
    (a : Γ) (q : Q) {w : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn}
    (hw : w = zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q)
    (ξ : TangentSpace (I.prod 𝓘(ℝ, Fin r → ℝ)) w) :
    (((cov.isCovariantDerivativeOn (s := univ)).connector
        (zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q)
        (mfderiv (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, Fin r → ℝ))
          (fun v : TotalSpace (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) ↦
            TotalSpace.mk' (Fin r → ℝ) (E := fun q ↦ i.symplecticNormalSpace hθ q hn)
              (a⁻¹⁻¹ • v.proj)
              ((i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn a⁻¹ v.proj).symm v.snd))
          w ξ)).val : V) =
      mfderiv J J (fun y : M ↦ a • y) (i q)
        ((cov.isCovariantDerivativeOn (s := univ)).connector
          (zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q) ξ).val := by
  subst hw
  have : ContMDiffVectorBundle 1 (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) I :=
    .of_le (n := ∞) (by simp)
  set Φ := i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn
  -- The image of the zero vector over `q` under the action of `a` is the zero vector over `q`.
  have hw : TotalSpace.mk' (Fin r → ℝ) (E := fun q ↦ i.symplecticNormalSpace hθ q hn)
      (a⁻¹⁻¹ • (zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q).proj)
      ((Φ a⁻¹ (zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q).proj).symm
        (zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q).snd) =
        zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q :=
    letI := Φ.totalSpaceMulAction
    (Φ.totalSpaceMulAction_smul_def a _).symm.trans (smul_zeroSection_eq_self hQ a q)
  -- The connector at that point, read in the ambient tangent space, does not depend on how the
  -- point is written.
  have hpt : ∀ w, w = zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q →
      ∀ ζ : TangentSpace (I.prod 𝓘(ℝ, Fin r → ℝ))
        (zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q),
      (((cov.isCovariantDerivativeOn (s := univ)).connector w ζ).val : V) =
        (((cov.isCovariantDerivativeOn (s := univ)).connector
          (zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q) ζ).val : V) := by
    rintro _ rfl ζ
    rfl
  refine (hpt _ hw _).symm.trans ?_
  rw [Φ.connector_mfderiv_inv_smul hΦ (cov.isCovariantDerivativeOn (s := univ)) a⁻¹ (hinv a⁻¹)
    (mem_univ q) (mem_univ _) ξ, coe_symplecticNormalAction_symm_apply]
  -- `a⁻¹⁻¹ = a`, rewritten under the dependent tangent spaces by reading both sides in `V`.
  exact congrFun (congrArg (fun g : Γ ↦ fun v : V ↦
    (mfderiv J J (fun y : M ↦ g • y) (i q) v : V)) (inv_inv a)) _

omit [FiniteDimensional ℝ V] [I.Boundaryless] in
/-- When `Γ` acts trivially on `Q`, the action of `g⁻¹` on the total space of the symplectic normal
bundle preserves the minimal coupling form of an invariant connection. -/
private theorem mpullback_inv_smul_minimalCouplingForm (hQ : ∀ (g : Γ) (q : Q), g • q = q)
    (cov : CovariantDerivative I (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {hΩ : ContMDiff I (I.prod 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)
        (E := fun q ↦ i.symplecticNormalSpace hθ q hn →L[ℝ]
          i.symplecticNormalSpace hθ q hn →L[ℝ] ℝ)
        q (i.symplecticNormalSpaceFlat hθ q hn))}
    (hΦ : ∀ g : Γ, ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, Fin r → ℝ)) ∞
      fun v : TotalSpace (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun q ↦ i.symplecticNormalSpace hθ q hn) (g⁻¹ • v.proj)
          ((i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g v.proj).symm v.snd))
    (hinv : ∀ (g : Γ) {s : Π q : Q, i.symplecticNormalSpace hθ q hn} {y : Q},
      MDifferentiableAt I (I.prod 𝓘(ℝ, Fin r → ℝ)) (fun x ↦ TotalSpace.mk' (Fin r → ℝ)
        (E := fun q ↦ i.symplecticNormalSpace hθ q hn) x (s x)) (g⁻¹ • y) →
      cov (fun z ↦ i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g z (s (g⁻¹ • z))) y =
        (i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g y :
            i.symplecticNormalSpace hθ (g⁻¹ • y) hn →L[ℝ] i.symplecticNormalSpace hθ y hn) ∘L
          cov s (g⁻¹ • y) ∘L mfderiv I I (fun z : Q ↦ g⁻¹ • z) y)
    (g : Γ) :
    SmoothForm.mpullback _ (hΦ g)
        (cov.minimalCouplingForm _ hΩ (SmoothForm.mpullback i i.contMDiff θ)) =
      cov.minimalCouplingForm _ hΩ (SmoothForm.mpullback i i.contMDiff θ) := by
  -- On `Q` the action of `g⁻¹` is the identity, which preserves `i^* θ`.
  have hg : ContMDiff I I ∞ fun y : Q ↦ g⁻¹ • y := contMDiff_id.congr fun y ↦ hQ _ y
  exact cov.mpullback_minimalCouplingForm_inv_smul hΩ _ hΦ g (hinv g)
    (i.symplecticNormalSpaceFlat_symplecticNormalAction g) hg
    ((SmoothForm.mpullback_congr hg contMDiff_id (funext (hQ _)) _).trans
      (LinearMap.congr_fun SmoothForm.mpullback_id _))

omit [FiniteDimensional ℝ V] [T2Space Q] in
/-- When `Γ` acts trivially on `Q` and on an open neighbourhood `U` of the zero section through
its action on the symplectic normal bundle, it fixes the zero section of `U`. -/
private theorem smul_modelZeroSection (hQ : ∀ (g : Γ) (q : Q), g • q = q)
    {U : Opens (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)} [MulAction Γ U]
    {hζU : ∀ q, zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q ∈ U}
    (hUsmul : ∀ (a : Γ) (x : U), ((a • x : U) : TotalSpace (Fin r → ℝ)
        fun q ↦ i.symplecticNormalSpace hθ q hn) =
      TotalSpace.mk' (Fin r → ℝ) (E := fun q ↦ i.symplecticNormalSpace hθ q hn)
        (a⁻¹⁻¹ • (x : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn).proj)
        ((i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn a⁻¹
          (x : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn).proj).symm
          (x : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn).snd))
    (a : Γ) (q : Q) :
    a • modelZeroSection hζU q = modelZeroSection hζU q := by
  let := (i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn).totalSpaceMulAction
  rw [modelZeroSection_apply]
  exact Subtype.ext ((hUsmul a _).trans
    (((i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn).totalSpaceMulAction_smul_def a
      _).symm.trans (smul_zeroSection_eq_self hQ a q)))

omit [FiniteDimensional ℝ V] in
/-- **The identification of normal spaces is equivariant.** When `Γ` acts trivially on `Q` and on
an open neighbourhood `U` of the zero section through its action on the symplectic normal bundle,
and `∇` is invariant, the identification of the normal spaces of the zero section of `U` with those
of `i` by the fibre component intertwines the isotropy representations of `Γ`. -/
private theorem modelNormalMap_fixedNormalRepresentation (hQ : ∀ (g : Γ) (q : Q), g • q = q)
    (hi : hθ.HasSymplecticTangentImages I i)
    (cov : CovariantDerivative I (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {hΩ : ContMDiff I (I.prod 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)
        (E := fun q ↦ i.symplecticNormalSpace hθ q hn →L[ℝ]
          i.symplecticNormalSpace hθ q hn →L[ℝ] ℝ)
        q (i.symplecticNormalSpaceFlat hθ q hn))}
    (hΦ : ∀ g : Γ, MDifferentiable (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, Fin r → ℝ))
      fun v : TotalSpace (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun q ↦ i.symplecticNormalSpace hθ q hn) (g⁻¹ • v.proj)
          ((i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g v.proj).symm v.snd))
    (hinv : ∀ (g : Γ) {s : Π q : Q, i.symplecticNormalSpace hθ q hn} {y : Q},
      MDifferentiableAt I (I.prod 𝓘(ℝ, Fin r → ℝ)) (fun x ↦ TotalSpace.mk' (Fin r → ℝ)
        (E := fun q ↦ i.symplecticNormalSpace hθ q hn) x (s x)) (g⁻¹ • y) →
      cov (fun z ↦ i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g z (s (g⁻¹ • z))) y =
        (i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g y :
            i.symplecticNormalSpace hθ (g⁻¹ • y) hn →L[ℝ] i.symplecticNormalSpace hθ y hn) ∘L
          cov s (g⁻¹ • y) ∘L mfderiv I I (fun z : Q ↦ g⁻¹ • z) y)
    {U : Opens (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)} [MulAction Γ U]
    (hζU : ∀ q, zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q ∈ U)
    (hU : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : U → _)
      contMDiff_subtypeVal (cov.minimalCouplingForm
        (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn) hΩ
        (SmoothForm.mpullback i i.contMDiff θ))))
    (hUsmul : ∀ (a : Γ) (x : U), ((a • x : U) : TotalSpace (Fin r → ℝ)
        fun q ↦ i.symplecticNormalSpace hθ q hn) =
      TotalSpace.mk' (Fin r → ℝ) (E := fun q ↦ i.symplecticNormalSpace hθ q hn)
        (a⁻¹⁻¹ • (x : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn).proj)
        ((i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn a⁻¹
          (x : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn).proj).symm
          (x : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn).snd))
    (hd : ∀ q (b : Γ), MDifferentiableAt (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, Fin r → ℝ))
      (fun y : U ↦ b • y) (modelZeroSection hζU q))
    (hd' : ∀ q (b : Γ), MDifferentiableAt J J (fun y : M ↦ b • y) (i q)) (a : Γ) (q : Q) (ν) :
    modelNormalMap hi hζU hU q
        ((modelZeroSection hζU).fixedNormalRepresentation (smul_modelZeroSection hQ hUsmul) q hn
          (hd q) a ν) =
      i.fixedNormalRepresentation (smul_apply_eq_self hf hQ) q hn (hd' q) a
        (modelNormalMap hi hζU hU q ν) := by
  obtain ⟨ξ, rfl⟩ := (modelZeroSection hζU).isImmersion.normalClass_surjective q hn ν
  rw [fixedNormalRepresentation_normalClass]
  -- The differential of the action at the zero vector lands in the tangent space at its image,
  -- which `rw` does not identify with the tangent space at the zero vector.
  refine (modelNormalMap_normalClass hi hζU hU q _).trans ?_
  rw [modelNormalMap_normalClass, fixedNormalRepresentation_normalClass]
  congr 1
  -- On `U` the action is the restriction of the action on the total space.
  rw [Manifold.mfderiv_apply_of_subtype_val_comp_eq
    (A := fun v : TotalSpace (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) ↦
      TotalSpace.mk' (Fin r → ℝ) (E := fun q ↦ i.symplecticNormalSpace hθ q hn)
        (a⁻¹⁻¹ • v.proj)
        ((i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn a⁻¹ v.proj).symm v.snd))
    (funext (hUsmul a)) ξ]
  exact coe_connector_mfderiv_smul_zeroSection hQ cov hΦ hinv a q
    (congrArg Subtype.val (modelZeroSection_apply hζU q)) ξ

omit [MulAction Γ Q] [MulAction Γ M] [I.Boundaryless] in
/-- For a compact group acting on the total space of the symplectic normal bundle and fixing its
zero section, the minimal coupling form of a connection is nondegenerate on the invariant core of
some open neighbourhood of the zero section. -/
private theorem exists_isNondegenerate_invariantCore [CompactSpace Γ]
    [MulAction Γ (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)]
    [ContinuousSMul Γ (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)]
    (hi : hθ.HasSymplecticTangentImages I i)
    (h0 : ∀ (g : Γ) q, g • zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q =
      zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q)
    (cov : CovariantDerivative I (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hΩ : ContMDiff I (I.prod 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)
        (E := fun q ↦ i.symplecticNormalSpace hθ q hn →L[ℝ]
          i.symplecticNormalSpace hθ q hn →L[ℝ] ℝ)
        q (i.symplecticNormalSpaceFlat hθ q hn))) :
    ∃ U : Opens (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn),
      (∀ q, zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q ∈
        U.invariantCore Γ) ∧
      SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : U.invariantCore Γ → _)
        contMDiff_subtypeVal (cov.minimalCouplingForm _ hΩ (SmoothForm.mpullback i i.contMDiff θ)))
    := by
  obtain ⟨U, hUo, hζ, hnd⟩ := cov.exists_isOpen_nondegenerate_bilinFormAt_minimalCouplingForm
    hΩ (hi.isNondegenerate_mpullback i.isSmoothEmbedding)
    (fun q ↦ i.symplecticNormalSpaceFlat_swap hθ q hn)
    (fun q a ha ↦ (injective_iff_map_eq_zero _).1 (i.symplecticNormalSpaceFlat_injective hi q hn) a
      (ContinuousLinearMap.ext ha))
  refine ⟨⟨U, hUo⟩, fun q ↦ Opens.mem_invariantCore.2 fun g ↦ ?_,
    isNondegenerate_mpullback_subtype_val_of_forall fun z ↦
      hnd z (Opens.invariantCore_le Γ _ z.property)⟩
  rw [h0]
  exact hζ ⟨q, rfl⟩

/-- The equivariant symplectic neighbourhood theorem applied to the zero section of an open
neighbourhood `U` of the zero section, invariant under `Γ`, on which the minimal coupling form of
an invariant connection is nondegenerate, and to `i`. -/
private theorem exists_equivariant_diffeomorph_opens_of_smul_eq [J.Boundaryless] [CompactSpace Q]
    [Nonempty Q] [SecondCountableTopology Q] [T2Space M] [SecondCountableTopology M]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] (hθc : θ.IsClosed)
    (hQ : ∀ (g : Γ) (q : Q), g • q = q)
    (hi : hθ.HasSymplecticTangentImages I i) (hr : finrank ℝ V = finrank ℝ E + r)
    (hincl : ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, V)) ∞
      (fun v : TotalSpace (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) ↦
        (⟨v.proj, (v.snd : TangentSpace J (i v.proj))⟩ :
          TotalSpace V ((i : Q → M) *ᵖ (TangentSpace J)))))
    (cov : CovariantDerivative I (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {hΩ : ContMDiff I (I.prod 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] ℝ)
        (E := fun q ↦ i.symplecticNormalSpace hθ q hn →L[ℝ]
          i.symplecticNormalSpace hθ q hn →L[ℝ] ℝ)
        q (i.symplecticNormalSpaceFlat hθ q hn))}
    (hΦ : ∀ g : Γ, ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, Fin r → ℝ)) ∞
      fun v : TotalSpace (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun q ↦ i.symplecticNormalSpace hθ q hn) (g⁻¹ • v.proj)
          ((i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g v.proj).symm v.snd))
    (hinv : ∀ (g : Γ) {s : Π q : Q, i.symplecticNormalSpace hθ q hn} {y : Q},
      MDifferentiableAt I (I.prod 𝓘(ℝ, Fin r → ℝ)) (fun x ↦ TotalSpace.mk' (Fin r → ℝ)
        (E := fun q ↦ i.symplecticNormalSpace hθ q hn) x (s x)) (g⁻¹ • y) →
      cov (fun z ↦ i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g z (s (g⁻¹ • z))) y =
        (i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g y :
            i.symplecticNormalSpace hθ (g⁻¹ • y) hn →L[ℝ] i.symplecticNormalSpace hθ y hn) ∘L
          cov s (g⁻¹ • y) ∘L mfderiv I I (fun z : Q ↦ g⁻¹ • z) y)
    {U : Opens (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)} [MulAction Γ U]
    [ContMDiffSMul IΓ (I.prod 𝓘(ℝ, Fin r → ℝ)) ∞ Γ U]
    (hζU : ∀ q, zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q ∈ U)
    (hU : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : U → _)
      contMDiff_subtypeVal (cov.minimalCouplingForm
        (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn) hΩ
        (SmoothForm.mpullback i i.contMDiff θ))))
    (hUsmul : ∀ (a : Γ) (x : U), ((a • x : U) : TotalSpace (Fin r → ℝ)
        fun q ↦ i.symplecticNormalSpace hθ q hn) =
      TotalSpace.mk' (Fin r → ℝ) (E := fun q ↦ i.symplecticNormalSpace hθ q hn)
        (a⁻¹⁻¹ • (x : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn).proj)
        ((i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn a⁻¹
          (x : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn).proj).symm
          (x : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn).snd)) :
    ∃ (U₀ : Opens U) (U₁ : Opens M) (φ : U₀ ≃ₘ⟮I.prod 𝓘(ℝ, Fin r → ℝ), J⟯ U₁),
      (∀ q, ∃ h : (⟨_, hζU q⟩ : U) ∈ U₀, (φ ⟨_, h⟩ : M) = i q ∧
        ∀ ξ, mfderiv (I.prod 𝓘(ℝ, Fin r → ℝ)) J φ ⟨_, h⟩ ξ =
          mfderiv I J i q (TauCeti.Bundle.zeroSectionTangentEquiv (I := I)
              (V := fun q ↦ i.symplecticNormalSpace hθ q hn) q ξ).1 +
            ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I)
              (V := fun q ↦ i.symplecticNormalSpace hθ q hn) q ξ).2 : TangentSpace J (i q))) ∧
      (∀ (a : Γ) (x : U₀), ∃ h : a • (x : U) ∈ U₀, (φ ⟨a • (x : U), h⟩ : M) = a • (φ x : M)) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → M) contMDiff_subtypeVal θ) =
        SmoothForm.mpullback (Subtype.val : U₀ → U) contMDiff_subtypeVal
          (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
            (cov.minimalCouplingForm (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn) hΩ
              (SmoothForm.mpullback i i.contMDiff θ))) := by
  have hdim : finrank ℝ (Fin r → ℝ) = finrank ℝ (E × (Fin r → ℝ)) - finrank ℝ E := by
    simp [Module.finrank_prod]
  have hdim' : finrank ℝ (Fin r → ℝ) = finrank ℝ V - finrank ℝ E := by
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨U₀, U₁, φ, hφ, hφΓ, hpull⟩ :=
    exists_equivariant_diffeomorph_opens_mfderiv_eq_symplecticNormalExtension (hθ := hU)
      (hσ := hθ) IΓ ((cov.isClosed_minimalCouplingForm _ (hθc.mpullback _ _)).mpullback _ _) hθc
      (fun a ↦ by
        rw [SmoothForm.coe_mpullback]
        exact SmoothForm.mpullback_mpullback_subtype_val_of_comp_eq
          (A := fun v : TotalSpace (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) ↦
            TotalSpace.mk' (Fin r → ℝ) (E := fun q ↦ i.symplecticNormalSpace hθ q hn)
              (a⁻¹⁻¹ • v.proj)
              ((i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn a⁻¹ v.proj).symm v.snd))
          (funext (hUsmul a)) (mpullback_inv_smul_minimalCouplingForm hQ cov hΦ hinv a⁻¹))
      (fun a ↦ (SmoothForm.coe_mpullback _ _ θ).symm.trans (congrArg Subtype.val (hθΓ a)))
      (modelZeroSection hζU) (hasSymplecticTangentImages_modelZeroSection hi hζU hU)
      (smul_modelZeroSection hQ hUsmul) i hi (smul_apply_eq_self hf hQ) (Diffeomorph.refl I Q ∞)
      (mpullback_modelZeroSection hζU).symm hn
      (modelNormalMap hi hζU hU) (isInvertible_modelNormalMap hi hζU hU)
      (symplecticNormalForm_modelNormalMap hi hζU hU)
      (modelNormalMap_fixedNormalRepresentation hQ hi cov
        (fun g ↦ (hΦ g).mdifferentiable (by simp)) hinv hζU hU hUsmul _ _) hdim hdim'
      (contMDiff_modelNormalMap hi hζU hU hincl hdim hdim')
  refine ⟨U₀, U₁, φ, fun q ↦ ?_, hφΓ, hpull⟩
  obtain ⟨h, hφq, hdφ⟩ := modelZeroSection_apply hζU q ▸ hφ q
  exact ⟨h, hφq, fun ξ ↦
    (hdφ ξ).trans (symplecticNormalExtension_modelNormalMap_apply hi hζU hU q ξ)⟩

end Equivariant

/-- **The equivariant minimal coupling normal form along a submanifold of fixed points.** Let a
compact Lie group `Γ` act smoothly on a Hausdorff, second-countable boundaryless manifold `M`,
preserving a closed nondegenerate two-form `θ`, and let `i : Q → M` be an embedding of a compact
nonempty boundaryless manifold with symplectic tangent images, of codimension `r`, whose image is
fixed pointwise: `Γ` acts trivially on `Q` and `i` is equivariant. Then `Γ` acts on the symplectic
normal bundle `TQ^θ` by the differentials of its action on `M`
(`TauCeti.SmoothEmbedding.symplecticNormalAction`, acting on the total space through
`TauCeti.LinearBundleAction.totalSpaceMulAction`), and `TQ^θ` carries a smooth `Γ`-invariant
connection `∇` and a `Γ`-invariant open neighbourhood `U` of its zero section on which the minimal
coupling form `ω_∇` of `∇`, of the fibre forms `Ω = θ|TQ^θ` and of `σ = i^* θ` is symplectic, such
that a neighbourhood `U₀ ⊆ U` of the zero section is mapped onto a neighbourhood `U₁` of `i(Q)` by a
`Γ`-equivariant diffeomorphism `φ` with `φ^* θ = ω_∇`, sending the zero vector over `q` to `i q`,
with differential `ξ ↦ di_q (dπ ξ) + K ξ` there, for the canonical splitting `ξ ↦ (dπ ξ, K ξ)` of
`T_(0_q)(TQ^θ)` (`TauCeti.Bundle.zeroSectionTangentEquiv`). So near a compact symplectic
submanifold of fixed points, a symplectic action of a compact Lie group is equivariantly
symplectomorphic to the linear action on the symplectic normal bundle with an invariant minimal
coupling form. -/
theorem exists_equivariant_diffeomorph_opens_minimalCouplingForm
    {EΓ HΓ Γ : Type*} [NormedAddCommGroup EΓ] [NormedSpace ℝ EΓ] [TopologicalSpace HΓ]
    (IΓ : ModelWithCorners ℝ EΓ HΓ) [Group Γ] [TopologicalSpace Γ] [ChartedSpace HΓ Γ]
    [LieGroup IΓ ∞ Γ] [CompactSpace Γ] [T2Space Γ] [MulAction Γ Q] [MulAction Γ M]
    [ContMDiffSMul IΓ J ∞ Γ M] [I.Boundaryless] [J.Boundaryless] [CompactSpace Q] [Nonempty Q]
    [T2Space M] [SecondCountableTopology M] (hθc : θ.IsClosed)
    (hθΓ : ∀ g : Γ, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := IΓ) g) θ = θ)
    (i : SmoothEmbedding I J ∞ Q M) (hi : hθ.HasSymplecticTangentImages I i)
    (hQ : ∀ (g : Γ) (q : Q), g • q = q) (hf : ∀ (g : Γ) q, i (g • q) = g • i q)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hr : finrank ℝ V = finrank ℝ E + r) :
    haveI : T2Space Q := i.isEmbedding.t2Space
    letI := i.symplecticNormalFiberBundle hi hn (m := ∞) (by simp) (by simp) hr
    letI := i.symplecticNormalVectorBundle hi hn (m := ∞) (by simp) (by simp) hr
    haveI := i.symplecticNormalContMDiffVectorBundle hi hn (m := ∞) (by simp) (by simp) hr
    letI := (i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn).totalSpaceMulAction
    ∃ (cov : CovariantDerivative I (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)
      (_ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
      (U : Opens (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn))
      (hζU : ∀ q, zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q ∈ U),
      (∀ (g : Γ) {s : Π q : Q, i.symplecticNormalSpace hθ q hn} {y : Q},
        MDifferentiableAt I (I.prod 𝓘(ℝ, Fin r → ℝ)) (fun x ↦ TotalSpace.mk' (Fin r → ℝ)
          (E := fun q ↦ i.symplecticNormalSpace hθ q hn) x (s x)) (g⁻¹ • y) →
        cov (fun z ↦ i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g z (s (g⁻¹ • z))) y =
          (i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn g y :
              i.symplecticNormalSpace hθ (g⁻¹ • y) hn →L[ℝ] i.symplecticNormalSpace hθ y hn) ∘L
            cov s (g⁻¹ • y) ∘L mfderiv I I (fun z : Q ↦ g⁻¹ • z) y) ∧
      (∀ (g : Γ), ∀ v ∈ U, g • v ∈ U) ∧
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
        (∀ (g : Γ) (x : U₀), ∃ (h₁ : g • ((x : U) : TotalSpace (Fin r → ℝ)
            fun q ↦ i.symplecticNormalSpace hθ q hn) ∈ U) (h₂ : (⟨_, h₁⟩ : U) ∈ U₀),
          (φ ⟨⟨_, h₁⟩, h₂⟩ : M) = g • (φ x : M)) ∧
        SmoothForm.mpullback φ φ.contMDiff
            (SmoothForm.mpullback (Subtype.val : U₁ → M) contMDiff_subtypeVal θ) =
          SmoothForm.mpullback (Subtype.val : U₀ → U) contMDiff_subtypeVal
            (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
              (cov.minimalCouplingForm (fun q ↦ i.symplecticNormalSpaceFlat hθ q hn)
                (i.contMDiff_symplecticNormalSpaceFlat hi hn (by simp) (by simp) hr)
                (SmoothForm.mpullback i i.contMDiff θ))) := by
  -- Install the action on `TQ^θ` and an invariant connection, restrict to the invariant core `Uc`
  -- of a neighbourhood where the model form is nondegenerate, and apply the equivariant symplectic
  -- neighbourhood theorem to the zero section of `Uc` and `i`.
  have : T2Space Q := i.isEmbedding.t2Space
  have : SecondCountableTopology Q := i.isEmbedding.secondCountableTopology
  let := i.symplecticNormalFiberBundle hi hn (m := ∞) (by simp) (by simp) hr
  let := i.symplecticNormalVectorBundle hi hn (m := ∞) (by simp) (by simp) hr
  have := i.symplecticNormalContMDiffVectorBundle hi hn (m := ∞) (by simp) (by simp) hr
  set Φ := i.symplecticNormalAction IΓ (Fin r → ℝ) hθ hf hθΓ hn
  let := Φ.totalSpaceMulAction
  have hΦc := i.contMDiff_symplecticNormalAction_symm (IΓ := IΓ) hi hf hθΓ hn (m := ∞) le_rfl
    le_rfl hr
  have hΦ (g : Γ) := hΦc.comp (contMDiff_const (c := g).prodMk contMDiff_id)
  have : ContMDiffSMul IΓ (I.prod 𝓘(ℝ, Fin r → ℝ)) ∞ Γ
      (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn) :=
    Φ.contMDiffSMul_totalSpaceMulAction hΦc
  have : ContinuousSMul Γ (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn) :=
    ContMDiffSMul.continuousSMul (I := IΓ) (I' := I.prod 𝓘(ℝ, Fin r → ℝ)) ∞
  have : IsTopologicalGroup Γ := topologicalGroup_of_lieGroup IΓ ∞
  have hΩ := i.contMDiff_symplecticNormalSpaceFlat hi hn (m := ∞) (by simp) (by simp) hr
  obtain ⟨cov, hcov, hinv⟩ :=
    i.exists_contMDiffCovariantDerivative_symplecticNormalAction (IΓ := IΓ) hi hf hθΓ hn hr
  -- An invariant open neighbourhood of the zero section on which the model form is symplectic.
  obtain ⟨U', hζ, hU⟩ :=
    exists_isNondegenerate_invariantCore hi (smul_zeroSection_eq_self hQ) cov hΩ
  set Uc := U'.invariantCore Γ
  -- On `Uc` the action of `a` is the restriction of the action on the total space, which is that
  -- of `(a⁻¹)⁻¹` through the inverse fibre maps.
  have hUsmul (a : Γ) (x : Uc) : ((a • x : Uc) : TotalSpace (Fin r → ℝ)
        fun q ↦ i.symplecticNormalSpace hθ q hn) =
      TotalSpace.mk' (Fin r → ℝ) (E := fun q ↦ i.symplecticNormalSpace hθ q hn)
        (a⁻¹⁻¹ • (x : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn).proj)
        ((Φ a⁻¹ (x : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn).proj).symm
          (x : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn).snd) :=
    (Opens.coe_smul_invariantCore _ a x).trans (Φ.totalSpaceMulAction_smul_def a x)
  obtain ⟨U₀, U₁, φ, hφ, hφΓ, hpull⟩ := exists_equivariant_diffeomorph_opens_of_smul_eq hθc hQ hi
    hr (i.contMDiff_symplecticNormalSpace_inclusion hi hn (m := ∞) _ _ hr) cov hΦ hinv hζ hU
    hUsmul
  refine ⟨cov, hcov, Uc, hζ, hinv, fun g _ hv ↦ Opens.smul_mem_invariantCore hv g,
    ⟨(cov.isClosed_minimalCouplingForm _ (hθc.mpullback _ _)).mpullback _ _, hU⟩, U₀, U₁, φ, hφ,
    fun g x ↦ ?_, hpull⟩
  -- The action on `Uc` is the restriction of the action on the total space.
  obtain ⟨h, hφx⟩ := hφΓ g x
  have he : (⟨_, Opens.smul_mem_invariantCore (x : Uc).property g⟩ : Uc) = g • (x : Uc) :=
    Subtype.ext (Opens.coe_smul_invariantCore _ g _).symm
  exact ⟨_, he ▸ h, (congrArg (fun y : U₀ ↦ (φ y : M)) (Subtype.ext he)).trans hφx⟩

end TauCeti.SmoothEmbedding
