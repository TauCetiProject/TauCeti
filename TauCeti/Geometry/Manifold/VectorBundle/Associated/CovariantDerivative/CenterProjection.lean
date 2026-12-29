/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Center
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Harmonic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint.Parallel

/-!
# The central part of forms with values in the adjoint bundle

Let `P → M` be a principal bundle whose structure group `K` is a compact Lie group with Lie algebra
`𝔨 = 𝔷 ⊕ 𝔨_ss`, `𝔨_ss = [𝔨, 𝔨]`, and let `p_𝔷` be the projection onto the centre. It commutes with
the adjoint action, so it is a bundle endomorphism of `ad(P)`
(`TauCeti.AdjointBundle.centerProjection`). The central part `η ↦ p_𝔷 ∘ η` of tensorial forms
(`TauCeti.PrincipalBundle.adCenterProjection`) is the composition of the corresponding
`ad(P)`-valued forms on the base with this endomorphism.

An equivariant linear map of the fibres is parallel for the connections induced by a connection form
`Θ` (`TauCeti.AssociatedBundle.hom_continuousLinearMap_eq_zero`). Hence `p_𝔷` commutes with the
formal adjoint `d_Θ^*`, as it does with `d_Θ`, and it preserves the harmonic one-forms: the space
`ℋ¹_Θ` is the direct sum of its central and of its `𝔨_ss`-valued part.

* **The central part of a deformation is harmonic.** If `Θ + η` is in Coulomb gauge relative to `Θ`
  and has the curvature of `Θ`, then `p_𝔷 η` is harmonic, although `η` need not be: the quadratic
  term `½ [η ∧ η]` of the curvature has no central part. So the central deformations satisfy a
  linear equation, and adding a central harmonic one-form to `η` changes neither condition.
* **The Hodge isomorphism.** Over a compact base and for central curvature, the isomorphism
  `ℋ¹_Θ ≃ H¹_Θ` maps the harmonic one-forms without central part onto the summand `H¹_Θ(𝔨_ss, P)`
  (`TauCeti.PrincipalBundle.adDerivedCohomologyOne`).

## Main definitions

* `TauCeti.Lie.AdjointModule.centerProjection`: `p_𝔷` as a map of the adjoint module.
* `TauCeti.AdjointBundle.centerProjection`: the central projection of `ad(P)`.

## Main results

* `TauCeti.AssociatedBundle.hom_continuousLinearMap_eq_zero`: equivariant linear maps are parallel.
* `TauCeti.AssociatedBundle.smoothFormalAdjoint_adCenterProjection_apply`:
  `d_Θ^* (p_𝔷 η) = p_𝔷 (d_Θ^* η)`.
* `TauCeti.AssociatedBundle.adCenterProjection_mem_adHarmonicOneForms`: the central part of a
  harmonic one-form is harmonic.
* `adCenterProjection_mem_adHarmonicOneForms_of_gaugeCurvature_add_eq`, in the namespace
  `TauCeti.AssociatedBundle`: the central part of a deformation with fixed curvature is harmonic.
* `smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_add_eq_iff`, in the same namespace: the
  central harmonic directions split off.
* `TauCeti.AssociatedBundle.adHarmonicOneFormsEquiv_mem_adDerivedCohomologyOne_iff`,
  `TauCeti.AssociatedBundle.finrank_adHarmonicOneForms_inf_ker_adCenterProjection`: the harmonic
  one-forms without central part represent `H¹_Θ(𝔨_ss, P)`, and have its dimension.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§4–6.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §§1–2.
-/

public section

noncomputable section

open Bundle Module TauCeti
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace AssociatedBundle

variable {B G F₁ F₂ : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [DistribMulAction G F₁] [SMulCommClass G ℝ F₁] [ContinuousSMul G F₁]
  [ContMDiffSMul IG 𝓘(ℝ, F₁) 1 G F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  [DistribMulAction G F₂] [SMulCommClass G ℝ F₂] [ContinuousSMul G F₂]
  [ContMDiffSMul IG 𝓘(ℝ, F₂) 1 G F₂]

/-- **Equivariant linear maps are parallel.** Let `L : F₁ → F₂` be an equivariant continuous linear
map of representations of `G`. The induced homomorphism `P ×_G F₁ → P ×_G F₂` of associated bundles
is parallel for the connections induced by a one-form `A` on the total space of `P`. -/
@[simp]
theorem hom_continuousLinearMap_eq_zero
    [ContMDiffVectorBundle 1 F₁ (AssociatedBundle G P F₁) IB]
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (L : F₁ →L[ℝ] F₂) (hL : ∀ (g : G) v, L (g • v) = g • L v) (x : B) :
    (covariantDerivative (F := F₁) A).hom (covariantDerivative (F := F₂) A)
      (fun y ↦ continuousLinearMap (P := P) L hL y) x = 0 := by
  ext v w
  rw [CovariantDerivative.hom_apply_eq_extend _ _
    ((contMDiff_continuousLinearMap (n := 1) L hL).mdifferentiableAt one_ne_zero)]
  simpa [sub_eq_zero] using covariantDerivative_continuousLinearMap A L hL
    (FiberBundle.mdifferentiableAt_extend IB F₁ w) v

end AssociatedBundle

/-! ### The central projection of the adjoint bundle -/

section CenterProjection

variable {M : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace M] [ChartedSpace HB M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [CompactSpace G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]

variable (IG G) in
/-- The projection `p_𝔷` onto the centre of the Lie algebra of a compact Lie group along the derived
algebra (`TauCeti.Lie.centerProjection`), as a map of the adjoint module. -/
def Lie.AdjointModule.centerProjection : AdjointModule IG G →L[ℝ] AdjointModule IG G :=
  (AdjointModule.of (I := IG) (G := G)).toContinuousLinearMap ∘L Lie.centerProjection IG G ∘L
    (AdjointModule.of (I := IG) (G := G)).symm.toContinuousLinearMap

@[simp]
theorem Lie.AdjointModule.centerProjection_of (X : GroupLieAlgebra IG G) :
    AdjointModule.centerProjection IG G (AdjointModule.of X) =
      AdjointModule.of (Lie.centerProjection IG G X) := by
  simp [AdjointModule.centerProjection]

/-- The projection onto the centre commutes with the adjoint action. -/
theorem Lie.AdjointModule.centerProjection_smul (g : G) (X : AdjointModule IG G) :
    AdjointModule.centerProjection IG G (g • X) = g • AdjointModule.centerProjection IG G X := by
  obtain ⟨X, rfl⟩ := AdjointModule.of.surjective X
  rw [AdjointModule.smul_of, AdjointModule.centerProjection_of, AdjointModule.centerProjection_of,
    AdjointModule.smul_of, Lie.centerProjection_adjointContinuousLinearMap]

namespace AdjointBundle

open AssociatedBundle

variable (IG G P) in
/-- The **central projection of the adjoint bundle** `ad(P) = P ×_G 𝔤` of a principal bundle with
compact structure group: the bundle map `[p, X] ↦ [p, p_𝔷 X]`
(`TauCeti.AdjointBundle.centerProjection_mk`), whose image is the flat bundle `P ×_G 𝔷`. -/
def centerProjection (x : M) : AdjointBundle IG G P x →L[ℝ] AdjointBundle IG G P x :=
  continuousLinearMap (AdjointModule.centerProjection IG G) AdjointModule.centerProjection_smul x

@[simp]
theorem centerProjection_mk {x : M} (p : P x) (X : AdjointModule IG G) :
    centerProjection IG G P x (mk G p X) = mk G p (AdjointModule.centerProjection IG G X) :=
  continuousLinearMap_mk _ _ p X

variable (IB IG G P) in
/-- Composition with the central projection of the adjoint bundle is a smooth endomorphism of the
bundle `Hom(TM, ad(P))`. -/
theorem contMDiff_postcomp_centerProjection [FiniteDimensional ℝ EB] [IsManifold IB ∞ M] :
    ContMDiff IB (IB.prod 𝓘(ℝ, (EB →L[ℝ] AdjointModule IG G) →L[ℝ] EB →L[ℝ] AdjointModule IG G)) ∞
      (fun x : M ↦ TotalSpace.mk' ((EB →L[ℝ] AdjointModule IG G) →L[ℝ] EB →L[ℝ] AdjointModule IG G)
        (E := fun x : M ↦ (TangentSpace IB x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
          TangentSpace IB x →L[ℝ] AdjointBundle IG G P x) x
        ((centerProjection IG G P x).postcomp (TangentSpace IB x))) :=
  (contMDiff_hom_bundle_iff _).2 <| contMDiff_clm_bundle_postcomp (centerProjection IG G P) <|
    (contMDiff_hom_bundle_iff _).1 (contMDiff_continuousLinearMap _ _)

end AdjointBundle

namespace AssociatedBundle

open PrincipalBundle ManifoldTotalSpace SmoothBundleForm

variable [IsManifold IB ∞ M] [ContMDiffFiberBundle ∞ G P IB IG]

/-- **The central part of a one-form on the base**: the section of `Hom(TM, ad(P))` of the central
part `p_𝔷 ∘ η` is the composition of that of `η` with the central projection of `ad(P)`. -/
@[simp]
theorem adTensorialOneFormsEquivSection_adCenterProjection_apply
    (η : adTensorialForms G P IB IG 1) (x : M) :
    adTensorialOneFormsEquivSection (adCenterProjection G P IB IG 1 η) x =
      (AdjointBundle.centerProjection IG G P x).comp (adTensorialOneFormsEquivSection η x) := by
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P x
  ext w
  -- Lift the tangent vector to the point `p` of the fibre.
  obtain ⟨v, rfl⟩ := isRegularPoint_iff.1 (ManifoldTotalSpace.isRegularPoint_proj IB IG
    (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩)) w
  refine (adTensorialOneFormsEquivSection_apply_mfderiv _ p v).trans (.trans ?_
    (congrArg (AdjointBundle.centerProjection IG G P x)
      (adTensorialOneFormsEquivSection_apply_mfderiv η p v)).symm)
  rw [AdjointBundle.centerProjection_mk]
  exact congrArg (mk G p) ((congrArg AdjointModule.of (adCenterProjection_val_apply η _ _)).trans
    (AdjointModule.centerProjection_of _).symm)

section Harmonic

variable [FiniteDimensional ℝ EB] [T2Space M]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
  (covT : _root_.CovariantDerivative IB EB (TangentSpace IB : M → Type _))
  [covT.ContMDiffCovariantDerivative ∞]

/-- **The central part commutes with the formal adjoint**: `d_Θ^* (p_𝔷 η) = p_𝔷 (d_Θ^* η)`, since
the central projection of `ad(P)` is parallel. -/
theorem smoothFormalAdjoint_adCenterProjection_apply (η : adTensorialForms G P IB IG 1) (x : M) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
        (adTensorialOneFormsEquivSection (adCenterProjection G P IB IG 1 η)) x =
      AdjointBundle.centerProjection IG G P x
        ((covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
          (adTensorialOneFormsEquivSection η) x) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [CovariantDerivative.smoothFormalAdjoint_apply, CovariantDerivative.smoothFormalAdjoint_apply]
  refine Eq.trans (congrArg (fun α ↦ CovariantDerivative.formalAdjoint _ covT α x) ?_)
    (CovariantDerivative.formalAdjoint_comp_of_hom_eq_zero _ _ covT
      ((contMDiff_continuousLinearMap (n := ⊤) _ _).mdifferentiableAt (by simp))
      (hom_continuousLinearMap_eq_zero Θ _ AdjointModule.centerProjection_smul x)
      (adTensorialOneFormsEquivSection η).mdifferentiableAt)
  exact funext (adTensorialOneFormsEquivSection_adCenterProjection_apply η)

/-- The central part of a one-form in Coulomb gauge is in Coulomb gauge. -/
theorem smoothFormalAdjoint_adCenterProjection_eq_zero {η : adTensorialForms G P IB IG 1}
    (hη : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
        (adTensorialOneFormsEquivSection η) = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
      (adTensorialOneFormsEquivSection (adCenterProjection G P IB IG 1 η)) = 0 :=
  ContMDiffSection.ext fun x ↦ by
    rw [smoothFormalAdjoint_adCenterProjection_apply hΘ, hη, ContMDiffSection.coe_zero,
      Pi.zero_apply, map_zero]

variable [IB.Boundaryless] [IG.Boundaryless]

/-- **The central part of a harmonic one-form is harmonic.** -/
theorem adCenterProjection_mem_adHarmonicOneForms {η : adTensorialForms G P IB IG 1}
    (hη : η ∈ adHarmonicOneForms hΘ covT) :
    adCenterProjection G P IB IG 1 η ∈ adHarmonicOneForms hΘ covT := by
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  rw [mem_adHarmonicOneForms_iff hΘ covT hβ] at hη ⊢
  exact ⟨smoothFormalAdjoint_adCenterProjection_eq_zero hΘ covT hη.1, by
    rw [← adCenterProjection_adCovariantExtDeriv, hη.2, map_zero]⟩

variable {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

include hβ in
/-- **The central part of a deformation with fixed curvature is harmonic.** If `Θ + η` is in Coulomb
gauge relative to `Θ` and has the curvature of `Θ`, then the central part `p_𝔷 η` is a harmonic
one-form: the quadratic term `½ [η ∧ η]` of the curvature has no central part. -/
theorem adCenterProjection_mem_adHarmonicOneForms_of_gaugeCurvature_add_eq
    {η : adTensorialForms G P IB IG 1}
    (hη : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
        (adTensorialOneFormsEquivSection η) = 0)
    (hF : gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ) :
    adCenterProjection G P IB IG 1 η ∈ adHarmonicOneForms hΘ covT := by
  refine (mem_adHarmonicOneForms_iff hΘ covT hβ).2
    ⟨smoothFormalAdjoint_adCenterProjection_eq_zero hΘ covT hη, ?_⟩
  have h := adCenterProjection_adCurvature_add hβ hΘ η
  rwa [show adCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) =
    adCurvature hβ hΘ from Subtype.ext (by rw [coe_adCurvature, coe_adCurvature, hF]),
    left_eq_add] at h

include hβ in
/-- **The central directions split off.** Let `ζ` be a harmonic one-form with central values. Then
`Θ + η + ζ` is in Coulomb gauge relative to `Θ` with the curvature of `Θ` if and only if `Θ + η`
is. -/
theorem smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_add_eq_iff
    {ζ : adTensorialForms G P IB IG 1} (hζ : ζ ∈ adHarmonicOneForms hΘ covT)
    (hζ' : adCenterProjection G P IB IG 1 ζ = ζ) (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
          (adTensorialOneFormsEquivSection (η + ζ)) = 0 ∧
        gaugeCurvature β (Θ + ((η + ζ : adTensorialForms G P IB IG 1) : SmoothForm _ _ EG 1)) =
          gaugeCurvature β Θ ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
          (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨hζ₁, hζ₂⟩ := (mem_adHarmonicOneForms_iff hΘ covT hβ).1 hζ
  have hΘη := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
  have h := congrArg Subtype.val (adCurvature_add_of_adCenterProjection_eq_self hβ hΘη hζ')
  rw [← hζ', adCovariantExtDeriv_adCenterProjection_eq hβ hΘη hΘ, hζ', hζ₂, add_zero,
    coe_adCurvature, coe_adCurvature] at h
  -- The forms in Coulomb gauge are the kernel of a linear map, which contains `ζ`.
  exact and_congr ((LinearMap.ker ((covariantDerivative (F := AdjointModule IG G)
      Θ).smoothFormalAdjoint covT ∘ₗ adTensorialOneFormsEquivSection.toLinearMap)).add_mem_iff_left
        hζ₁) (by rw [Submodule.coe_add, ← add_assoc, h])

end Harmonic

end AssociatedBundle

end CenterProjection

namespace AssociatedBundle

open PrincipalBundle SmoothBundleForm

section Hodge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [CompactSpace G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **The Hodge isomorphism respects the splitting of `H¹_Θ`**: the class of a harmonic one-form
lies in the summand `H¹_Θ(𝔨_ss, P)` of the derived algebra if and only if the form has no central
part. -/
theorem adHarmonicOneFormsEquiv_mem_adDerivedCohomologyOne_iff
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (η : adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)) :
    adHarmonicOneFormsEquiv hβ hΘ hF η ∈ adDerivedCohomologyOne hβ hΘ ↔
      adCenterProjection G P I₀ IG 1 η = 0 := by
  rw [adHarmonicOneFormsEquiv_apply, adCohomologyOne.mk_mem_adDerivedCohomologyOne_iff]
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ?_, fun h ↦ ⟨0, by rw [map_zero, map_zero, h]⟩⟩
  -- The central part is harmonic, and it is exact, so its class is zero.
  have h := (adHarmonicOneFormsEquiv hβ hΘ hF).map_eq_zero_iff (x :=
    ⟨_, adCenterProjection_mem_adHarmonicOneForms hΘ _ η.property⟩)
  exact congrArg Subtype.val (h.1 <| (adHarmonicOneFormsEquiv_apply hβ hΘ hF _).trans <|
    (adCohomologyOne.mk_eq_zero_iff hβ hΘ _).2 ⟨_, hξ⟩)

/-- **The dimension of the harmonic one-forms without central part** is that of the summand
`H¹_Θ(𝔨_ss, P)` of `H¹_Θ`. -/
theorem finrank_adHarmonicOneForms_inf_ker_adCenterProjection
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) :
    finrank ℝ (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ⊓
        LinearMap.ker (adCenterProjection G P I₀ IG 1) :) =
      finrank ℝ (adDerivedCohomologyOne hβ hΘ) := by
  have h : ((adDerivedCohomologyOne hβ hΘ).comap
      (adHarmonicOneFormsEquiv hβ hΘ hF).toLinearMap).map (Submodule.subtype _) =
      adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ⊓
        LinearMap.ker (adCenterProjection G P I₀ IG 1) := by
    ext η
    simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      adHarmonicOneFormsEquiv_mem_adDerivedCohomologyOne_iff, Submodule.mem_inf, LinearMap.mem_ker]
    exact ⟨fun ⟨ζ, hζ, h⟩ ↦ h ▸ ⟨ζ.property, hζ⟩, fun h ↦ ⟨⟨η, h.1⟩, h.2, rfl⟩⟩
  rw [← h]
  exact (Submodule.equivSubtypeMap _ _).finrank_eq.symm.trans
    ((adHarmonicOneFormsEquiv hβ hΘ hF).ofSubmodule' _).finrank_eq

end Hodge

end AssociatedBundle

end TauCeti
