/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.OneFormHodgeStar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.OneFormHodgeStar
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection

/-!
# The Hodge star of tensorial one-forms and the covariant derivative

Let `P` be a principal `G`-bundle over an oriented Riemannian surface and `Θ` a connection form on
`P`. The Hodge star of tensorial one-forms (`TauCeti.PrincipalBundle.adOneFormHodgeStar`) exchanges
the Coulomb condition `d_Θ^* b = 0` with the condition `d_Θ (★ b) = 0`, and it sends a coexact
one-form `d_Θ^* ζ` to an exact one `d_Θ ξ`. These are the identities
`d_∇ (★ α) = -(∇* α) vol` and `★ d_∇* (ξ vol) = ∇ ξ` for the connection `∇` which `Θ` induces on the
adjoint bundle, read on tensorial forms.

## Main results

* `TauCeti.PrincipalBundle.adCovariantExtDeriv_adOneFormHodgeStar_eq_zero_iff`: `d_Θ (★ b) = 0` if
  and only if `d_Θ^* b = 0`.
* `exists_adCovariantDeriv_eq_adOneFormHodgeStar_of_eq_smoothExteriorCodifferential`,
  in the namespace `TauCeti.PrincipalBundle`: `★ d_Θ^* ζ` is exact.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §4 (the star operator on connections).
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.PrincipalBundle

open AssociatedBundle SmoothBundleForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
  (o : Manifold.Orientation IB M (Fin 2))
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)

/-- **The Hodge star exchanges the Coulomb condition with closedness**: `d_Θ (★ b) = 0` if and only
if `d_Θ^* b = 0`, for a tensorial one-form `b` over an oriented Riemannian surface. -/
theorem adCovariantExtDeriv_adOneFormHodgeStar_eq_zero_iff {b : adTensorialForms G P IB IG 1} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    adCovariantExtDeriv hβ hΘ (adOneFormHodgeStar o b) = 0 ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
        (leviCivitaConnection IB M) (adTensorialOneFormsEquivSection b) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [← CovariantDerivative.smoothExteriorCovDeriv_oneFormHodgeStar_eq_zero_iff o,
    ← adTensorialOneFormsEquivSection_adOneFormHodgeStar,
    smoothExteriorCovDeriv_adTensorialOneFormsEquivSection_eq_zero_iff hβ hΘ]

omit [IB.Boundaryless] in
/-- **The Hodge star of a coexact one-form is exact**: `★ d_Θ^* ζ = d_Θ ξ` for some section `ξ` of
the adjoint bundle. -/
theorem exists_adCovariantDeriv_eq_adOneFormHodgeStar_of_eq_smoothExteriorCodifferential
    {r : adTensorialForms G P IB IG 1}
    {ζ : Cₛ^∞⟮IB; EB [⋀^Fin 2]→L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace IB x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x⟯}
    (hr : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      adTensorialOneFormsEquivSection r = (covariantDerivative (F := AdjointModule IG G)
        Θ).smoothExteriorCodifferential (leviCivitaConnection IB M) ζ) :
    ∃ ξ, adCovariantDeriv hβ hΘ ξ = adOneFormHodgeStar o r := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨σ, hσ⟩ := o.exists_eq_riemannianVolumeForm_smul ζ
  obtain ⟨ξ, rfl⟩ := (adTensorialZeroFormsEquivSection (P := P)).surjective σ
  refine ⟨ξ, (adTensorialOneFormsEquivSection (P := P)).injective ?_⟩
  rw [adTensorialOneFormsEquivSection_adOneFormHodgeStar, hr,
    CovariantDerivative.oneFormHodgeStar_smoothExteriorCodifferential_eq o _
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection IB) hσ,
    smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ]

end TauCeti.PrincipalBundle
