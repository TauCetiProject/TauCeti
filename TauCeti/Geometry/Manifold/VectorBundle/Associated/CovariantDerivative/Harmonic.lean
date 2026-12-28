/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.FormalAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.BesselPotential
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric

/-!
# Harmonic one-forms with values in the adjoint bundle

Let `Θ` be a connection form with central curvature on a principal `G`-bundle `P` over a compact
Riemannian manifold `M`, with an `Ad`-invariant inner product on the Lie algebra of `G`. The
harmonic `ad(P)`-valued one-forms, the `η` with `d_Θ^* η = 0` and `d_Θ η = 0`, represent the first
cohomology `H¹_Θ(M; ad P)` of the deformation complex of `Θ`: every class contains exactly one
harmonic one-form.

This is the splitting `Γ(T*M ⊗ ad P) = d_Θ Γ(ad P) ⊕ ker d_Θ^*`
(`CovariantDerivative.IsMetricCompatible.isCompl_range_ker_smoothCovariantDerivative`), read on
tensorial one-forms and restricted to the closed ones, which contain the exact ones as the curvature
is central. There the second summand consists of the harmonic one-forms, and a complement of the
exact one-forms is isomorphic to the quotient (`Submodule.quotientEquivOfIsCompl`).

## Main definitions

* `TauCeti.AssociatedBundle.adHarmonicOneFormsEquiv`: the linear equivalence of the harmonic
  one-forms with `H¹_Θ(M; ad P)`.

## Main results

* `TauCeti.AssociatedBundle.smoothExteriorCovDeriv_adTensorialOneFormsEquivSection_eq_zero_iff`:
  the section of a tensorial one-form `b` is closed exactly when `d_Θ b = 0`.
* `TauCeti.AssociatedBundle.adHarmonicOneFormsEquiv_apply`: it sends a harmonic one-form to the
  class of its tensorial one-form.
* `TauCeti.AssociatedBundle.finrank_harmonicOneForms_eq_finrank_adCohomologyOne`: the harmonic
  one-forms have the dimension of `H¹_Θ(M; ad P)`.
-/

public section

noncomputable section

open Bundle Module TauCeti
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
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

/- Tensorial one-forms as smooth `ad(P)`-valued one-forms on the base, as a linear map. -/
local notation "e₁" =>
  LinearEquiv.toLinearMap (adTensorialOneFormsEquivSection (G := G) (P := P) (IB := I₀) (IG := IG))

omit [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
  [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x)]
  [IsIsometricSMul G (AdjointModule IG G)] in
/-- The section of a tensorial one-form `b` is closed for the connection which `Θ` induces on
`ad(P)` exactly when `d_Θ b = 0`. -/
theorem smoothExteriorCovDeriv_adTensorialOneFormsEquivSection_eq_zero_iff
    (b : adTensorialForms G P I₀ IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothExteriorCovDeriv
        (adTensorialOneFormsEquivSection b) = 0 ↔ adCovariantExtDeriv hβ hΘ b = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [smoothExteriorCovDeriv_adTensorialOneFormsEquivSection hβ hΘ,
    ← toContMDiffSectionEquiv_apply]
  exact (LinearEquiv.map_eq_zero_iff _).trans (LinearEquiv.map_eq_zero_iff _)

omit [CompactSpace M] [IsIsometricSMul G (AdjointModule IG G)] in
/-- A tensorial one-form whose section is harmonic is closed. -/
private theorem comap_harmonicOneForms_le_ker_adCovariantExtDeriv :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
        (leviCivitaConnection I₀ M)).comap
        e₁ ≤
      LinearMap.ker (adCovariantExtDeriv hβ hΘ) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  exact fun b hb ↦ LinearMap.mem_ker.2 <|
    (smoothExteriorCovDeriv_adTensorialOneFormsEquivSection_eq_zero_iff hβ hΘ b).1
      (CovariantDerivative.mem_harmonicOneForms.1 hb).2

/-- Inside the closed tensorial one-forms, those with harmonic section are a complement of the exact
ones. -/
private theorem isCompl_comap_range_adCovariantDeriv_comap_harmonicOneForms
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    IsCompl ((LinearMap.range (adCovariantDeriv hβ hΘ)).comap
        (LinearMap.ker (adCovariantExtDeriv hβ hΘ)).subtype)
      ((((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
        (leviCivitaConnection I₀ M)).comap
        e₁).comap
        (LinearMap.ker (adCovariantExtDeriv hβ hΘ)).subtype) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  -- The splitting of smooth one-forms, read on tensorial one-forms.
  have hsplit := (Submodule.orderIsoMapComap adTensorialOneFormsEquivSection).symm.isCompl
    (isMetricCompatible_covariantDerivative (F := AdjointModule IG G)
      hΘ).isCompl_range_ker_smoothCovariantDerivative
  simp only [Submodule.orderIsoMapComap_symm_apply] at hsplit
  have hrange : (LinearMap.range (covariantDerivative (F := AdjointModule IG G)
      Θ).smoothCovariantDerivative).comap
        e₁ =
      LinearMap.range (adCovariantDeriv hβ hΘ) := by
    ext b
    rw [Submodule.mem_comap, LinearMap.mem_range, LinearMap.mem_range,
      adTensorialZeroFormsEquivSection.surjective.exists]
    simp only [smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ,
      LinearEquiv.coe_toLinearMap, EmbeddingLike.apply_eq_iff_eq]
  have hker : ((LinearMap.ker ((covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
      (leviCivitaConnection I₀ M))).comap
        e₁).comap
        (LinearMap.ker (adCovariantExtDeriv hβ hΘ)).subtype =
      (((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
        (leviCivitaConnection I₀ M)).comap
        e₁).comap
        (LinearMap.ker (adCovariantExtDeriv hβ hΘ)).subtype := by
    ext ⟨b, hb⟩
    simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_ker,
      CovariantDerivative.mem_harmonicOneForms, LinearEquiv.coe_toLinearMap,
      (smoothExteriorCovDeriv_adTensorialOneFormsEquivSection_eq_zero_iff hβ hΘ b).2
        (LinearMap.mem_ker.1 hb), and_true]
  rw [← hrange, ← hker]
  exact Submodule.isCompl_comap_subtype_of_isCompl_of_le hsplit
    (hrange ▸ range_adCovariantDeriv_le_ker_adCovariantExtDeriv hβ hΘ hF)

/-- **The harmonic one-forms represent `H¹_Θ`.** Over a compact Riemannian manifold, at a connection
form `Θ` with central curvature, sending a harmonic `ad(P)`-valued one-form to the class of its
tensorial one-form is a linear equivalence onto the first cohomology `H¹_Θ(M; ad P)` of the
deformation complex: every class contains exactly one harmonic one-form. -/
def adHarmonicOneFormsEquiv (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
        (leviCivitaConnection I₀ M) ≃ₗ[ℝ] adCohomologyOne hβ hΘ :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  (adTensorialOneFormsEquivSection.ofSubmodules _ _ (Submodule.map_comap_eq_of_surjective
      adTensorialOneFormsEquivSection.surjective _)).symm.trans
    ((Submodule.comapSubtypeEquivOfLe
        (comap_harmonicOneForms_le_ker_adCovariantExtDeriv hβ hΘ)).symm.trans
      (Submodule.quotientEquivOfIsCompl _ _
        (isCompl_comap_range_adCovariantDeriv_comap_harmonicOneForms hβ hΘ hF)).symm)

/-- `TauCeti.AssociatedBundle.adHarmonicOneFormsEquiv` sends the harmonic section of a closed
tensorial one-form `b` to the class of `b`. -/
theorem adHarmonicOneFormsEquiv_apply (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (b : LinearMap.ker (adCovariantExtDeriv hβ hΘ))
    (hb : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      adTensorialOneFormsEquivSection (b : adTensorialForms G P I₀ IG 1) ∈
        (covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
          (leviCivitaConnection I₀ M)) :
    adHarmonicOneFormsEquiv hβ hΘ hF ⟨_, hb⟩ = adCohomologyOne.mk hβ hΘ b := by
  rw [adCohomologyOne.mk_apply]
  -- Only the representative `e.symm (e b)` of the class differs from `b`.
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (adTensorialOneFormsEquivSection.symm_apply_apply (b : adTensorialForms G P I₀ IG 1)))

/-- **The space of harmonic one-forms has the dimension of `H¹_Θ`**: over a compact Riemannian
manifold, the harmonic one-forms of a connection form `Θ` with central curvature have the dimension
of the first cohomology `H¹_Θ(M; ad P)` of its deformation complex. -/
theorem finrank_harmonicOneForms_eq_finrank_adCohomologyOne
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    finrank ℝ ((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
        (leviCivitaConnection I₀ M)) = finrank ℝ (adCohomologyOne hβ hΘ) :=
  (adHarmonicOneFormsEquiv hβ hΘ hF).finrank_eq

end TauCeti.AssociatedBundle
