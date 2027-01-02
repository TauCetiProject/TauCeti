/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Harmonic
public import TauCeti.Geometry.Symplectic.AtiyahBott.CoulombSlice
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.CenterProjection
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric

/-!
# The Atiyah–Bott form on harmonic one-forms

Let `P` be a principal `G`-bundle over a closed oriented Riemannian surface `Σ`, with an
`Ad`-invariant inner product on the Lie algebra, and `Θ` a connection form on `P`. If `κ` is a
nondegenerate symmetric invariant bilinear form on the Lie algebra, then the Atiyah–Bott form
`Ω(a, b) = ∫_Σ κ(a ∧ b)` is nondegenerate on the space of harmonic `ad(P)`-valued one-forms.
Indeed, by the Hodge decomposition every one-form is the sum of a harmonic, an exact and a coexact
one, and a harmonic form is `Ω`-orthogonal to the last two
(`TauCeti.PrincipalBundle.atiyahBottForm_adCovariantDeriv_eq_zero_of_mem_ker`,
`TauCeti.PrincipalBundle.atiyahBottForm_eq_zero_of_eq_smoothExteriorCodifferential`). No assumption
on the curvature of `Θ` is needed. If the curvature of `Θ` is central, the isomorphism
`ℋ¹_Θ ≃ H¹_Θ(Σ; ad P)` of Hodge theory identifies `Ω` on harmonic one-forms with the pairing
`([a], [b]) ↦ ∫_Σ κ(a ∧ b)` on `H¹_Θ` given by the cup product, `κ` and integration.

If the structure group is compact with Lie algebra `𝔨 = 𝔷 ⊕ 𝔨_ss`, then `Ω` is block diagonal for
this splitting, so it is also nondegenerate on the harmonic one-forms with values in `𝔨_ss`.

## Main results

* `TauCeti.AssociatedBundle.nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms`: `Ω` is
  nondegenerate on the harmonic one-forms, if `κ` is so.
* `nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms_inf_ker_adCenterProjection`, in the
  namespace `TauCeti.AssociatedBundle`: for a compact structure group, `Ω` is nondegenerate on the
  harmonic one-forms with values in `𝔨_ss`, if `κ` is so.
* `TauCeti.AssociatedBundle.atiyahBottForm_adHarmonicOneFormsEquiv`: the form on `ℋ¹_Θ` is the
  pairing on `H¹_Θ`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §9.
-/

public section

noncomputable section

open Bundle Module TauCeti
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti

open AssociatedBundle PrincipalBundle SmoothBundleForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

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
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2))
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ) {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (hκs : ∀ u v, κ u v = κ v u)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/- The connection which `Θ` induces on `ad(P)`. -/
local notation "∇₀" => covariantDerivative (F := AdjointModule IG G) Θ

include hΘ hκs in
/-- **The harmonic one-forms are a symplectic vector space.** For a connection form `Θ` on a
principal bundle over a closed oriented surface, and a symmetric nondegenerate `κ`, the restriction
of the Atiyah–Bott form to the space `ℋ¹_Θ` of harmonic one-forms is nondegenerate. If the curvature
of `Θ` is central, `ℋ¹_Θ` is the tangent space at `η = 0` of Kuranishi's thickening
(`TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`). -/
theorem AssociatedBundle.nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) :
    ((atiyahBottForm (P := P) hκ o).restrict
      (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M))).Nondegenerate := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  have hcov := isMetricCompatible_covariantDerivative (F := AdjointModule IG G) (P := P) hΘ
  refine ((atiyahBottForm_isAlt hκ o
    hκs).isRefl.domRestrict _).nondegenerate_iff_separatingLeft.2 fun ⟨a, ha⟩ h ↦ ?_
  refine Submodule.coe_eq_zero.1 ?_
  refine (atiyahBottForm_nondegenerate hκ o hκs hκ').1 a fun b ↦ ?_
  obtain ⟨ha₁, ha₂⟩ := (mem_adHarmonicOneForms_iff hΘ _ hβ).1 ha
  obtain ⟨σ, γ, hγ, hsum⟩ :=
    hcov.exists_eq_add_mem_harmonicOneForms (adTensorialOneFormsEquivSection b)
  obtain ⟨c, rfl⟩ := (adTensorialOneFormsEquivSection (P := P)).surjective γ
  obtain ⟨r, hr⟩ := (adTensorialOneFormsEquivSection (P := P)).surjective
    ((∇₀).smoothExteriorCodifferential (leviCivitaConnection I₀ M) ((∇₀).smoothExteriorCovDeriv σ))
  obtain ⟨ξ, hξ⟩ := (adTensorialZeroFormsEquivSection (P := P)).surjective
    ((∇₀).smoothFormalAdjoint (leviCivitaConnection I₀ M) σ)
  have hb : b = r + adCovariantDeriv hβ hΘ ξ + c := by
    refine (adTensorialOneFormsEquivSection (P := P)).injective ?_
    rw [LinearEquiv.map_add, LinearEquiv.map_add, hr,
      ← smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ, hξ, hsum]
  have hc : atiyahBottForm hκ o a c = 0 :=
    h ⟨c, (adTensorialOneFormsEquivSection_mem_harmonicOneForms_iff hΘ _).1 hγ⟩
  have hr0 : atiyahBottForm hκ o a r = 0 := by
    simpa [atiyahBottForm_swap hκ o hκs r a] using
      atiyahBottForm_eq_zero_of_eq_smoothExteriorCodifferential o hκ hΘ hκs hr ha₁
  have hξ0 : atiyahBottForm hκ o a (adCovariantDeriv hβ hΘ ξ) = 0 := by
    simpa [atiyahBottForm_swap hκ o hκs (adCovariantDeriv hβ hΘ ξ) a] using
      atiyahBottForm_adCovariantDeriv_eq_zero_of_mem_ker hκ o hβ hκs hΘ (LinearMap.mem_ker.2 ha₂) ξ
  simp only [hb, map_add, hr0, hξ0, hc, add_zero]

namespace AssociatedBundle

include hκs in
/-- **The harmonic one-forms with values in `𝔨_ss` are a symplectic vector space.** For a connection
form `Θ` on a principal bundle with compact structure group over a closed oriented surface, and a
symmetric nondegenerate `κ`, the restriction of the Atiyah–Bott form to the harmonic one-forms
without central part is nondegenerate. -/
theorem nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms_inf_ker_adCenterProjection
    [CompactSpace G] (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) :
    ((atiyahBottForm (P := P) hκ o).restrict
      (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ⊓
        LinearMap.ker (adCenterProjection G P I₀ IG 1))).Nondegenerate := by
  refine ((atiyahBottForm_isAlt hκ o
    hκs).isRefl.domRestrict _).nondegenerate_iff_separatingLeft.2 fun ⟨a, ha, hap⟩ h ↦ ?_
  have h0 := (nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms (P := P) o hΘ hκ hκs
    hκ').1 ⟨a, ha⟩ fun ⟨b, hb⟩ ↦ ?_
  · have ha0 : a = 0 := congrArg Subtype.val h0
    exact Subtype.ext ha0
  -- The central part of `b` is orthogonal to `a`, and the rest of `b` has values in `𝔨_ss`.
  have h₁ : atiyahBottForm hκ o a (adCenterProjection G P I₀ IG 1 b) = 0 := by
    rw [atiyahBottForm_swap hκ o hκs, atiyahBottForm_adCenterProjection_left_eq_zero hκ o b hap,
      neg_zero]
  have h₂ : atiyahBottForm hκ o a (b - adCenterProjection G P I₀ IG 1 b) = 0 :=
    h ⟨_, sub_mem hb (adCenterProjection_mem_adHarmonicOneForms hΘ _ hb), LinearMap.mem_ker.2 <| by
      rw [map_sub, adCenterProjection_adCenterProjection, sub_self]⟩
  rwa [map_sub, h₁, sub_zero] at h₂

end AssociatedBundle

/-- **The Atiyah–Bott form on harmonic one-forms is the pairing on `H¹_Θ`.** Under the isomorphism
`ℋ¹_Θ ≃ H¹_Θ(Σ; ad P)` of Hodge theory, the pairing `([a], [b]) ↦ ∫_Σ κ(a ∧ b)` on `H¹_Θ` is the
restriction to `ℋ¹_Θ` of the Atiyah–Bott form. -/
theorem AssociatedBundle.atiyahBottForm_adHarmonicOneFormsEquiv {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (η η' : adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)) :
    adCohomologyOne.atiyahBottForm hκ o hβ hκs hΘ (adHarmonicOneFormsEquiv hβ hΘ hF η)
        (adHarmonicOneFormsEquiv hβ hΘ hF η') =
      atiyahBottForm hκ o (η : adTensorialForms G P I₀ IG 1) η' := by
  rw [adHarmonicOneFormsEquiv_apply, adHarmonicOneFormsEquiv_apply,
    adCohomologyOne.atiyahBottForm_mk_mk]

end TauCeti
