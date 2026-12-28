/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Harmonic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi
public import TauCeti.Geometry.Symplectic.AtiyahBott.StabilizerMoment
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology.Duality

/-!
# Kuranishi's thickening and the moment map of the stabilizer

Let `P` be a principal `G`-bundle over a closed oriented surface `Σ` with a Riemannian metric, `κ` a
symmetric nondegenerate `Ad`-invariant bilinear form on the Lie algebra `𝔤`, and `Θ` a connection
form on `P` with central curvature, for instance a flat one. An auxiliary `Ad`-invariant inner
product on `𝔤`, which need not be related to `κ`, defines the operators `d_Θ^*`.

Near `Θ`, the connections `Θ + η` in Coulomb gauge with `d_Θ^* (F_{Θ + η} - F_Θ) = 0` form
Kuranishi's thickening (`CovariantDerivative.kuranishiThickening`), a manifold whose tangent space
at `η = 0` is the space `ℋ¹_Θ` of harmonic one-forms, by the chart
`TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`. The stabilizer of
`Θ` in the gauge group acts on it
(`TauCeti.AssociatedBundle.gaugePullback_mem_kuranishiThickening_iff_of_mem_gaugeStabilizer`). This
file relates the Atiyah–Bott form `Ω(a, b) = ∫_Σ κ(a ∧ b)` and the moment map `m` of the
stabilizer (`TauCeti.PrincipalBundle.stabilizerMoment`) to the thickening.

* The zero level of `m` in the thickening consists of the connections in Coulomb gauge with the
  curvature of `Θ`. Indeed `m(η) = 0` means that `F_{Θ + η} - F_Θ` is exact, `d_Θ b`, and an exact
  form killed by `d_Θ^*` is zero.
* The restriction of `Ω` to the tangent space `ℋ¹_Θ` is symplectic, and the isomorphism
  `ℋ¹_Θ ≃ H¹_Θ` of Hodge theory identifies it with the pairing `([a], [b]) ↦ ∫_Σ κ(a ∧ b)` on
  `H¹_Θ(Σ; ad P)` given by the cup product, `κ` and integration.

## Main results

* `TauCeti.AssociatedBundle.gaugeCurvature_add_eq_iff_stabilizerMoment_eq_zero`: the zero level of
  the moment map in the thickening.
* `TauCeti.AssociatedBundle.atiyahBottForm_adHarmonicOneFormsEquiv`: the form on `ℋ¹_Θ` is the
  pairing on `H¹_Θ`.
* `TauCeti.AssociatedBundle.nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms`: it is
  nondegenerate.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §9.
-/

public section

noncomputable section

open Bundle Function Module TauCeti
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

section ZeroLevel

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M] [T2Space M]
  [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB M (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

/-- **The zero level of the moment map in Kuranishi's thickening.** Let `Θ` be a connection form
with central curvature on a principal bundle over a closed oriented surface. A connection `Θ + η` is
in Coulomb gauge relative to `Θ` and has the curvature `F_{Θ + η} = F_Θ` if and only if `η` lies in
the thickening and the moment map of the stabilizer of `Θ` vanishes at `η`. If `Θ` is flat, these
are the flat connections in the slice. -/
theorem gaugeCurvature_add_eq_iff_stabilizerMoment_eq_zero
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection IB M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ ↔
      adTensorialOneFormsEquivSection η ∈
          (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening
            (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB))
              (leviCivitaConnection IB M) ∧
        stabilizerMoment hβ hΘ hκ o hκs η = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff hβ hΘ,
    stabilizerMoment_eq_zero_iff hβ hΘ hκ o hκs hκ' hF, and_assoc]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨hd, b, hb⟩ ↦ ?_⟩
  · have hF' : adCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) =
        adCurvature hβ hΘ := Subtype.ext (by rw [coe_adCurvature, coe_adCurvature, h])
    exact ⟨by rw [hF', sub_self, map_zero], 0, by rw [hF', sub_self, map_zero]⟩
  · -- The residual curvature is `d_Θ b` and is killed by `d_Θ^*`.
    have h0 := Submodule.disjoint_def.1 (isMetricCompatible_covariantDerivative
      hΘ).disjoint_range_smoothExteriorCovDeriv_ker_smoothExteriorCodifferential _
        ⟨adTensorialOneFormsEquivSection b, by
          rw [smoothExteriorCovDeriv_adTensorialOneFormsEquivSection hβ hΘ, hb]
          exact (congrArg toContMDiffSection ((adTensorialFormsEquivAdjointBundleForms G P IB IG
            2).toLinearMap.map_sub _ _)).trans (sub_toContMDiffSection _ _)⟩ hd
    have h := EmbeddingLike.injective _ (toContMDiffSection_injective (sub_eq_zero.1 h0))
    simpa using congrArg Subtype.val h

end ZeroLevel

section TangentSpace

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
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)

attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **The Atiyah–Bott form on harmonic one-forms is the pairing on `H¹_Θ`.** Under the isomorphism
`ℋ¹_Θ ≃ H¹_Θ(Σ; ad P)` of Hodge theory, the pairing `([a], [b]) ↦ ∫_Σ κ(a ∧ b)` on `H¹_Θ` is the
restriction to `ℋ¹_Θ` of the Atiyah–Bott form. -/
theorem atiyahBottForm_adHarmonicOneFormsEquiv
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (η η' : adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)) :
    adCohomologyOne.atiyahBottForm hκ o hβ hκs hΘ (adHarmonicOneFormsEquiv hβ hΘ hF η)
        (adHarmonicOneFormsEquiv hβ hΘ hF η') =
      atiyahBottForm hκ o (η : adTensorialForms G P I₀ IG 1) η' := by
  rw [adHarmonicOneFormsEquiv_apply, adHarmonicOneFormsEquiv_apply,
    adCohomologyOne.atiyahBottForm_mk_mk]

include hβ hΘ hκs in
/-- **The harmonic one-forms are a symplectic vector space**, the tangent space at `η = 0` of
Kuranishi's thickening
(`TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`). For a
connection form `Θ` with central curvature on a principal bundle over a closed oriented surface, and
a symmetric nondegenerate `κ`, the restriction of the Atiyah–Bott form to the space `ℋ¹_Θ` of
harmonic one-forms is nondegenerate. -/
theorem nondegenerate_restrict_atiyahBottForm_adHarmonicOneForms
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) :
    ((atiyahBottForm (P := P) hκ o).restrict
      (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M))).Nondegenerate := by
  have h := (adCohomologyOne.atiyahBottForm_nondegenerate hκ o hβ hκs hκ' hΘ hF).congr
    (adHarmonicOneFormsEquiv hβ hΘ hF).symm
  convert h using 1
  refine LinearMap.ext₂ fun η η' ↦ ?_
  rw [LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm,
    atiyahBottForm_adHarmonicOneFormsEquiv, LinearMap.BilinForm.restrict_apply,
    LinearMap.domRestrict_apply]

end TangentSpace

end TauCeti.AssociatedBundle
