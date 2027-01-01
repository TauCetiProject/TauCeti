/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Stabilizer
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.Hodge
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.FormalAdjoint
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric

/-!
# Harmonic one-forms with values in the adjoint bundle

Let `Θ` be a connection form on a principal `G`-bundle `P` over a Riemannian manifold. A tensorial
one-form `η` of type `Ad` on the total space is harmonic if `d_Θ^* η = 0` and `d_Θ η = 0`, where
`d_Θ^*` is the formal adjoint for the connection which `Θ` induces on `ad(P)`. The stabilizer of `Θ`
in the gauge group preserves the space `ℋ¹_Θ` of harmonic one-forms.

Suppose that the base is compact, that the Lie algebra carries an `Ad`-invariant inner product and
that the curvature of `Θ` is central, for instance that `Θ` is flat. Then `Θ` induces a flat metric
connection on `ad(P)`, and by Hodge theory every class of `H¹_Θ = ker d_Θ / im d_Θ` has exactly one
harmonic representative: `ℋ¹_Θ ≃ H¹_Θ`.

## Main definitions

* `TauCeti.AssociatedBundle.adHarmonicOneForms`: the space `ℋ¹_Θ`.
* `TauCeti.AssociatedBundle.adHarmonicOneFormsEquiv`: the isomorphism `ℋ¹_Θ ≃ H¹_Θ`.

## Main results

* `TauCeti.AssociatedBundle.mem_adHarmonicOneForms_iff`: `d_Θ^* η = 0` and `d_Θ η = 0`.
* `TauCeti.AssociatedBundle.gaugePullback_mem_adHarmonicOneForms_iff`: a gauge transformation `u`
  maps `ℋ¹_Θ` to the space of harmonic one-forms of `Φ_u^* Θ`.
* `TauCeti.AssociatedBundle.gaugePullback_mem_adHarmonicOneForms_iff_of_mem_gaugeStabilizer`: the
  stabilizer of `Θ` preserves `ℋ¹_Θ`.
* `TauCeti.AssociatedBundle.adCovariantDeriv_mem_adHarmonicOneForms_iff`: over a compact base, a
  covariant derivative `d_Θ ξ` is harmonic only if it is zero.
* `TauCeti.AssociatedBundle.finiteDimensional_adHarmonicOneForms`: over a compact base, `ℋ¹_Θ` is
  finite-dimensional.
* `TauCeti.AssociatedBundle.mk_adHarmonicOneFormsEquiv_symm`,
  `TauCeti.AssociatedBundle.gaugeEquiv_adHarmonicOneFormsEquiv`: the inverse of `ℋ¹_Θ ≃ H¹_Θ`
  picks harmonic representatives, and the isomorphism commutes with gauge transformations.
* `TauCeti.AssociatedBundle.gaugePullback_adHarmonicOneFormsEquiv_symm_of_mem_invariants`: the
  harmonic representative of a class fixed by the stabilizer of `Θ` is fixed.
* `TauCeti.AssociatedBundle.finrank_harmonicOneForms_eq_finrank_adCohomologyOne`: the space of
  harmonic `ad(P)`-valued one-forms on the base has the dimension of `H¹_Θ`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§4–5.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
-/

public section

noncomputable section

open Bundle Function Module TauCeti
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection mem_harmonicOneForms)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

section Definition

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M] [T2Space M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
  (covT : _root_.CovariantDerivative IB EB (TangentSpace IB : M → Type _))
  [covT.ContMDiffCovariantDerivative ∞]

/-- The space `ℋ¹_Θ` of **harmonic one-forms** of a connection form `Θ` on a principal bundle: the
tensorial one-forms `η` of type `Ad` with `d_Θ^* η = 0` and `d_Θ η = 0`
(`TauCeti.AssociatedBundle.mem_adHarmonicOneForms_iff`), those for which the `ad(P)`-valued one-form
on the base is harmonic for the connection induced by `Θ`. The connection `covT` on the tangent
bundle of the base, usually the Levi-Civita connection, enters the formula for `d_Θ^*`. -/
def adHarmonicOneForms : Submodule ℝ (adTensorialForms G P IB IG 1) :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  ((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms covT).comap
    adTensorialOneFormsEquivSection.toLinearMap

/-- A tensorial one-form is harmonic if and only if its section of `Hom(TM, ad(P))` is harmonic for
the connection induced by `Θ`. -/
theorem adTensorialOneFormsEquivSection_mem_harmonicOneForms_iff
    {η : adTensorialForms G P IB IG 1} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    adTensorialOneFormsEquivSection η ∈
        (covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms covT ↔
      η ∈ adHarmonicOneForms hΘ covT :=
  .rfl

variable [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

/-- A tensorial one-form `η` is harmonic if and only if `d_Θ^* η = 0` and `d_Θ η = 0`. -/
theorem mem_adHarmonicOneForms_iff {η : adTensorialForms G P IB IG 1} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    η ∈ adHarmonicOneForms hΘ covT ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
          (adTensorialOneFormsEquivSection η) = 0 ∧
        adCovariantExtDeriv hβ hΘ η = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [← adTensorialOneFormsEquivSection_mem_harmonicOneForms_iff, mem_harmonicOneForms,
    smoothExteriorCovDeriv_adTensorialOneFormsEquivSection_eq_zero_iff hβ hΘ]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Gauge transformations preserve the harmonic one-forms.** For a gauge transformation `u`, the
form `Φ_u^* η` is harmonic for `Φ_u^* Θ` if and only if `η` is harmonic for `Θ`. -/
@[simp]
theorem gaugePullback_mem_adHarmonicOneForms_iff (u : gaugeGroup G P IB IG)
    {η : adTensorialForms G P IB IG 1} :
    gaugePullback u η ∈ adHarmonicOneForms (hΘ.mpullback_gaugeMap u.property) covT ↔
      η ∈ adHarmonicOneForms hΘ covT := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
    (hΘ.mpullback_gaugeMap u.property) ⊤
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  rw [mem_adHarmonicOneForms_iff _ covT hβ, mem_adHarmonicOneForms_iff hΘ covT hβ,
    ← gaugePullback_adCovariantExtDeriv hβ hΘ, ← gaugePullbackEquiv_apply,
    ← gaugePullbackEquiv_apply, LinearEquiv.map_eq_zero_iff, gaugePullbackEquiv_apply]
  refine and_congr_left fun _ ↦ ?_
  simp only [ContMDiffSection.ext_iff, smoothFormalAdjoint_gaugePullback_apply covT hΘ u η,
    ContMDiffSection.coe_zero, Pi.zero_apply, EmbeddingLike.map_eq_zero_iff]

/-- **The stabilizer preserves the harmonic one-forms**: if `Φ_u^* Θ = Θ`, then `Φ_u^* η` is
harmonic if and only if `η` is. -/
theorem gaugePullback_mem_adHarmonicOneForms_iff_of_mem_gaugeStabilizer {u : gaugeGroup G P IB IG}
    (hu : u ∈ gaugeStabilizer Θ) {η : adTensorialForms G P IB IG 1} :
    gaugePullback u η ∈ adHarmonicOneForms hΘ covT ↔ η ∈ adHarmonicOneForms hΘ covT := by
  have h := gaugePullback_mem_adHarmonicOneForms_iff hΘ covT u (η := η)
  simpa only [mem_gaugeStabilizer_iff.1 hu] using h

end Definition

section FiniteDimensional

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  (covT : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n)
    (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _))
  [covT.ContMDiffCovariantDerivative ∞]

/-- Over a compact Riemannian manifold, the harmonic one-forms of a connection form are
finite-dimensional. -/
theorem finiteDimensional_adHarmonicOneForms :
    FiniteDimensional ℝ (adHarmonicOneForms hΘ covT) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have := (covariantDerivative (F := AdjointModule IG G) Θ).finiteDimensional_harmonicOneForms covT
  exact .of_injective (adTensorialOneFormsEquivSection.toLinearMap.restrict fun _ h ↦ h)
    fun a b h ↦ Subtype.ext (adTensorialOneFormsEquivSection.injective (congrArg Subtype.val h))

end FiniteDimensional

section Hodge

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

/-- **An exact one-form is harmonic only if it is zero**: over a compact Riemannian manifold, a
covariant derivative `d_Θ ξ` which is harmonic vanishes. -/
@[simp]
theorem adCovariantDeriv_mem_adHarmonicOneForms_iff {ξ : adTensorialForms G P I₀ IG 0} :
    adCovariantDeriv hβ hΘ ξ ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ↔
      adCovariantDeriv hβ hΘ ξ = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  refine ⟨fun h ↦ adTensorialOneFormsEquivSection.map_eq_zero_iff.1 ?_, fun h ↦ h ▸ zero_mem _⟩
  exact Submodule.disjoint_def.1 (isMetricCompatible_covariantDerivative
    hΘ).disjoint_range_smoothCovariantDerivative_ker_smoothFormalAdjoint _
      ⟨_, smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ ξ⟩
        ((mem_adHarmonicOneForms_iff hΘ _ hβ).1 h).1

/-- The class in `H¹_Θ` of a harmonic one-form. -/
private def adHarmonicOneFormsToCohomology :
    adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) →ₗ[ℝ] adCohomologyOne hβ hΘ :=
  adCohomologyOne.mk hβ hΘ ∘ₗ Submodule.inclusion fun _ hη ↦
    LinearMap.mem_ker.2 ((mem_adHarmonicOneForms_iff hΘ _ hβ).1 hη).2

/-- A harmonic one-form with zero class is zero. -/
private theorem injective_adHarmonicOneFormsToCohomology :
    Injective (adHarmonicOneFormsToCohomology hβ hΘ) := by
  refine (injective_iff_map_eq_zero _).2 fun η hη ↦ Subtype.ext ?_
  obtain ⟨ξ, hξ⟩ := (adCohomologyOne.mk_eq_zero_iff hβ hΘ _).1 hη
  rw [Submodule.coe_inclusion] at hξ
  exact hξ.symm.trans ((adCovariantDeriv_mem_adHarmonicOneForms_iff hβ hΘ).1 (hξ ▸ η.property))

/-- For a connection form with central curvature, every class in `H¹_Θ` has a harmonic
representative. -/
private theorem surjective_adHarmonicOneFormsToCohomology
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) :
    Surjective (adHarmonicOneFormsToCohomology hβ hΘ) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  intro c
  obtain ⟨⟨b, hb⟩, rfl⟩ := adCohomologyOne.mk_surjective hβ hΘ c
  obtain ⟨σ, hσ⟩ := (isMetricCompatible_covariantDerivative
    hΘ).exists_sub_smoothCovariantDerivative_mem_harmonicOneForms
      (curvatureTensor_covariantDerivative_adjointModule_eq_zero hβ hΘ hF)
      (α := adTensorialOneFormsEquivSection b) (by
        rw [smoothExteriorCovDeriv_adTensorialOneFormsEquivSection hβ hΘ, LinearMap.mem_ker.1 hb,
          LinearEquiv.map_zero, zero_toContMDiffSection])
  obtain ⟨ξ, rfl⟩ := adTensorialZeroFormsEquivSection.surjective σ
  rw [smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ] at hσ
  have hmem : b - adCovariantDeriv hβ hΘ ξ ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) := by
    rwa [← adTensorialOneFormsEquivSection_mem_harmonicOneForms_iff, ← LinearEquiv.coe_toLinearMap,
      LinearMap.map_sub]
  refine ⟨⟨b - adCovariantDeriv hβ hΘ ξ, hmem⟩, (adCohomologyOne.mk_eq_mk_iff hβ hΘ _ _).2 ⟨-ξ, ?_⟩⟩
  rw [Submodule.coe_inclusion, map_neg, sub_sub_cancel_left]

/-- **The Hodge theorem for `H¹_Θ`.** Let `Θ` be a connection form with central curvature, for
instance a flat one, on a principal `G`-bundle over a compact Riemannian manifold, with an
`Ad`-invariant inner product on the Lie algebra. Sending a harmonic one-form to its class is an
isomorphism `ℋ¹_Θ ≃ H¹_Θ`. -/
def adHarmonicOneFormsEquiv (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) :
    adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ≃ₗ[ℝ] adCohomologyOne hβ hΘ :=
  .ofBijective (adHarmonicOneFormsToCohomology hβ hΘ)
    ⟨injective_adHarmonicOneFormsToCohomology hβ hΘ,
      surjective_adHarmonicOneFormsToCohomology hβ hΘ hF⟩

@[simp]
theorem adHarmonicOneFormsEquiv_apply (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (η : adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)) :
    adHarmonicOneFormsEquiv hβ hΘ hF η = adCohomologyOne.mk hβ hΘ
      ⟨η, LinearMap.mem_ker.2 ((mem_adHarmonicOneForms_iff hΘ _ hβ).1 η.property).2⟩ :=
  (rfl)

/-- The inverse of the Hodge isomorphism picks a harmonic representative: the class of
`(adHarmonicOneFormsEquiv hβ hΘ hF).symm c` is `c`. -/
@[simp]
theorem mk_adHarmonicOneFormsEquiv_symm (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (c : adCohomologyOne hβ hΘ) :
    adCohomologyOne.mk hβ hΘ
      ⟨((adHarmonicOneFormsEquiv hβ hΘ hF).symm c : adTensorialForms G P I₀ IG 1),
      LinearMap.mem_ker.2 ((mem_adHarmonicOneForms_iff hΘ _ hβ).1
        ((adHarmonicOneFormsEquiv hβ hΘ hF).symm c).property).2⟩ = c :=
  (adHarmonicOneFormsEquiv hβ hΘ hF).apply_symm_apply c

/-- **Gauge naturality of the Hodge isomorphism**: the isomorphism `H¹_Θ ≃ H¹_{Φ_u^* Θ}` induced by
a gauge transformation `u` corresponds, under the Hodge isomorphisms, to the pullback `Φ_u^*` of
harmonic one-forms. -/
theorem gaugeEquiv_adHarmonicOneFormsEquiv
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) (u : gaugeGroup G P I₀ IG)
    (η : adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)) :
    adCohomologyOne.gaugeEquiv hβ hΘ u (adHarmonicOneFormsEquiv hβ hΘ hF η) =
      adHarmonicOneFormsEquiv hβ (hΘ.mpullback_gaugeMap u.property)
        (gaugeCurvature_mpullback_bracket_eq_zero _ hF)
        ⟨gaugePullback u η, (gaugePullback_mem_adHarmonicOneForms_iff hΘ _ u).2 η.property⟩ := by
  rw [adHarmonicOneFormsEquiv_apply, adHarmonicOneFormsEquiv_apply, adCohomologyOne.gaugeEquiv_mk]

/-- Let `Θ` have central curvature. If a class in `H¹_Θ` is fixed by the stabilizer of `Θ`, then so
is its harmonic representative. -/
theorem gaugePullback_adHarmonicOneFormsEquiv_symm_of_mem_invariants
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) {c : adCohomologyOne hβ hΘ}
    (hc : c ∈ (adCohomologyOne.stabilizerRep hβ hΘ).invariants) {u : gaugeGroup G P I₀ IG}
    (hu : u ∈ gaugeStabilizer Θ) :
    gaugePullback u ((adHarmonicOneFormsEquiv hβ hΘ hF).symm c : adTensorialForms G P I₀ IG 1) =
      (adHarmonicOneFormsEquiv hβ hΘ hF).symm c := by
  set h := (adHarmonicOneFormsEquiv hβ hΘ hF).symm c
  have hmk : adCohomologyOne.mk hβ hΘ ⟨h, LinearMap.mem_ker.2
      ((mem_adHarmonicOneForms_iff hΘ _ hβ).1 h.property).2⟩ = c :=
    mk_adHarmonicOneFormsEquiv_symm hβ hΘ hF c
  rw [← hmk, adCohomologyOne.mk_mem_invariants_stabilizerRep_iff] at hc
  refine congrArg Subtype.val ((adHarmonicOneFormsEquiv hβ hΘ hF).injective
    (a₁ := ⟨gaugePullback u h, (gaugePullback_mem_adHarmonicOneForms_iff_of_mem_gaugeStabilizer
      hΘ _ hu).2 h.property⟩) (a₂ := h) ?_)
  rw [adHarmonicOneFormsEquiv_apply, adHarmonicOneFormsEquiv_apply]
  exact hc u hu

/-- **The space of harmonic one-forms has the dimension of `H¹_Θ`**: over a compact Riemannian
manifold, the harmonic `ad(P)`-valued one-forms of a connection form `Θ` with central curvature have
the dimension of the first cohomology `H¹_Θ(M; ad P)` of its deformation complex. -/
theorem finrank_harmonicOneForms_eq_finrank_adCohomologyOne
    (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    finrank ℝ ((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
        (leviCivitaConnection I₀ M)) = finrank ℝ (adCohomologyOne hβ hΘ) :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  ((adTensorialOneFormsEquivSection.ofSubmodules (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M))
      _ (Submodule.map_comap_eq_of_surjective
        adTensorialOneFormsEquivSection.surjective _)).symm.trans
    (adHarmonicOneFormsEquiv hβ hΘ hF)).finrank_eq

end Hodge

end TauCeti.AssociatedBundle
