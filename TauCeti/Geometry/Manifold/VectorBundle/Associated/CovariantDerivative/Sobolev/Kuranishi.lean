/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.Coulomb.Kuranishi
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.FormalAdjoint
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric

/-!
# Kuranishi's local model of connections with prescribed central curvature

Let `P` be a principal `G`-bundle over a compact Riemannian manifold `M`, with an `Ad`-invariant
inner product on the Lie algebra `𝔤`, and let `Θ` be a smooth connection form on `P` whose curvature
is central: `[F_Θ (u, v), z] = 0` for all `z ∈ 𝔤`. Flat connections are the main case, and over a
surface the central Yang–Mills connections are another. The connections `Θ + η` in Coulomb gauge
relative to `Θ` with the same curvature solve

`d_Θ^* η = 0`,  `F_{Θ + η} - F_Θ = d_Θ η + ½ [η ∧ η] = 0`.

The connection which `Θ` induces on `ad(P)` is flat, since `F_Θ` acts on `ad(P)` by the bracket
(`TauCeti.AssociatedBundle.curvatureTensor_covariantDerivative_adjointModule_eq_zero`), and
`d_Θ η + ½ [η ∧ η] = F_{Θ + η} - F_Θ`
(`TauCeti.AssociatedBundle.smoothExteriorCovDeriv_add_wedgeOneSection_eq`). So
the results on `CovariantDerivative.kuranishiThickening` apply. The connections with `d_Θ^* η = 0`
and `d_Θ^* (F_{Θ + η} - F_Θ) = 0` form, near `Θ`, an analytic submanifold of the connections of
class `H^s` modelled on the finite-dimensional space of harmonic `ad(P)`-valued one-forms, and in it
the connections with curvature `F_Θ` are cut out by the vanishing of the pairings of `½ [η ∧ η]`
with the `ad(P)`-valued two-forms `ζ` with `d_Θ^* ζ = 0`.

## Main results

* `TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff`: the
  thickening in terms of the curvature of `Θ + η`.
* `TauCeti.AssociatedBundle.gaugePullback_mem_kuranishiThickening_iff`: a gauge transformation maps
  the thickening at `Θ` to the thickening at the transformed connection.
* `TauCeti.AssociatedBundle.gaugePullback_mem_kuranishiThickening_iff_of_mem_gaugeStabilizer`: the
  thickening at `Θ` is invariant under the stabilizer of `Θ` in the gauge group.
* `TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`: Kuranishi's
  chart of the thickening.
* `TauCeti.AssociatedBundle.smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff`: the
  connections in Coulomb gauge with curvature `F_Θ` are the elements of the thickening cut out by
  the orthogonality conditions.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Kuranishi models for moduli spaces of connections).
-/

public section

noncomputable section

open Bundle MeasureTheory Module TauCeti
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

section Curvature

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
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)

variable [IB.Boundaryless] [IG.Boundaryless]

variable [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  (covT : _root_.CovariantDerivative IB EB (TangentSpace IB : M → Type _))
  [covT.ContMDiffCovariantDerivative ∞]

/-- **The thickening consists of the connections `Θ + η` in Coulomb gauge relative to `Θ` with
`d_Θ^* (F_{Θ + η} - F_Θ) = 0`.** This is `CovariantDerivative.kuranishiThickening` for the quadratic
term `½ [η ∧ η]` of the curvature. -/
theorem adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff
    (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    adTensorialOneFormsEquivSection η ∈
        (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening
          (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)) covT ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
          (adTensorialOneFormsEquivSection η) = 0 ∧
        (covariantDerivative (F := AdjointModule IG G) Θ).smoothExteriorCodifferential covT
          ((adTensorialFormsEquivAdjointBundleForms G P IB IG 2 (adCurvature hβ
            (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)))).toContMDiffSection -
              (adTensorialFormsEquivAdjointBundleForms G P IB IG 2
                (adCurvature hβ hΘ)).toContMDiffSection) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [CovariantDerivative.mem_kuranishiThickening,
    smoothExteriorCovDeriv_add_wedgeOneSection_eq hβ hΘ]

include hβ in
/-- **Gauge transformations preserve the thickenings.** For a gauge transformation `u`, the form
`Φ_u^* η` lies in the thickening at `Φ_u^* Θ` if and only if `η` lies in the thickening at `Θ`. -/
theorem gaugePullback_mem_kuranishiThickening_iff
    (u : gaugeGroup G P IB IG) (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hΘ.mpullback_gaugeMap u.property) ⊤
    adTensorialOneFormsEquivSection (gaugePullback u η) ∈
        (covariantDerivative (F := AdjointModule IG G) (SmoothForm.mpullback (gaugeMap u)
          (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) Θ)).kuranishiThickening
            (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)) covT ↔
      adTensorialOneFormsEquivSection η ∈
        (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening
          (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)) covT := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
    (hΘ.mpullback_gaugeMap u.property) ⊤
  -- The residual curvature `F_{Θ + η} - F_Θ` is gauge covariant.
  have hF : adCurvature hβ ((hΘ.mpullback_gaugeMap u.property).add_isAdTensorialForm
        (mem_adTensorialForms.1 (gaugePullback u η).property)) -
      adCurvature hβ (hΘ.mpullback_gaugeMap u.property) =
      gaugePullback u (adCurvature hβ (hΘ.add_isAdTensorialForm
        (mem_adTensorialForms.1 η.property)) - adCurvature hβ hΘ) := by
    rw [map_sub, ← adCurvature_mpullback_gaugeMap, ← adCurvature_mpullback_gaugeMap]
    simp only [coe_gaugePullback, map_add]
  -- Instance search for the generic `map_sub` times out here.
  have hsub (ζ ζ' : adTensorialForms G P IB IG 2) :=
    (adTensorialFormsEquivAdjointBundleForms G P IB IG 2).toLinearMap.map_sub ζ ζ'
  simp only [LinearEquiv.coe_toLinearMap] at hsub
  rw [adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff hβ
      (hΘ.mpullback_gaugeMap u.property),
    adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff hβ hΘ, ← sub_toContMDiffSection,
    ← sub_toContMDiffSection, ← hsub, ← hsub, hF]
  refine and_congr ?_ ?_
  · simp only [ContMDiffSection.ext_iff, smoothFormalAdjoint_gaugePullback_apply covT hΘ u η,
      ContMDiffSection.coe_zero, Pi.zero_apply, EmbeddingLike.map_eq_zero_iff]
  · simp only [ContMDiffSection.ext_iff, ContinuousLinearMap.ext_iff,
      smoothExteriorCodifferential_gaugePullback_apply covT hΘ u, ContMDiffSection.coe_zero,
      Pi.zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, zero_apply,
      EmbeddingLike.map_eq_zero_iff]

include hβ in
/-- **The thickening is invariant under the stabilizer.** The gauge transformations `u` with
`Φ_u^* Θ = Θ` preserve the thickening at `Θ`. -/
theorem gaugePullback_mem_kuranishiThickening_iff_of_mem_gaugeStabilizer
    {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer Θ) (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    adTensorialOneFormsEquivSection (gaugePullback u η) ∈
        (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening
          (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)) covT ↔
      adTensorialOneFormsEquivSection η ∈
        (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening
          (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)) covT := by
  have h := gaugePullback_mem_kuranishiThickening_iff hβ hΘ covT u η
  simpa only [mem_gaugeStabilizer_iff.1 hu] using h

end Curvature

section ZeroLocus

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

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/- The quadratic term `(a, b) ↦ ½ [a ∧ b]` of the curvature, on `ad(P)`-valued one-forms. -/
local notation "Q₀" => wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)

include hβ in
/-- **The connections with the curvature of `Θ` in the thickening.** A connection `Θ + η` in Coulomb
gauge relative to `Θ` has the curvature `F_{Θ + η} = F_Θ` if and only if `η` lies in the thickening
and `½ [η ∧ η]` is `L²`-orthogonal to every `ad(P)`-valued two-form `ζ` with `d_Θ^* ζ = 0`. If `Θ`
is flat, these are the flat connections in the slice. -/
theorem smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff [MeasurableSpace M] [BorelSpace M]
    (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection IB M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ ↔
      adTensorialOneFormsEquivSection η ∈ (covariantDerivative (F := AdjointModule IG G)
          Θ).kuranishiThickening Q₀ (leviCivitaConnection IB M) ∧
        ∀ ζ, (covariantDerivative (F := AdjointModule IG G) Θ).smoothExteriorCodifferential
            (leviCivitaConnection IB M) ζ = 0 →
          ∫ x, valuedFormInner (TangentSpace IB x) (AdjointBundle IG G P x) 2 (ζ x)
            (((ContMDiffSection.clmApply Q₀ (adTensorialOneFormsEquivSection η)).clmApply
              (adTensorialOneFormsEquivSection η)) x) ∂riemannianVolume IB M = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [← (isMetricCompatible_covariantDerivative
      hΘ).smoothFormalAdjoint_eq_zero_and_smoothExteriorCovDeriv_add_eq_zero_iff,
    smoothExteriorCovDeriv_add_wedgeOneSection_eq hβ hΘ, sub_eq_zero,
    toContMDiffSection_injective.eq_iff, EmbeddingLike.apply_eq_iff_eq]
  exact and_congr_right fun _ ↦
    (Subtype.ext_iff.trans (by rw [coe_adCurvature, coe_adCurvature])).symm

end ZeroLocus

section Chart

variable {κ : Type*} [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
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

/- The quadratic term `(a, b) ↦ ½ [a ∧ b]` of the curvature, on `ad(P)`-valued one-forms. -/
local notation "Q₀" => wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P I₀)

include hβ in
/-- **Kuranishi's local model at a connection with central curvature.** Let `Θ` be a connection form
with central curvature on a principal `G`-bundle `P` over a compact Riemannian manifold `M`, with an
`Ad`-invariant inner product on the Lie algebra, and let `dim M < 2 s`. There is a local
homeomorphism `φ` of the space of `ad(P)`-valued one-forms of class `H^s` at `0`, analytic with
analytic inverse and tangent to the identity, for which the preimage of the harmonic one-forms,
those `η` with `d_Θ^* η = 0` and `d_Θ η = 0`, is the set of smooth `η` with `d_Θ^* η = 0` and
`d_Θ^* (F_{Θ + η} - F_Θ) = 0`
(`TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff`). -/
theorem exists_openPartialHomeomorph_preimage_harmonicOneForms
    (hcentral : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {s : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ φ : OpenPartialHomeomorph (B.sobolevSpace s) (B.sobolevSpace s),
      0 ∈ φ.source ∧ φ 0 = 0 ∧ HasStrictFDerivAt φ (.id ℝ (B.sobolevSpace s)) 0 ∧
      ContDiff ℝ ω φ ∧ ContDiffOn ℝ ω φ.symm φ.target ∧
      φ ⁻¹' (((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
          (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s)) =
        B.ofContMDiffSection s '' (covariantDerivative (F := AdjointModule IG G)
          Θ).kuranishiThickening Q₀ (leviCivitaConnection I₀ M) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  exact (isMetricCompatible_covariantDerivative
    hΘ).exists_openPartialHomeomorph_preimage_harmonicOneForms B _
      (curvatureTensor_covariantDerivative_adjointModule_eq_zero hβ hΘ hcentral) hs

end Chart

end TauCeti.AssociatedBundle
