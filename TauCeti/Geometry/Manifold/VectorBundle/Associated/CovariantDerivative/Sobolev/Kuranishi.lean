/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Cohomology
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Harmonic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CoulombSlice
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SmoothAction
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.Coulomb.Kuranishi
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Lie.Algebra
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Level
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

## Main definitions

* `TauCeti.AssociatedBundle.sobolevHarmonicOneForms`,
  `TauCeti.AssociatedBundle.sobolevKuranishiThickening`: the harmonic one-forms and the thickening
  in `H^s`.
* `TauCeti.AssociatedBundle.adHarmonicOneFormsEquivSobolev`: the isomorphism from the smooth
  harmonic one-forms to the harmonic one-forms in `H^s`.

## Main results

* `TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff`: the
  thickening in terms of the curvature of `Θ + η`.
* `TauCeti.AssociatedBundle.gaugePullback_mem_kuranishiThickening_iff`: a gauge transformation maps
  the thickening at `Θ` to the thickening at the transformed connection.
* `TauCeti.AssociatedBundle.gaugePullback_mem_kuranishiThickening_iff_of_mem_gaugeStabilizer`: the
  thickening at `Θ` is invariant under the stabilizer of `Θ` in the gauge group.
* `TauCeti.AssociatedBundle.kuranishiOperator_clmApply_gaugeActionOneForm`: Kuranishi's operator is
  gauge covariant.
* `kuranishiOperator_clmApply_gaugeActionOneForm_of_mem_gaugeStabilizer`, in the namespace
  `TauCeti.AssociatedBundle`: Kuranishi's operator at `Θ` commutes with the stabilizer of `Θ`.
* `TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`: Kuranishi's
  chart of the thickening, which commutes with the stabilizer of `Θ`.
* `TauCeti.AssociatedBundle.smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff`: the
  connections in Coulomb gauge with curvature `F_Θ` are the elements of the thickening cut out by
  the orthogonality conditions.
* `adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff_of_range_adCovariantExtDeriv_eq`:
  where the curvature map is regular, the orthogonality conditions hold on the whole thickening.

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

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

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

/-- Kuranishi's operator at `Θ` in terms of the curvature: it sends `η` to
`d_Θ^* (F_{Θ + η} - F_Θ) + ∇ (d_Θ^* η)`. -/
theorem kuranishiOperator_adTensorialOneFormsEquivSection
    (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiOperator
        (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)) covT
        (adTensorialOneFormsEquivSection η) =
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothExteriorCodifferential covT
          ((adTensorialFormsEquivAdjointBundleForms G P IB IG 2 (adCurvature hβ
            (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) -
              adCurvature hβ hΘ)).toContMDiffSection) +
        (covariantDerivative (F := AdjointModule IG G) Θ).smoothCovariantDerivative
          ((covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
            (adTensorialOneFormsEquivSection η)) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [CovariantDerivative.kuranishiOperator_eq_add_smoothCovariantDerivative,
    smoothExteriorCovDeriv_add_wedgeOneSection_eq hβ hΘ,
    toContMDiffSection_adTensorialFormsEquivAdjointBundleForms_sub]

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
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  rw [adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff hβ
      (hΘ.mpullback_gaugeMap u.property),
    adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff hβ hΘ,
    ← toContMDiffSection_adTensorialFormsEquivAdjointBundleForms_sub,
    ← toContMDiffSection_adTensorialFormsEquivAdjointBundleForms_sub,
    adCurvature_add_gaugePullback_sub_adCurvature hβ hΘ u η]
  refine and_congr ?_ ?_
  · simp only [ContMDiffSection.ext_iff, smoothFormalAdjoint_gaugePullback_apply covT hΘ u η,
      ContMDiffSection.coe_zero, Pi.zero_apply, EmbeddingLike.map_eq_zero_iff]
  · simp only [ContMDiffSection.ext_iff, ContinuousLinearMap.ext_iff,
      smoothExteriorCodifferential_gaugePullback_apply covT hΘ u, ContMDiffSection.coe_zero,
      Pi.zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, zero_apply,
      EmbeddingLike.map_eq_zero_iff]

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
  have h := gaugePullback_mem_kuranishiThickening_iff hΘ covT u η
  simpa only [mem_gaugeStabilizer_iff.1 hu] using h

/-- **Gauge covariance of Kuranishi's operator.** For a gauge transformation `u`, Kuranishi's
operator `α ↦ (d_A^* d_A + ∇ d_A^*) α + d_A^* (½ [α ∧ α])` at the transformed connection
`A = u · Θ = Φ_{u⁻¹}^* Θ`, applied to `ρ(u) ∘ α`, is `ρ(u)` composed with the operator at `Θ`
applied to `α`. -/
theorem kuranishiOperator_clmApply_gaugeActionOneForm (u : gaugeGroup G P IB IG)
    (α : Cₛ^∞⟮IB; EB →L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace IB x →L[ℝ] AdjointBundle IG G P x⟯) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
      (hΘ.mpullback_gaugeMap u⁻¹.property) ⊤
    (covariantDerivative (F := AdjointModule IG G) (SmoothForm.mpullback (gaugeMap ↑u⁻¹)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)) Θ)).kuranishiOperator
        (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)) covT
        ((gaugeActionOneForm (AdjointModule IG G) u).clmApply α) =
      (gaugeActionOneForm (AdjointModule IG G) u).clmApply
        ((covariantDerivative (F := AdjointModule IG G) Θ).kuranishiOperator
          (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)) covT α) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G)
    (hΘ.mpullback_gaugeMap u⁻¹.property) ⊤
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  obtain ⟨η, rfl⟩ := adTensorialOneFormsEquivSection.surjective α
  rw [clmApply_gaugeActionOneForm_adTensorialOneFormsEquivSection,
    kuranishiOperator_adTensorialOneFormsEquivSection hβ (hΘ.mpullback_gaugeMap u⁻¹.property),
    kuranishiOperator_adTensorialOneFormsEquivSection hβ hΘ,
    adCurvature_add_gaugePullback_sub_adCurvature hβ hΘ u⁻¹ η]
  have hd := smoothExteriorCodifferential_gaugePullback_apply covT hΘ u⁻¹
    (adCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) -
      adCurvature hβ hΘ)
  have hs := smoothFormalAdjoint_gaugePullback_apply covT hΘ u⁻¹ η
  simp only [inv_inv] at hd hs
  -- The covariant derivative of the gauge transform of `d_Θ^* η`.
  set σ := (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint covT
    (adTensorialOneFormsEquivSection η)
  have hσ := fun x ↦ covariantDerivative_mpullback_gaugeMap_inv_gaugeAction hΘ u
    (σ := σ) (x := x) σ.mdifferentiableAt
  -- The covariant derivative of the transformed connection `u · Θ`.
  set D := covariantDerivative (F := AdjointModule IG G) (SmoothForm.mpullback (gaugeMap ↑u⁻¹)
    (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)) Θ)
  refine ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun X ↦ ?_
  have hc : D.smoothCovariantDerivative
      (D.smoothFormalAdjoint covT (adTensorialOneFormsEquivSection (gaugePullback u⁻¹ η))) x X =
      gaugeAction ℝ (AdjointModule IG G) x u
        ((covariantDerivative (F := AdjointModule IG G) Θ).smoothCovariantDerivative σ x X) := by
    rw [CovariantDerivative.smoothCovariantDerivative_apply,
      CovariantDerivative.smoothCovariantDerivative_apply, ← hσ, ← funext hs]
  simp only [clmApply_gaugeActionOneForm_apply_apply, ContMDiffSection.coe_add, Pi.add_apply,
    add_apply, hd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_add]
  exact congrArg (_ + ·) hc

/-- **Kuranishi's operator commutes with the stabilizer.** For a gauge transformation `u` with
`Φ_u^* Θ = Θ`, the operator `α ↦ (d_Θ^* d_Θ + ∇ d_Θ^*) α + d_Θ^* (½ [α ∧ α])` on `ad(P)`-valued
one-forms commutes with the gauge action `α ↦ ρ(u) ∘ α`. -/
theorem kuranishiOperator_clmApply_gaugeActionOneForm_of_mem_gaugeStabilizer
    {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer Θ)
    (α : Cₛ^∞⟮IB; EB →L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace IB x →L[ℝ] AdjointBundle IG G P x⟯) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiOperator
        (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)) covT
        ((gaugeActionOneForm (AdjointModule IG G) u).clmApply α) =
      (gaugeActionOneForm (AdjointModule IG G) u).clmApply
        ((covariantDerivative (F := AdjointModule IG G) Θ).kuranishiOperator
          (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)) covT α) := by
  have h := kuranishiOperator_clmApply_gaugeActionOneForm hΘ covT u α
  simpa only [mem_gaugeStabilizer_iff.1 (inv_mem hu)] using h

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

omit [FiniteDimensional ℝ EB] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB] in
/- The sections of the curvature forms of `Θ + η` and `Θ` agree exactly when the curvatures do. -/
private theorem toContMDiffSection_adCurvature_sub_eq_zero_iff (η : adTensorialForms G P IB IG 1) :
    (adTensorialFormsEquivAdjointBundleForms G P IB IG 2 (adCurvature hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)))).toContMDiffSection -
          (adTensorialFormsEquivAdjointBundleForms G P IB IG 2
            (adCurvature hβ hΘ)).toContMDiffSection = 0 ↔
      gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ := by
  rw [sub_eq_zero, toContMDiffSection_injective.eq_iff, EmbeddingLike.apply_eq_iff_eq,
    Subtype.ext_iff, coe_adCurvature, coe_adCurvature]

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
    smoothExteriorCovDeriv_add_wedgeOneSection_eq hβ hΘ,
    toContMDiffSection_adCurvature_sub_eq_zero_iff]

/-- **At a regular point of the curvature map the thickening has no obstruction.** Let `Θ` be a
connection form at which the derivative `d_Θ` of the curvature is onto the direction of the
central-curvature level, the space of the two-forms with exact central part. Then `η` lies in the
thickening exactly when `Θ + η` is in Coulomb gauge relative to `Θ` and has the curvature of `Θ`:
the orthogonality conditions of
`TauCeti.AssociatedBundle.smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff` hold on the
whole thickening. -/
theorem
    adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff_of_range_adCovariantExtDeriv_eq
    [CompactSpace G]
    (hreg : LinearMap.range (adCovariantExtDeriv hβ hΘ) =
      (adCenterExactForms G P IB IG 2).comap (adCenterProjection G P IB IG 2))
    (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    adTensorialOneFormsEquivSection η ∈
        (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening Q₀
          (leviCivitaConnection IB M) ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection IB M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  refine ⟨fun h ↦ ?_, fun h ↦
    ((smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff hβ hΘ η).1 h).1⟩
  obtain ⟨hη, hd⟩ := (adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff hβ hΘ _ η).1 h
  refine ⟨hη, ?_⟩
  have hΘη := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
  -- The difference of the curvatures is `d_Θ b` for some `b`, as `Θ` is regular.
  obtain ⟨b, hb⟩ : adCurvature hβ hΘη - adCurvature hβ hΘ ∈
      LinearMap.range (adCovariantExtDeriv hβ hΘ) :=
    hreg ▸ (mem_adCenterCurvatureLevel_iff_sub_mem hβ hΘ).1
      (adCurvature_mem_adCenterCurvatureLevel hβ hΘ hΘη)
  have hsec : (covariantDerivative (F := AdjointModule IG G) Θ).smoothExteriorCovDeriv
        (adTensorialOneFormsEquivSection b) =
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 2
        (adCurvature hβ hΘη)).toContMDiffSection -
          (adTensorialFormsEquivAdjointBundleForms G P IB IG 2
            (adCurvature hβ hΘ)).toContMDiffSection := by
    rw [smoothExteriorCovDeriv_adTensorialOneFormsEquivSection hβ hΘ, hb]
    exact (congrArg toContMDiffSection
      ((adTensorialFormsEquivAdjointBundleForms G P IB IG 2).toLinearMap.map_sub _ _)).trans
        (sub_toContMDiffSection _ _)
  -- It is also in the kernel of `d_Θ^*`, so it vanishes.
  have hzero := ((isMetricCompatible_covariantDerivative (F := AdjointModule IG G)
    hΘ).smoothExteriorCovDeriv_add_eq_zero_iff (ζ := 0) (by rwa [add_zero, hsec])).2
      fun ζ _ ↦ by simp
  rwa [add_zero, hsec, toContMDiffSection_adCurvature_sub_eq_zero_iff] at hzero

end ZeroLocus

section Chart

variable {κ : Type*} [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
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
(`TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff`). At these
`η` it is `η ↦ η + d_Θ^* ζ` for some smooth `ad(P)`-valued two-form `ζ` depending on `η`. The map
`φ` is equivariant for the stabilizer of `Θ` in the gauge group. -/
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
      (∀ u ∈ gaugeStabilizer Θ, ∀ a, φ (sobolevGaugeTransform hΘ B s u a) =
        sobolevGaugeTransform hΘ B s u (φ a)) ∧
      φ ⁻¹' (((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
          (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s)) =
        B.ofContMDiffSection s '' (covariantDerivative (F := AdjointModule IG G)
          Θ).kuranishiThickening Q₀ (leviCivitaConnection I₀ M) ∧
      ∀ α ∈ (covariantDerivative (F := AdjointModule IG G)
          Θ).kuranishiThickening Q₀ (leviCivitaConnection I₀ M),
        ∃ ζ, φ (B.ofContMDiffSection s α) = B.ofContMDiffSection s
          (α + (covariantDerivative (F := AdjointModule IG G) Θ).smoothExteriorCodifferential
            (leviCivitaConnection I₀ M) ζ) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hφτ, hφk⟩ := (isMetricCompatible_covariantDerivative
    hΘ).exists_openPartialHomeomorph_preimage_harmonicOneForms B Q₀
      (curvatureTensor_covariantDerivative_adjointModule_eq_zero hβ hΘ hcentral) hs
  refine ⟨φ, h0, hφ0, hφ', hφ, hφs, fun u hu a ↦ ?_, hφk⟩
  rw [sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s hu,
    sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s hu]
  exact hφτ _ (kuranishiOperator_clmApply_gaugeActionOneForm_of_mem_gaugeStabilizer hΘ _ hu) a

end Chart

section SobolevThickening

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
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
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  {ι : Type*} [Fintype ι]
  (B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/- The quadratic term `(a, b) ↦ ½ [a ∧ b]` of the curvature, on `ad(P)`-valued one-forms. -/
local notation "Q₀" => wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P I₀)

variable (s) in
/-- The space `ℋ¹_Θ` of harmonic `ad(P)`-valued one-forms, as a subspace of the Sobolev space
`H^s(T^*M ⊗ ad P)`. -/
def sobolevHarmonicOneForms : Submodule ℝ (B.sobolevSpace s) :=
  (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)).map
    (B.ofContMDiffSection s ∘ₗ adTensorialOneFormsEquivSection.toLinearMap)

/-- The elements of `ℋ¹_Θ` in `H^s` are the classes of harmonic tensorial one-forms. -/
theorem mem_sobolevHarmonicOneForms {a : B.sobolevSpace s} :
    a ∈ sobolevHarmonicOneForms hΘ B s ↔ ∃ η ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M),
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a :=
  Submodule.mem_map

/-- The class in `H^s` of a tensorial one-form is in `ℋ¹_Θ` if and only if the form is harmonic. -/
@[simp]
theorem ofContMDiffSection_mem_sobolevHarmonicOneForms_iff {η : adTensorialForms G P I₀ IG 1} :
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ sobolevHarmonicOneForms hΘ B s ↔
      η ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) := by
  rw [mem_sobolevHarmonicOneForms]
  refine ⟨?_, fun h ↦ ⟨η, h, rfl⟩⟩
  rintro ⟨η', hη', h⟩
  rwa [← adTensorialOneFormsEquivSection.injective (B.ofContMDiffSection_injective s h)]

/-- `ℋ¹_Θ` in `H^s` is the image of the harmonic sections of `T^*M ⊗ ad P`, the form in which it
appears in Kuranishi's chart
(`TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`). -/
theorem sobolevHarmonicOneForms_eq_map_harmonicOneForms :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    sobolevHarmonicOneForms hΘ B s = ((covariantDerivative (F := AdjointModule IG G)
      Θ).harmonicOneForms (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  ext a
  simp only [mem_sobolevHarmonicOneForms, Submodule.mem_map,
    ← adTensorialOneFormsEquivSection_mem_harmonicOneForms_iff,
    adTensorialOneFormsEquivSection.surjective.exists]

instance : FiniteDimensional ℝ (sobolevHarmonicOneForms hΘ B s) :=
  have := finiteDimensional_adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)
  Module.Finite.map _ _

variable (s) in
/-- The harmonic tensorial one-forms are isomorphic to `ℋ¹_Θ` in `H^s`, by taking their classes in
`H^s`. -/
def adHarmonicOneFormsEquivSobolev :
    adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ≃ₗ[ℝ] sobolevHarmonicOneForms hΘ B s :=
  Submodule.equivMapOfInjective
    (B.ofContMDiffSection s ∘ₗ adTensorialOneFormsEquivSection.toLinearMap)
    ((B.ofContMDiffSection_injective s).comp adTensorialOneFormsEquivSection.injective) _

/-- The isomorphism `adHarmonicOneFormsEquivSobolev` sends a harmonic one-form to its class in
`H^s`. -/
@[simp]
theorem coe_adHarmonicOneFormsEquivSobolev_apply
    (η : adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)) :
    (adHarmonicOneFormsEquivSobolev hΘ B s η : B.sobolevSpace s) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η.val) :=
  Submodule.coe_equivMapOfInjective_apply _ _ _ η

variable (s) in
/-- Kuranishi's thickening at `Θ`, the set of smooth one-forms `η` with `d_Θ^* η = 0` and
`d_Θ^* (F_{Θ + η} - F_Θ) = 0`, as a subset of the Sobolev space `H^s(T^*M ⊗ ad P)`. -/
def sobolevKuranishiThickening : Set (B.sobolevSpace s) :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  B.ofContMDiffSection s '' (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening Q₀
    (leviCivitaConnection I₀ M)

/-- The elements of the thickening in `H^s` are the classes of the smooth sections in the
thickening. -/
theorem mem_sobolevKuranishiThickening {a : B.sobolevSpace s} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    a ∈ sobolevKuranishiThickening hΘ B s ↔ ∃ τ ∈ (covariantDerivative (F := AdjointModule IG G)
      Θ).kuranishiThickening Q₀ (leviCivitaConnection I₀ M), B.ofContMDiffSection s τ = a :=
  .rfl

/-- The class in `H^s` of a tensorial one-form is in the thickening if and only if the form is. -/
@[simp]
theorem ofContMDiffSection_mem_sobolevKuranishiThickening_iff {η : adTensorialForms G P I₀ IG 1} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ sobolevKuranishiThickening hΘ B s ↔
      adTensorialOneFormsEquivSection η ∈ (covariantDerivative (F := AdjointModule IG G)
        Θ).kuranishiThickening Q₀ (leviCivitaConnection I₀ M) :=
  (B.ofContMDiffSection_injective s).mem_set_image

variable {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

variable [IG.Boundaryless] in
/-- The one-parameter groups of gauge transformations generated by parallel sections preserve the
thickening in `H^s`. -/
theorem ofContMDiffSection_expGaugeTransform_smul_mem_sobolevKuranishiThickening
    {ξ : adTensorialForms G P I₀ IG 0} (hξ : adCovariantDeriv hβ hΘ ξ = 0)
    {η : adTensorialForms G P I₀ IG 1} (t : ℝ)
    (hη : B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
      sobolevKuranishiThickening hΘ B s) :
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection (expGaugeTransform hΘ (t • ξ) η)) ∈
      sobolevKuranishiThickening hΘ B s := by
  rw [ofContMDiffSection_mem_sobolevKuranishiThickening_iff] at hη ⊢
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  let u : gaugeGroup G P I₀ IG :=
    ⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 (t • ξ).property)⟩
  have hsmul (y : ManifoldTotalSpace G P) : (t • ξ).val.val y 0 = t • ξ.val.val y 0 := by
    rw [Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply]
  have hu' : u = ⟨_, mulInvariantExp_mem_gaugeGroup ((mem_adTensorialForms.1 ξ.property).smul t)⟩ :=
    Subtype.ext (funext fun y ↦ congrArg (mulInvariantExp (I := IG) (G := G)) (hsmul y))
  have hu : u ∈ gaugeStabilizer Θ := hu' ▸
    (IsConnectionForm.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv
      hβ hΘ ξ).2 (LinearMap.mem_ker.2 hξ) t
  -- Since `u = exp (t ξ)` fixes `Θ`, the transform of `Θ + η` by `u` is `Θ + Φ_u^* η`.
  have h : expGaugeTransform hΘ (t • ξ) η = gaugePullback u η := Subtype.ext <| by
    rw [coe_expGaugeTransform, coe_gaugePullback, map_add, mem_gaugeStabilizer_iff.1 hu,
      add_sub_cancel_left]
  rw [h]
  exact (gaugePullback_mem_kuranishiThickening_iff_of_mem_gaugeStabilizer hΘ _ hu η).2 hη

end SobolevThickening

end TauCeti.AssociatedBundle
