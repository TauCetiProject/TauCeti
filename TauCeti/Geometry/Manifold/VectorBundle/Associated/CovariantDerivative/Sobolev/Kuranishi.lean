/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.Coulomb.Kuranishi
import TauCeti.Geometry.Lie.FundamentalVectorField.Adjoint
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric

/-!
# Kuranishi's local model of connections with prescribed central curvature

Let `P` be a principal `G`-bundle over a compact Riemannian manifold `M`, with an `Ad`-invariant
inner product on the Lie algebra `𝔤`, and let `Θ` be a smooth connection form on `P` whose curvature
is central: `[F_Θ (u, v), z] = 0` for all `z ∈ 𝔤`. Flat connections are the main case, and over a
surface the central Yang–Mills connections are another. The connections `Θ + η` in Coulomb gauge
relative to `Θ` with the same curvature solve

`d_Θ^* η = 0`,  `F_{Θ + η} - F_Θ = d_Θ η + ½ [η ∧ η] = 0`.

The connection which `Θ` induces on `ad(P)` is flat, since `F_Θ` acts on `ad(P)` by the bracket. So
the results on `CovariantDerivative.kuranishiThickening` apply. The connections with `d_Θ^* η = 0`
and `d_Θ^* (F_{Θ + η} - F_Θ) = 0` form, near `Θ`, an analytic submanifold of the connections of
class `H^s` modelled on the finite-dimensional space of harmonic `ad(P)`-valued one-forms, and in it
the connections with curvature `F_Θ` are cut out by the vanishing of the pairings of `½ [η ∧ η]`
with the `ad(P)`-valued two-forms `ζ` with `d_Θ^* ζ = 0`.

## Main results

* `TauCeti.AssociatedBundle.curvatureTensor_covariantDerivative_adjointModule_eq_zero`: a connection
  form with central curvature induces a flat connection on `ad(P)`.
* `TauCeti.AssociatedBundle.smoothExteriorCovDeriv_add_wedgeOneSection_eq`:
  `d_Θ η + ½ [η ∧ η] = F_{Θ + η} - F_Θ` for smooth sections on the base.
* `TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff`: the
  thickening in terms of the curvature of `Θ + η`.
* `TauCeti.AssociatedBundle.exists_openPartialHomeomorph_preimage_harmonicOneForms`: Kuranishi's
  chart of the thickening.
* `TauCeti.AssociatedBundle.gaugeCurvature_add_eq_iff_mem_kuranishiThickening`: the connections with
  curvature `F_Θ` in the thickening.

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

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm

/-- Addition of continuous linear maps is continuous. This shortcut is needed for the module
structure on fibrewise bilinear maps, the search for which otherwise exceeds its limit. -/
local instance continuousAddContinuousLinearMapAssociatedKuranishi {V W : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] : ContinuousAdd (V →L[ℝ] W) :=
  IsTopologicalAddGroup.toContinuousAdd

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

include hβ in
/-- **A connection with central curvature is flat on the adjoint bundle.** If the values of the
curvature `F_Θ` commute with `𝔤`, then the covariant derivative which `Θ` induces on `ad(P)` has
zero curvature. In particular this holds if `F_Θ = 0`. -/
theorem curvatureTensor_covariantDerivative_adjointModule_eq_zero
    (hcentral : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) (x : M) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).curvatureTensor x = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have := fun y ↦ nonempty_fiber_of_nonempty G P y
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  ext u v w
  obtain ⟨z, rfl⟩ := (mk_bijective (G := G) (F := AdjointModule IG G)
    ((trivializationAt G P x).symm x 1)).2 w
  obtain ⟨z, rfl⟩ := (AdjointModule.of (I := IG) (G := G)).surjective z
  rw [curvatureTensor_covariantDerivative_mk hβ hΘ]
  refine (congrArg (mk G _) ((AdjointModule.fundamentalLinearMap_of hβ _ z).trans ?_)).trans
    (mk_zero _)
  rw [mpullback_apply]
  exact (congrArg _ (hcentral _ _ z)).trans (map_zero _)

variable [IB.Boundaryless] [IG.Boundaryless]

/-- **The curvature of `Θ + η` relative to that of `Θ`**: `d_Θ η + ½ [η ∧ η] = F_{Θ + η} - F_Θ`, as
smooth `ad(P)`-valued two-forms on the base. -/
theorem smoothExteriorCovDeriv_add_wedgeOneSection_eq (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothExteriorCovDeriv
        (adTensorialOneFormsEquivSection η) +
      ((wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)).clmApply
        (adTensorialOneFormsEquivSection η)).clmApply (adTensorialOneFormsEquivSection η) =
    (adTensorialFormsEquivAdjointBundleForms G P IB IG 2 (adCurvature hβ
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)))).toContMDiffSection -
        (adTensorialFormsEquivAdjointBundleForms G P IB IG 2
          (adCurvature hβ hΘ)).toContMDiffSection := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  refine eq_sub_of_add_eq' (ContMDiffSection.ext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = ![u, v] :=
    ⟨w 0, w 1, funext fun i ↦ by fin_cases i <;> rfl⟩
  simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply,
    toContMDiffSection_apply, CovariantDerivative.smoothExteriorCovDeriv_apply,
    degreeOneEquiv_symm_adTensorialOneFormsEquivSection]
  refine .trans ?_
    (adTensorialFormsEquivAdjointBundleForms_adCurvature_add_apply hβ hΘ η x u v).symm
  rw [add_assoc]
  simp [smul_sub, adTensorialOneFormsEquivSection_apply_apply]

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

end Curvature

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

local instance instIsContinuousRiemannianBundleTangentSpaceAssociatedKuranishi :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceAssociatedKuranishi :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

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

variable [IG.Boundaryless]

include hβ in
/-- **The connections with the curvature of `Θ` in the thickening.** A connection `Θ + η` in Coulomb
gauge relative to `Θ` has the curvature `F_{Θ + η} = F_Θ` if and only if `η` lies in the thickening
and `½ [η ∧ η]` is `L²`-orthogonal to every `ad(P)`-valued two-form `ζ` with `d_Θ^* ζ = 0`. If `Θ`
is flat, these are the flat connections in the slice. -/
theorem gaugeCurvature_add_eq_iff_mem_kuranishiThickening [MeasurableSpace M] [BorelSpace M]
    (η : adTensorialForms G P I₀ IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ ↔
      adTensorialOneFormsEquivSection η ∈ (covariantDerivative (F := AdjointModule IG G)
          Θ).kuranishiThickening Q₀ (leviCivitaConnection I₀ M) ∧
        ∀ ζ, (covariantDerivative (F := AdjointModule IG G) Θ).smoothExteriorCodifferential
            (leviCivitaConnection I₀ M) ζ = 0 →
          ∫ x, valuedFormInner (TangentSpace I₀ x) (AdjointBundle IG G P x) 2 (ζ x)
            (((ContMDiffSection.clmApply Q₀ (adTensorialOneFormsEquivSection η)).clmApply
              (adTensorialOneFormsEquivSection η)) x) ∂riemannianVolume I₀ M = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [← (isMetricCompatible_covariantDerivative
      hΘ).coulomb_eq_zero_iff_mem_kuranishiThickening,
    smoothExteriorCovDeriv_add_wedgeOneSection_eq hβ hΘ, sub_eq_zero,
    toContMDiffSection_injective.eq_iff, EmbeddingLike.apply_eq_iff_eq]
  exact and_congr_right fun _ ↦
    (Subtype.ext_iff.trans (by rw [coe_adCurvature, coe_adCurvature])).symm

end Chart

end TauCeti.AssociatedBundle
