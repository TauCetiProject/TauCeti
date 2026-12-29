/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Residual
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Harmonic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel
public import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.DeRham.Period.SurfaceGroup
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.TopCohomology
import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.GroupCohomology.SurfaceGroup
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.CenterProjection
import TauCeti.Geometry.Symplectic.AtiyahBott.RegularLevel

/-!
# The local model of the moduli space at a regular connection

Let `P → Σ` be a principal `K`-bundle over a closed oriented surface, `K` a compact Lie group with
Lie algebra `𝔨 = 𝔷 ⊕ 𝔨_ss`, and let `Θ` be a connection form on `P` with central curvature, for
instance a flat one. Kuranishi's method describes the connections `Θ + η` in Coulomb gauge relative
to `Θ`, `d_Θ^* η = 0`, with the curvature of `Θ`, as the zero locus of finitely many equations in a
smooth finite-dimensional space, the thickening, whose tangent space at `0` is the space of harmonic
one-forms.

This file shows that at a point of the regular semisimple locus, `H⁰_Θ(𝔨_ss, P) = 0`, these
equations hold on the whole thickening. Over a surface such a point is a regular point of the
curvature map, by
`TauCeti.PrincipalBundle.range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff`, and at a
regular point over a base of any dimension the equations hold on the whole thickening
(`adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff_of_range_adCovariantExtDeriv_eq`, in
the namespace `TauCeti.AssociatedBundle`).

So the connections in Coulomb gauge relative to `Θ` with the curvature of `Θ` form a smooth manifold
near `Θ`, modelled on the harmonic one-forms, a space isomorphic to `H¹_Θ(Σ; ad P)`
(`TauCeti.AssociatedBundle.adHarmonicOneFormsEquiv`). If `Σ` is connected of genus `g`, this space
has dimension `(2g - 2) dim 𝔨 + 2 dim H⁰(Σ; 𝔷_P)`. Every connection near `Θ` with the curvature of
`Θ` is gauge equivalent to one of them. Over a connected surface, the residual gauge group, the
stabilizer of `Θ` modulo the ineffective kernel, is finite
(`TauCeti.PrincipalBundle.range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff_finiteIndex`).
That two connections of the slice near `Θ` are gauge equivalent only if the stabilizer of `Θ`
relates them is not proved here.

## Main results

All in the namespace `TauCeti.AssociatedBundle`.

* `adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff_of_adDerivedCohomologyZero_eq_bot`:
  over a closed oriented surface with `H⁰_Θ(𝔨_ss, P) = 0`, the thickening consists of the
  connections in Coulomb gauge with the curvature of `Θ`.
* `exists_openPartialHomeomorph_preimage_harmonicOneForms_of_adDerivedCohomologyZero_eq_bot`: the
  chart of these connections by harmonic one-forms, and its completeness up to gauge.
* `finrank_harmonicOneForms_add_two_mul_finrank_of_adDerivedCohomologyZero_eq_bot`: its dimension.
* `finrank_adHarmonicOneForms_add_eq`,
  `finrank_adHarmonicOneForms_inf_ker_adCenterProjection_add_eq`: when the adjoint action fixes the
  centre, the harmonic one-forms have dimension `(2g - 2) dim 𝔨 + 2 dim 𝔷`, and those without
  central part have dimension `(2g - 2) dim 𝔨_ss`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2 and Theorem 2.33.
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6.
-/

public section

noncomputable section

open Bundle Filter Module TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The thickening on the regular semisimple locus -/

section Regular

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
/-- **On the regular semisimple locus the thickening has no obstruction.** Let `Θ` be a connection
form with central curvature on a principal bundle over a closed oriented surface, with compact
structure group, and suppose that `H⁰_Θ(𝔨_ss, P) = 0`. Then `η` lies in the thickening exactly when
`Θ + η` is in Coulomb gauge relative to `Θ` and has the curvature of `Θ`. -/
theorem
    adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff_of_adDerivedCohomologyZero_eq_bot
    [CompactSpace G] (o : Manifold.Orientation IB M (Fin 2))
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥) (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    adTensorialOneFormsEquivSection η ∈
        (covariantDerivative (F := AdjointModule IG G) Θ).kuranishiThickening Q₀
          (leviCivitaConnection IB M) ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection IB M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ :=
  adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff_of_range_adCovariantExtDeriv_eq hβ hΘ
    ((range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff hβ o hΘ hF).2 hss) η

end Regular

/-! ### The chart and its dimension -/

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

/-- **The local model at a point of the regular semisimple locus.** Let `Θ` be a connection form
with central curvature on a principal bundle `P` over a closed oriented Riemannian surface, whose
structure group is compact with an `Ad`-invariant inner product on its Lie algebra, and suppose that
`H⁰_Θ(𝔨_ss, P) = 0`. For `s > 1` there is a local homeomorphism `φ` of the space of `ad(P)`-valued
one-forms of class `H^s` at `0`, analytic with analytic inverse and tangent to the identity, with
the following properties.

* The preimage under `φ` of the finite-dimensional space of harmonic one-forms is the set of the
  smooth `η` such that `Θ + η` is in Coulomb gauge relative to `Θ` and has the curvature of `Θ`. So
  these connections form an analytic submanifold near `Θ`, and `φ` is a chart of it.
* Every smooth connection `Θ + ζ` with the curvature of `Θ` and `ζ` small in `H^s` is gauge
  equivalent to a connection `Θ + η` in this chart.

If `Θ` is flat, the connections in the chart are the flat connections near `Θ` in Coulomb gauge
relative to `Θ`. This is the surface case of
`exists_openPartialHomeomorph_preimage_harmonicOneForms_of_range_adCovariantExtDeriv_eq`. -/
theorem exists_openPartialHomeomorph_preimage_harmonicOneForms_of_adDerivedCohomologyZero_eq_bot
    [CompactSpace G] (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2))
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥)
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {s : ℝ} (hs : 1 < s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ φ : OpenPartialHomeomorph (B.sobolevSpace s) (B.sobolevSpace s),
      0 ∈ φ.source ∧ φ 0 = 0 ∧ HasStrictFDerivAt φ (.id ℝ (B.sobolevSpace s)) 0 ∧
      ContDiff ℝ ω φ ∧ ContDiffOn ℝ ω φ.symm φ.target ∧
      φ ⁻¹' (((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
          (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s)) =
        (fun η : adTensorialForms G P I₀ IG 1 ↦
            B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
          {η | (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
              (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
            gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ} ∧
      ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms G P I₀ IG 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
        gaugeCurvature β (Θ + (ζ : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ →
        ∃ η : adTensorialForms G P I₀ IG 1,
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ φ.source ∧
          φ (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ∈
            ((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
              (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s) ∧
          Θ + (η : SmoothForm _ _ EG 1) ∈
            MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + (ζ : SmoothForm _ _ EG 1)) := by
  have hs' : finrank ℝ (CoordinateSpace n) < 2 * s := by
    have hn : (finrank ℝ (CoordinateSpace n) : ℝ) = 2 := by
      rw [← o.card_eq, Fintype.card_fin, Nat.cast_ofNat]
    linarith
  exact exists_openPartialHomeomorph_preimage_harmonicOneForms_of_range_adCovariantExtDeriv_eq
    hβ hΘ hF ((range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff hβ o hΘ hF).2 hss) B hs'

end Chart

section Dimension

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

/-- **The dimension of the local model.** Over a closed connected oriented Riemannian surface of
genus `g`, at a connection form `Θ` with central curvature and `H⁰_Θ(𝔨_ss, P) = 0`, the space
`ℋ¹_Θ` of harmonic one-forms on which
`exists_openPartialHomeomorph_preimage_harmonicOneForms_of_adDerivedCohomologyZero_eq_bot`
models the connections with the curvature of `Θ` has dimension
`(2g - 2) dim 𝔨 + 2 dim H⁰(Σ; 𝔷_P)`, stated here without subtraction. The surface enters through an
isomorphism of its fundamental group with the surface group of genus `g`. -/
theorem finrank_harmonicOneForms_add_two_mul_finrank_of_adDerivedCohomologyZero_eq_bot
    {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
    [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [PathConnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    {EG : Type} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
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
    (hΘ : IsConnectionForm Θ) (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥) {b₀ : M} {g : ℕ}
    (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup M b₀) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    finrank ℝ ((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
          (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M)) + 2 * finrank ℝ EG =
      2 * g * finrank ℝ EG +
        2 * finrank ℝ (adCenterClosedForms G P 𝓘(ℝ, CoordinateSpace n) IG 0) := by
  rw [finrank_harmonicOneForms_eq_finrank_adCohomologyOne hβ hΘ hF,
    adCohomologyOne.finrank_add_two_mul_finrank_of_orientable_of_compactSpace hβ hΘ hF e,
    (ker_adCovariantDeriv_eq_adCenterClosedForms_zero_iff hβ hΘ).2 hss]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [PathConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EG : Type} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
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

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **The dimension of the local model when the adjoint action fixes the centre**, for instance for
a connected structure group. Over a closed connected oriented Riemannian surface of genus `g`, at a
connection form `Θ` with central curvature and `H⁰_Θ(𝔨_ss, P) = 0`, the harmonic one-forms have
dimension `(2g - 2) dim 𝔨 + 2 dim 𝔷`, stated here without subtraction. -/
theorem finrank_adHarmonicOneForms_add_eq (o : Manifold.Orientation I₀ M (Fin 2))
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥)
    (hZ : ∀ (u : G), ∀ X ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G),
      Lie.adjointContinuousLinearMap (I := IG) u X = X)
    {b₀ : M} {g : ℕ} (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup M b₀) :
    finrank ℝ (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)) + 2 * finrank ℝ EG =
      2 * g * finrank ℝ EG + 2 * finrank ℝ (Lie.centerSubmodule IG G) := by
  have h₀ : finrank ℝ (adCenterClosedForms G P I₀ IG 0) =
      finrank ℝ (Lie.centerSubmodule IG G) := by
    rw [← adCenterCohomology.finrank_top_eq_finrank_adCenterClosedForms_zero o,
      finrank_adCenterCohomology P I₀ hZ, finrank_deRhamCohomology_top o, mul_one]
  have h := adCohomologyOne.finrank_add_two_mul_finrank_of_orientable_of_compactSpace hβ hΘ hF e
  rwa [(ker_adCovariantDeriv_eq_adCenterClosedForms_zero_iff hβ hΘ).2 hss, h₀,
    ← (adHarmonicOneFormsEquiv hβ hΘ hF).finrank_eq] at h

/-- **The dimension of the local model with fixed central part.** In the setting of
`finrank_adHarmonicOneForms_add_eq`, the harmonic one-forms without central part have dimension
`(2g - 2) (dim 𝔨 - dim 𝔷)`, stated here without subtraction. -/
theorem finrank_adHarmonicOneForms_inf_ker_adCenterProjection_add_eq
    (o : Manifold.Orientation I₀ M (Fin 2))
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥)
    (hZ : ∀ (u : G), ∀ X ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G),
      Lie.adjointContinuousLinearMap (I := IG) u X = X)
    {b₀ : M} {g : ℕ} (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup M b₀) :
    finrank ℝ (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ⊓
        LinearMap.ker (adCenterProjection G P I₀ IG 1) :) + 2 * finrank ℝ EG +
          2 * g * finrank ℝ (Lie.centerSubmodule IG G) =
      2 * g * finrank ℝ EG + 2 * finrank ℝ (Lie.centerSubmodule IG G) := by
  have := finiteDimensional_adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)
  have := (adHarmonicOneFormsEquiv hβ hΘ hF).finiteDimensional
  rw [← finrank_adHarmonicOneForms_add_eq hβ hΘ o hF hss hZ e,
    (adHarmonicOneFormsEquiv hβ hΘ hF).finrank_eq, finrank_adCohomologyOne_eq_mul_add hβ hΘ hZ,
    finrank_deRhamCohomology_one_of_mulEquiv_orientable I₀ e,
    finrank_adHarmonicOneForms_inf_ker_adCenterProjection hβ hΘ hF]
  ring

end Dimension

end TauCeti.AssociatedBundle
