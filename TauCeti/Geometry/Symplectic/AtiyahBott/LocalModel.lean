/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Residual
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Level
import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.GroupCohomology.SurfaceGroup
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.GaugeRegularity
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.WeaklyFlat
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
equations hold on the whole thickening. For `η` in the thickening, `R = F_{Θ + η} - F_Θ` satisfies
`d_Θ^* R = 0`. The central part of `R` is an exact central form, as for the curvatures of any two
connections. At a regular point every such form is `d_Θ b` for some `b`, by
`TauCeti.PrincipalBundle.range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff`, and a form in
the image of `d_Θ` and in the kernel of `d_Θ^*` vanishes.

So the connections in Coulomb gauge relative to `Θ` with the curvature of `Θ` form a smooth manifold
near `Θ`, modelled on the harmonic one-forms, a space isomorphic to `H¹_Θ(Σ; ad P)` of dimension
`(2g - 2) dim 𝔨 + 2 dim H⁰(Σ; 𝔷_P)`. Every connection near `Θ` with the curvature of `Θ` is gauge
equivalent to one of them. The residual gauge group, the stabilizer of `Θ` modulo the ineffective
kernel, is finite
(`TauCeti.PrincipalBundle.range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff_finiteIndex`).
That two connections of the slice near `Θ` are gauge equivalent only if the stabilizer of `Θ`
relates them is not proved here.

## Main results

All in the namespace `TauCeti.AssociatedBundle`.

* `mem_kuranishiThickening_iff_of_range_eq`: where the curvature map is regular, the thickening
  consists of the connections in Coulomb gauge with the curvature of `Θ`. The base may have any
  dimension.
* `mem_kuranishiThickening_iff_of_adDerivedCohomologyZero_eq_bot`: the same over a closed oriented
  surface when `H⁰_Θ(𝔨_ss, P) = 0`.
* `eventually_exists_mem_orbit_gaugeGroup_and_smoothFormalAdjoint_eq_zero`: every connection near
  `Θ` with the curvature of `Θ` is gauge equivalent to one in Coulomb gauge relative to `Θ`.
* `exists_openPartialHomeomorph_preimage_harmonicOneForms_of_adDerivedCohomologyZero_eq_bot`: the
  chart of these connections by harmonic one-forms, and its completeness up to gauge.
* `finrank_harmonicOneForms_eq_finrank_adCohomologyOne` and
  `finrank_harmonicOneForms_add_two_mul_finrank_of_adDerivedCohomologyZero_eq_bot`: its dimension.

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

/-! ### Regular points of the curvature map -/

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

omit [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : M ↦ TangentSpace IB x)]
  [IsIsometricSMul G (AdjointModule IG G)] in
/-- On the section of a tensorial one-form `b`, the exterior covariant derivative of the connection
which `Θ` induces on `ad(P)` is the section of `d_Θ b`. -/
private theorem smoothExteriorCovDeriv_equivSection (b : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothExteriorCovDeriv
        (adTensorialOneFormsEquivSection b) =
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 2
        (adCovariantExtDeriv hβ hΘ b)).toContMDiffSection := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  refine ContMDiffSection.ext fun x ↦ ?_
  rw [CovariantDerivative.smoothExteriorCovDeriv_apply,
    degreeOneEquiv_symm_adTensorialOneFormsEquivSection,
    exteriorCovDerivOne_adTensorialFormsEquivAdjointBundleForms hβ hΘ, toContMDiffSection_apply]

/-- **At a regular point of the curvature map the thickening has no obstruction.** Let `Θ` be a
connection form at which the derivative `d_Θ` of the curvature is onto the direction of the
central-curvature level, the space of the two-forms with exact central part. Then `η` lies in the
thickening exactly when `Θ + η` is in Coulomb gauge relative to `Θ` and has the curvature of `Θ`:
the orthogonality conditions of
`TauCeti.AssociatedBundle.smoothFormalAdjoint_eq_zero_and_gaugeCurvature_add_eq_iff` hold on the
whole thickening. -/
theorem mem_kuranishiThickening_iff_of_range_eq [CompactSpace G]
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
    rw [smoothExteriorCovDeriv_equivSection hβ hΘ, hb]
    simp only [← SmoothBundleForm.toContMDiffSectionEquiv_apply]
    exact LinearMap.map_sub ((adTensorialFormsEquivAdjointBundleForms G P IB IG 2).trans
      (toContMDiffSectionEquiv IB _ _ 2)).toLinearMap _ _
  -- It is also in the kernel of `d_Θ^*`, so it vanishes.
  rw [← hsec] at hd
  have hzero := ((isMetricCompatible_covariantDerivative (F := AdjointModule IG G)
    hΘ).smoothExteriorCovDeriv_add_eq_zero_iff (ζ := 0) (by rwa [add_zero])).2 fun ζ _ ↦ by simp
  rw [add_zero, hsec, sub_eq_zero, toContMDiffSection_injective.eq_iff,
    EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff, coe_adCurvature, coe_adCurvature] at hzero
  exact hzero

include hβ in
/-- **On the regular semisimple locus the thickening has no obstruction.** Let `Θ` be a connection
form with central curvature on a principal bundle over a closed oriented surface, with compact
structure group, and suppose that `H⁰_Θ(𝔨_ss, P) = 0`. Then `η` lies in the thickening exactly when
`Θ + η` is in Coulomb gauge relative to `Θ` and has the curvature of `Θ`. -/
theorem mem_kuranishiThickening_iff_of_adDerivedCohomologyZero_eq_bot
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
  mem_kuranishiThickening_iff_of_range_eq hβ hΘ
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

include hβ in
/-- **Completeness of the Coulomb slice up to smooth gauge transformations.** Let `Θ` be a
connection form with central curvature over a compact Riemannian manifold `M`, and `dim M < 2 s`.
Every smooth connection `Θ + ζ` with the curvature of `Θ` and `ζ` small in `H^s` is gauge equivalent
to a smooth connection `Θ + η` with the curvature of `Θ`, with `η` small in `H^s` and in Coulomb
gauge relative to `Θ`. -/
theorem eventually_exists_mem_orbit_gaugeGroup_and_smoothFormalAdjoint_eq_zero
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {s : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {V : Set (B.sobolevSpace s)}
    (hV : V ∈ 𝓝 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms G P I₀ IG 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
      gaugeCurvature β (Θ + (ζ : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ →
      ∃ η : adTensorialForms G P I₀ IG 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ V ∧
        (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ ∧
        Θ + (η : SmoothForm _ _ EG 1) ∈
          MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + (ζ : SmoothForm _ _ EG 1)) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := I₀) (F := AdjointModule IG G →L[ℝ] ℝ)
    (V := fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle I₀ M x)
  obtain ⟨_, ⟨C⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (V := fun x : M ↦ (TangentSpace I₀ x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x)
      →L[ℝ] DensityBundle I₀ M x)
  have ht : s - 1 + 1 ≤ s := (sub_add_cancel s 1).le
  filter_upwards [eventually_exists_sobolevGaugeExp_eq_ofContMDiffSection_of_sobolevCurvature_eq
    hβ hΘ A B C hs ht (ζ := adCurvature hβ hΘ) (by simpa only [coe_adCurvature] using hF)
    univ_mem hV] with a ha ζ hζa hζ
  subst hζa
  obtain ⟨ξ, -, η, hξ, hηV, hη, hηF⟩ := ha
    ((sobolevCurvature_ofContMDiffSection_eq_iff hβ hΘ B C hs ht ζ _).2
      (hζ.trans (coe_adCurvature hβ hΘ).symm))
  exact ⟨η, hηV, hη, hηF.trans (coe_adCurvature hβ hΘ),
    mem_orbit_gaugeGroup_of_foldl_sobolevGaugeExp_eq A B hΘ hs (L := [ξ]) hξ⟩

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

If `Θ` is flat, these are the flat connections near `Θ`. -/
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
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have hs' : finrank ℝ (CoordinateSpace n) < 2 * s := by
    have hn : (finrank ℝ (CoordinateSpace n) : ℝ) = 2 := by
      rw [← o.card_eq, Fintype.card_fin, Nat.cast_ofNat]
    linarith
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hφk⟩ :=
    exists_openPartialHomeomorph_preimage_harmonicOneForms hβ hΘ hF B hs'
  have hpre : φ ⁻¹' (((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
      (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s)) =
      (fun η : adTensorialForms G P I₀ IG 1 ↦
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) ''
        {η | (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
            (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
          gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ} := by
    ext a
    rw [hφk, Set.mem_image, Set.mem_image, adTensorialOneFormsEquivSection.surjective.exists]
    exact exists_congr fun η ↦ and_congr_left fun _ ↦
      mem_kuranishiThickening_iff_of_adDerivedCohomologyZero_eq_bot
        hβ hΘ o hF hss η
  refine ⟨φ, h0, hφ0, hφ', hφ, hφs, hpre, ?_⟩
  filter_upwards [eventually_exists_mem_orbit_gaugeGroup_and_smoothFormalAdjoint_eq_zero hβ hΘ hF B
    hs' (φ.open_source.mem_nhds h0)] with a ha ζ hζa hζ
  obtain ⟨η, hηs, hη, hηF, horb⟩ := ha ζ hζa hζ
  exact ⟨η, hηs, hpre.ge ⟨η, ⟨hη, hηF⟩, rfl⟩, horb⟩

/-- **The space of harmonic one-forms has the dimension of `H¹_Θ`**: over a compact Riemannian
manifold, the harmonic one-forms of a connection form `Θ` with central curvature have the dimension
of the first cohomology `H¹_Θ(M; ad P)` of its deformation complex, as every class contains exactly
one harmonic one-form. -/
theorem finrank_harmonicOneForms_eq_finrank_adCohomologyOne
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    finrank ℝ ((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
        (leviCivitaConnection I₀ M)) = finrank ℝ (adCohomologyOne hβ hΘ) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have hsplit := (isMetricCompatible_covariantDerivative (F := AdjointModule IG G)
    hΘ).isCompl_range_ker_smoothCovariantDerivative
  have hclosed (b : adTensorialForms G P I₀ IG 1) :
      (covariantDerivative (F := AdjointModule IG G) Θ).smoothExteriorCovDeriv
        (adTensorialOneFormsEquivSection b) = 0 ↔ adCovariantExtDeriv hβ hΘ b = 0 := by
    rw [smoothExteriorCovDeriv_equivSection hβ hΘ, ← toContMDiffSectionEquiv_apply]
    exact (LinearEquiv.map_eq_zero_iff _).trans (LinearEquiv.map_eq_zero_iff _)
  -- The class of a harmonic one-form.
  let T : (covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
      (leviCivitaConnection I₀ M) →ₗ[ℝ] LinearMap.ker (adCovariantExtDeriv hβ hΘ) :=
    (adTensorialOneFormsEquivSection.symm.toLinearMap.comp (Submodule.subtype _)).codRestrict _
      fun h ↦ LinearMap.mem_ker.2 <| (hclosed _).1 <| by
        simpa using (CovariantDerivative.mem_harmonicOneForms.1 h.property).2
  refine (LinearEquiv.ofBijective ((adCohomologyOne.mk hβ hΘ).comp T)
    ⟨LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun h hh ↦ ?_), fun c ↦ ?_⟩).finrank_eq
  · obtain ⟨ξ, hξ⟩ := (adCohomologyOne.mk_eq_zero_iff hβ hΘ _).1 hh
    refine Subtype.ext (Submodule.disjoint_def.1 hsplit.disjoint _
      ⟨adTensorialZeroFormsEquivSection ξ, ?_⟩
      (CovariantDerivative.mem_harmonicOneForms.1 h.property).1)
    rw [smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ, hξ]
    exact adTensorialOneFormsEquivSection.apply_symm_apply _
  · obtain ⟨b, rfl⟩ := adCohomologyOne.mk_surjective hβ hΘ c
    -- Remove the exact part of `b`.
    obtain ⟨_, ⟨σ, rfl⟩, h, hh, hb⟩ := Submodule.mem_sup.1 (hsplit.sup_eq_top ▸ Submodule.mem_top
      (x := adTensorialOneFormsEquivSection (b : adTensorialForms G P I₀ IG 1)))
    obtain ⟨ξ, rfl⟩ := adTensorialZeroFormsEquivSection.surjective σ
    obtain ⟨a, rfl⟩ := adTensorialOneFormsEquivSection.surjective h
    rw [smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hΘ, ← LinearEquiv.map_add,
      EmbeddingLike.apply_eq_iff_eq] at hb
    have ha : adCovariantExtDeriv hβ hΘ a = 0 := by
      rw [← LinearMap.mem_ker.1 b.property, ← hb, LinearMap.map_add,
        LinearMap.mem_ker.1 (adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hΘ hF ξ), zero_add]
    refine ⟨⟨adTensorialOneFormsEquivSection a,
        CovariantDerivative.mem_harmonicOneForms.2 ⟨hh, (hclosed a).2 ha⟩⟩,
      (adCohomologyOne.mk_eq_mk_iff hβ hΘ _ _).2 ⟨-ξ, ?_⟩⟩
    rw [← hb, LinearMap.map_neg]
    refine (sub_add_cancel_right _ _).symm.trans (congrArg
      (· - (adCovariantDeriv hβ hΘ ξ + a)) ?_)
    exact (adTensorialOneFormsEquivSection.symm_apply_apply a).symm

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

end Dimension

end TauCeti.AssociatedBundle
