/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.CoulombGauge
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.TransformationGroup
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.WeaklyFlat

/-!
# The local model of connections at a regular point of the curvature map

Let `P` be a principal `G`-bundle over a compact Riemannian manifold `M`, with compact structure
group and an `Ad`-invariant inner product on its Lie algebra, and let `Θ` be a smooth connection
form on `P` with central curvature. Suppose that `Θ` is a regular point of the curvature map: the
derivative `d_Θ` is onto the two-forms with exact central part, the direction of the level of the
curvature. Then Kuranishi's thickening has no obstruction
(`adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff_of_range_adCovariantExtDeriv_eq`),
so the connections in Coulomb gauge relative to `Θ` with the curvature of `Θ` form, near `Θ`, an
analytic submanifold modelled on the harmonic one-forms, and Kuranishi's chart is a chart of it.
Every smooth connection near `Θ` with the curvature of `Θ` is gauge equivalent to one of them.

## Main results

All in the namespace `TauCeti.AssociatedBundle`.

* `eventually_exists_mem_orbit_gaugeGroup_and_smoothFormalAdjoint_eq_zero`: every connection near
  `Θ` with the curvature of `Θ` is gauge equivalent to one in Coulomb gauge relative to `Θ`.
* `exists_openPartialHomeomorph_preimage_harmonicOneForms_of_range_adCovariantExtDeriv_eq`: at a
  regular point, the chart of these connections by harmonic one-forms, and its completeness up to
  gauge.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Kuranishi models for moduli spaces of connections).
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
    mem_orbit_gaugeGroup_of_mem_sobolevGaugeTransformationGroup hΘ A B
      (sobolevGaugeExpHomeomorph_mem_sobolevGaugeTransformationGroup hΘ A B hs ξ)
      (by rw [CovariantDerivative.sobolevGaugeExpHomeomorph_apply]; exact hξ)⟩

/-- **The local model at a regular point of the curvature map.** Let `Θ` be a connection form with
central curvature on a principal bundle `P` over a compact Riemannian manifold `M`, whose structure
group is compact with an `Ad`-invariant inner product on its Lie algebra, and suppose that the
derivative `d_Θ` of the curvature is onto the two-forms with exact central part. For
`dim M < 2 s` there is a local homeomorphism `φ` of the space of `ad(P)`-valued one-forms of class
`H^s` at `0`, analytic with analytic inverse and tangent to the identity, with the following
properties.

* The preimage under `φ` of the finite-dimensional space of harmonic one-forms is the set of the
  smooth `η` such that `Θ + η` is in Coulomb gauge relative to `Θ` and has the curvature of `Θ`. So
  these connections form an analytic submanifold near `Θ`, and `φ` is a chart of it.
* Every smooth connection `Θ + ζ` with the curvature of `Θ` and `ζ` small in `H^s` is gauge
  equivalent to a connection `Θ + η` in this chart.

If `Θ` is flat, the connections in the chart are the flat connections near `Θ` in Coulomb gauge
relative to `Θ`. -/
theorem exists_openPartialHomeomorph_preimage_harmonicOneForms_of_range_adCovariantExtDeriv_eq
    [CompactSpace G] (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hreg : LinearMap.range (adCovariantExtDeriv hβ hΘ) =
      (adCenterExactForms G P I₀ IG 2).comap (adCenterProjection G P I₀ IG 2))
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
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, -, hφk, -⟩ :=
    exists_openPartialHomeomorph_preimage_harmonicOneForms hβ hΘ hF B hs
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
      adTensorialOneFormsEquivSection_mem_kuranishiThickening_iff_of_range_adCovariantExtDeriv_eq
        hβ hΘ hreg η
  refine ⟨φ, h0, hφ0, hφ', hφ, hφs, hpre, ?_⟩
  filter_upwards [eventually_exists_mem_orbit_gaugeGroup_and_smoothFormalAdjoint_eq_zero hβ hΘ hF B
    hs (φ.open_source.mem_nhds h0)] with a ha ζ hζa hζ
  obtain ⟨η, hηs, hη, hηF, horb⟩ := ha ζ hζa hζ
  exact ⟨η, hηs, hpre.ge ⟨η, ⟨hη, hηF⟩, rfl⟩, horb⟩

end TauCeti.AssociatedBundle
