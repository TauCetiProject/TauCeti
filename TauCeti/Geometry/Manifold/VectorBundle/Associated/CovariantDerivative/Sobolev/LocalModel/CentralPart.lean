/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Harmonic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Submanifold
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Exponential.CentralPart
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.CenterProjection
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Lp

/-!
# The local model of connections, with the central part as a coordinate

Let `P → M` be a principal bundle over a compact Riemannian manifold whose structure group is
compact with Lie algebra `𝔨 = 𝔷 ⊕ 𝔨_ss`, and let `Θ` be a connection form on `P` with central
curvature at which the derivative `d_Θ` of the curvature is onto the two-forms with exact central
part. By `TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel`,
the connections `Θ + η` near `Θ`, in Coulomb gauge relative to `Θ` and with the curvature of `Θ`,
form an analytic submanifold modelled on the harmonic one-forms `ℋ¹_Θ`.

This file shows that the chart can be chosen to preserve the central part `p_𝔷 η`: it maps the
connections `Θ + η` with `p_𝔷 η = c` onto the harmonic one-forms with central part `c`, near `0`. So
the central part of `ℋ¹_Θ`, a copy of `H¹(M; 𝔷_P)`, consists of free coordinates of the local model,
and fixing it leaves an analytic submanifold modelled on the harmonic one-forms with values in
`𝔨_ss`, that is, on `H¹_Θ(𝔨_ss, P)`
(`TauCeti.AssociatedBundle.finrank_adHarmonicOneForms_inf_ker_adCenterProjection`). For the unitary
group this means fixing the connection on the determinant bundle; see
`TauCeti.Geometry.Symplectic.AtiyahBott.LocalModel.Unitary`.

Kuranishi's chart `φ` is not shown to have this property. The central part of a deformation `η` with
the curvature of `Θ` is itself harmonic, so replacing the central part of `φ(η)` by that of `η`
still gives a map to the harmonic one-forms, tangent to the identity, and such a map is again a
chart (`TauCeti.exists_openPartialHomeomorph_mem_iff_of_comp_eq`).

The local model with fixed central part is complete up to gauge transformations `exp ξ` for sections
`ξ` with values in `𝔨_ss`. Let `exp ξ` transform `Θ + ζ` into a connection `Θ + η` of the slice,
and let `p_𝔷 ζ` be harmonic. Then `p_𝔷 η - p_𝔷 ζ = d_Θ (p_𝔷 ξ)` is harmonic and exact, hence zero.
So the central part of `ξ` is parallel, and removing it does not change the transform of
`Θ + ζ`.

## Main results

* `eventually_exists_adCenterProjection_eq_zero_and_mpullback_gaugeMap_eq`, in the namespace
  `TauCeti.AssociatedBundle`: a connection `Θ + ζ` near `Θ` with the curvature of `Θ` and harmonic
  central part `p_𝔷 ζ` is moved into Coulomb gauge by `exp ξ` for a section `ξ` with values in
  `𝔨_ss`, and this does not change the central part.
* `exists_openPartialHomeomorph_adCenterProjection_of_range_adCovariantExtDeriv_eq`, in the
  namespace `TauCeti.AssociatedBundle`: the chart, and its completeness up to gauge.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§6 and 9.
-/

public section

noncomputable section

open Bundle Filter Module TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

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
  [CompactSpace G]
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

omit [IsIsometricSMul G (AdjointModule IG G)] [IG.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
/-- The inclusion `ι` of the smooth tensorial one-forms into the one-forms of class `H^s`, and the
extension `p` of the central part to the latter. -/
private theorem exists_inclusion_and_centerProjection
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) (s : ℝ) :
    ∃ (ι : adTensorialForms G P I₀ IG 1 →ₗ[ℝ] B.sobolevSpace s)
      (p : B.sobolevSpace s →L[ℝ] B.sobolevSpace s), Function.Injective ι ∧
      (∀ η, B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = ι η) ∧
      ∀ η, p (ι η) = ι (adCenterProjection G P I₀ IG 1 η) :=
  ⟨B.ofContMDiffSection s ∘ₗ adTensorialOneFormsEquivSection.toLinearMap,
    B.sobolevMapCLM B (AdjointBundle.contMDiff_postcomp_centerProjection I₀ IG G P) s,
    (B.ofContMDiffSection_injective s).comp adTensorialOneFormsEquivSection.injective,
    fun _ ↦ rfl, fun η ↦ (B.sobolevMapCLM_ofContMDiffSection B _ _).trans <|
      congrArg (B.ofContMDiffSection s) <| ContMDiffSection.ext fun x ↦
        (ContMDiffSection.clmApply_apply _ _ x).trans
          (adTensorialOneFormsEquivSection_adCenterProjection_apply η x).symm⟩

omit [CompactSpace G] [IG.Boundaryless] [IsIsometricSMul G (AdjointModule IG G)] in
/-- The two spaces of harmonic one-forms, on the base and on the total space, have the same image
in the one-forms of class `H^s`. -/
private theorem map_harmonicOneForms_eq
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}
    {ι : adTensorialForms G P I₀ IG 1 →ₗ[ℝ] B.sobolevSpace s}
    (hιB : ∀ η, B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = ι η) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ((covariantDerivative (F := AdjointModule IG G) Θ).harmonicOneForms
      (leviCivitaConnection I₀ M)).map (B.ofContMDiffSection s) =
      (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)).map ι := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  ext a
  rw [Submodule.mem_map, Submodule.mem_map, adTensorialOneFormsEquivSection.surjective.exists]
  exact exists_congr fun η ↦ and_congr
    (adTensorialOneFormsEquivSection_mem_harmonicOneForms_iff hΘ _) (by rw [hιB])

include hβ in
omit [IsIsometricSMul G (AdjointModule IG G)] in
/-- Correction of a chart of the connections in Coulomb gauge with the curvature of `Θ`, so that it
preserves the central part. -/
private theorem exists_openPartialHomeomorph_adCenterProjection_of_preimage_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : adTensorialForms G P I₀ IG 1 →ₗ[ℝ] E} (hι : Function.Injective ι) {p : E →L[ℝ] E}
    (hp : ∀ η, p (ι η) = ι (adCenterProjection G P I₀ IG 1 η))
    {φ : OpenPartialHomeomorph E E} (h0 : 0 ∈ φ.source)
    (hφ0 : φ 0 = 0) (hφ' : HasStrictFDerivAt φ (.id ℝ E) 0) (hφ : ContDiff ℝ ω φ)
    (hS : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      φ ⁻¹' ((adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)).map ι) = ι ''
        {η | (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
            (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
          gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ}) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    ∃ ψ : OpenPartialHomeomorph E E,
      0 ∈ ψ.source ∧ ψ 0 = 0 ∧ HasStrictFDerivAt ψ (.id ℝ E) 0 ∧
      ContDiff ℝ ω ψ ∧ ContDiffOn ℝ ω ψ.symm ψ.target ∧
      ∀ c : adTensorialForms G P I₀ IG 1, ∀ a ∈ ψ.source,
        (∃ ζ ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M),
          adCenterProjection G P I₀ IG 1 ζ = c ∧ ι ζ = ψ a) ↔
        ∃ η : adTensorialForms G P I₀ IG 1,
          (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
              (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
          gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ ∧
          adCenterProjection G P I₀ IG 1 η = c ∧ ι η = a := by
  have := finiteDimensional_adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)
  have : CompleteSpace ((adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)).map ι) :=
    FiniteDimensional.completeSpace ℝ _
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have hPS (η : adTensorialForms G P I₀ IG 1)
      (hη : (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ) :
      adCenterProjection G P I₀ IG 1 η ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) :=
    adCenterProjection_mem_adHarmonicOneForms_of_gaugeCurvature_add_eq hΘ _ hβ hη.1 hη.2
  obtain ⟨ψ, hψφ, -, hψ0, hψ00, hψ', -, hψs, hψS⟩ :=
    exists_openPartialHomeomorph_mem_iff_of_comp_eq (n := ω) (by simp) hι
      adCenterProjection_adCenterProjection hp
      (fun ζ hζ ↦ adCenterProjection_mem_adHarmonicOneForms hΘ _ hζ)
      hPS h0 hφ0 hφ' hφ.contDiffOn fun a _ ↦ Set.ext_iff.1 hS a
  -- `φ` is analytic everywhere, hence so is its correction.
  have hψ : ContDiff ℝ ω ψ := hψφ ▸ hφ.add (p.contDiff.comp (contDiff_id.sub hφ))
  exact ⟨ψ, hψ0, hψ00, hψ', hψ, hψs, fun c a ha ↦ (hψS c a ha).trans
    (exists_congr fun η ↦ and_assoc)⟩

include hβ in
/-- **Completeness of the Coulomb slice with fixed central part.** Let `Θ` be a connection form with
central curvature over a compact Riemannian manifold `M`, and `dim M < 2 s`. Let `Θ + ζ` be a smooth
connection with the curvature of `Θ` and `ζ` small in `H^s`, such that the central part `p_𝔷 ζ` is
harmonic, for instance zero. Then there is a section `ξ` of `ad P` without central part, that is,
with values in the derived algebra `𝔨_ss`, such that `exp ξ` transforms `Θ + ζ` into a connection
`Θ + η` in Coulomb gauge relative to `Θ`, with the curvature of `Θ`, with `η` small in `H^s` and
with the same central part, `p_𝔷 η = p_𝔷 ζ`. -/
theorem eventually_exists_adCenterProjection_eq_zero_and_mpullback_gaugeMap_eq
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {s : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {V : Set (B.sobolevSpace s)}
    (hV : V ∈ 𝓝 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms G P I₀ IG 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
      gaugeCurvature β (Θ + (ζ : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ →
      adCenterProjection G P I₀ IG 1 ζ ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) →
      ∃ (ξ : adTensorialForms G P I₀ IG 0) (η : adTensorialForms G P I₀ IG 1),
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ V ∧
        (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ ∧
        adCenterProjection G P I₀ IG 0 ξ = 0 ∧
        adCenterProjection G P I₀ IG 1 η = adCenterProjection G P I₀ IG 1 ζ ∧
        SmoothForm.mpullback
          (gaugeMap fun y ↦
            mulInvariantExp (I := IG) (G := G) (ξ.val.val y 0 : GroupLieAlgebra IG G))
          (contMDiff_gaugeMap ξ.val.contMDiff_apply_zero.mulInvariantExp)
          (Θ + (ζ : SmoothForm _ _ EG 1)) = Θ + (η : SmoothForm _ _ EG 1) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  filter_upwards [
    eventually_exists_mpullback_gaugeMap_mulInvariantExp_eq_and_smoothFormalAdjoint_eq_zero
      hβ hΘ hF B hs hV] with a ha ζ hζa hζ hζp
  obtain ⟨ξ, η, hηV, hη, hηF, h⟩ := ha ζ hζa hζ
  have hΘζ := hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 ζ.property)
  -- The central parts of `η` and `ζ` are harmonic and differ by the exact form `d_Θ (p_𝔷 ξ)`.
  have hsub : adCenterProjection G P I₀ IG 1 (η - ζ) =
      adCovariantDeriv hβ hΘζ (adCenterProjection G P I₀ IG 0 ξ) :=
    adCenterProjection_eq_adCovariantDeriv_of_mpullback_gaugeMap_eq hβ hΘζ
      (h.trans (by rw [AddSubgroupClass.coe_sub, add_add_sub_cancel]))
  have hd : adCovariantDeriv hβ hΘζ (adCenterProjection G P I₀ IG 0 ξ) =
      adCovariantDeriv hβ hΘ (adCenterProjection G P I₀ IG 0 ξ) :=
    Subtype.ext (by
      rw [coe_adCovariantDeriv_adCenterProjection, coe_adCovariantDeriv_adCenterProjection])
  have h0 : adCovariantDeriv hβ hΘ (adCenterProjection G P I₀ IG 0 ξ) = 0 :=
    (adCovariantDeriv_mem_adHarmonicOneForms_iff hβ hΘ).1 <| by
      rw [← hd, ← hsub, map_sub]
      exact sub_mem (adCenterProjection_mem_adHarmonicOneForms_of_gaugeCurvature_add_eq hΘ _ hβ hη
        hηF) hζp
  exact ⟨ξ - adCenterProjection G P I₀ IG 0 ξ, η, hηV, hη, hηF,
    by rw [map_sub, adCenterProjection_adCenterProjection, sub_self],
    sub_eq_zero.1 (by rw [← map_sub, hsub, hd, h0]),
    (hΘζ.mpullback_gaugeMap_mulInvariantExp_sub_adCenterProjection hβ (hd.trans h0)).trans h⟩

/-- **The local model at a regular point, with the central part as a coordinate.** Let `Θ` be a
connection form with central curvature on a principal bundle `P` over a compact Riemannian manifold
`M`, whose structure group is compact with an `Ad`-invariant inner product on its Lie algebra.
Suppose that `d_Θ` maps the tensorial one-forms onto the two-forms with exact central part. For
`dim M < 2 s` there is a local homeomorphism `φ` of the space of `ad(P)`-valued one-forms of class
`H^s` at `0`, analytic with analytic inverse and tangent to the identity, with the following
properties.

* For every `c`, a point `a` near `0` is a smooth `η` such that `Θ + η` is in Coulomb gauge relative
  to `Θ`, has the curvature of `Θ` and has `p_𝔷 η = c`, if and only if `φ a` is a harmonic one-form
  with central part `c`.
* Every smooth connection `Θ + ζ` with the curvature of `Θ` and `ζ` small in `H^s` is gauge
  equivalent to a connection `Θ + η` in this chart. -/
theorem exists_openPartialHomeomorph_adCenterProjection_of_range_adCovariantExtDeriv_eq
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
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
      (∀ c : adTensorialForms G P I₀ IG 1, ∀ a ∈ φ.source,
        (∃ ζ ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M),
          adCenterProjection G P I₀ IG 1 ζ = c ∧
            B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = φ a) ↔
        ∃ η : adTensorialForms G P I₀ IG 1,
          (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
              (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
          gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ ∧
          adCenterProjection G P I₀ IG 1 η = c ∧
            B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a) ∧
      ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms G P I₀ IG 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
        gaugeCurvature β (Θ + (ζ : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ →
        ∃ η : adTensorialForms G P I₀ IG 1,
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ φ.source ∧
          (covariantDerivative (F := AdjointModule IG G) Θ).smoothFormalAdjoint
              (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
          gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = gaugeCurvature β Θ ∧
          Θ + (η : SmoothForm _ _ EG 1) ∈
            MulAction.orbit (gaugeGroup G P I₀ IG) (Θ + (ζ : SmoothForm _ _ EG 1)) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  obtain ⟨φ, h0, hφ0, hφ', hφ, -, hpre, -⟩ :=
    exists_openPartialHomeomorph_preimage_harmonicOneForms_of_range_adCovariantExtDeriv_eq
      hβ hΘ hF hreg B hs
  have hcomplete {V : Set (B.sobolevSpace s)} (hV : V ∈ 𝓝 0) :=
    eventually_exists_mem_orbit_gaugeGroup_and_smoothFormalAdjoint_eq_zero hβ hΘ hF B hs hV
  obtain ⟨ι, p, hι, hιB, hp⟩ :=
    exists_inclusion_and_centerProjection (IG := IG) (G := G) (P := P) B s
  rw [map_harmonicOneForms_eq hΘ B hιB] at hpre
  simp only [hιB] at hpre hcomplete ⊢
  obtain ⟨ψ, hψ0, hψ00, hψ', hψ, hψs, hψS⟩ :=
    exists_openPartialHomeomorph_adCenterProjection_of_preimage_eq hβ hΘ hι hp h0 hφ0 hφ' hφ hpre
  exact ⟨ψ, hψ0, hψ00, hψ', hψ, hψs, hψS, hcomplete (ψ.open_source.mem_nhds hψ0)⟩

end TauCeti.AssociatedBundle
