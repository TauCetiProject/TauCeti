/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Unitary
public import TauCeti.Geometry.Symplectic.AtiyahBott.LocalModel.CentralPart
public import TauCeti.Geometry.Symplectic.AtiyahBott.LocalModel.Unitary

/-!
# The symplectic local model of a unitary bundle with fixed determinant connection

Let `P → Σ` be a principal `U(n)`-bundle, of any degree, over a closed oriented Riemannian surface,
and let `f : P → Q` be a smooth map to a principal `U(1)`-bundle, equivariant along the determinant,
for instance to the determinant bundle. Let `Θ` be a connection form on `P` with central curvature
such that `H⁰_Θ(𝔰𝔲(n), P) = 0`. This file describes, near `Θ`, the connections with the curvature
of `Θ` and with the same determinant connection as `Θ`, modulo the group `𝒢₁` of gauge
transformations of determinant `1`. It is the local model at `Θ` of the moduli space with fixed
determinant:

* **Symplectic slice.** The connections `Θ + η` near `Θ` in Coulomb gauge relative to `Θ`, with the
  curvature and the determinant connection of `Θ`, have a chart by trace-free harmonic one-forms, on
  which the Atiyah–Bott form is symplectic.
* **Completeness.** Every connection near `Θ` with the curvature and the determinant connection of
  `Θ` is equivalent under `𝒢₁` to one of the chart.
* **Residual group.** Two connections `Θ + η` and `Θ + η'` of the chart are equivalent under `𝒢₁` if
  and only if `η` and `η'` are in the same orbit of the stabilizer `Stab(Θ) ∩ 𝒢₁`. Over a connected
  surface this group is finite
  (`TauCeti.PrincipalBundle.finite_gaugeStabilizer_inf_detOneGaugeGroup`).

The trace-free harmonic one-forms have dimension `(2g - 2)(n² - 1)` by
`finrank_adHarmonicOneForms_inf_ker_adCenterProjection_unitaryGroup_add_eq`, in the namespace
`TauCeti.AssociatedBundle`. If the determinant connection is not fixed, the central harmonic
one-forms, a space of dimension `2g`, are further variables of the local model.

## Main results

All in the namespace `TauCeti.AssociatedBundle`.

* `mem_sobolevDerivedLevelSlice_iff_pushforwardForm_detCircle_eq`: for a unitary bundle, the slice
  with fixed central part is the slice with fixed determinant connection.
* `eventually_exists_mem_of_mem_nhdsWithin_sobolevDerivedLevelSlice`: the completeness of this
  slice under gauge transformations of determinant `1`.
* `exists_symplecticSubspaceChart_pushforwardForm_detCircle`: the symplectic local model.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§6 and 9.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Filter Module Set TauCeti
open Matrix.UnitaryGroup (detCircle)
open MulOpposite (op)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

variable {k : Type*} [Fintype k] [DecidableEq k]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EU : Type*} [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
  [ChartedSpace HU (Matrix.unitaryGroup k ℂ)] [LieGroup IU ∞ (Matrix.unitaryGroup k ℂ)]
  {P : M → Type*} [TopologicalSpace (TotalSpace (Matrix.unitaryGroup k ℂ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (Matrix.unitaryGroup k ℂ) P]
  [∀ x, MulAction (Matrix.unitaryGroup k ℂ)ᵐᵒᵖ (P x)] [PrincipalBundle (Matrix.unitaryGroup k ℂ) P]
  [ContMDiffFiberBundle ∞ (Matrix.unitaryGroup k ℂ) P 𝓘(ℝ, CoordinateSpace n) IU]
  [ContMDiffVectorBundle ∞ (AdjointModule IU (Matrix.unitaryGroup k ℂ))
    (AdjointBundle IU (Matrix.unitaryGroup k ℂ) P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EU →L[ℝ] EU →L[ℝ] EU}
  (hβ : ∀ a b : GroupLieAlgebra IU (Matrix.unitaryGroup k ℂ), β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IU)
    (ManifoldTotalSpace (Matrix.unitaryGroup k ℂ) P) EU 1}
  (hΘ : IsConnectionForm Θ)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "U" => Matrix.unitaryGroup k ℂ

variable {Q : M → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q 𝓘(ℝ, CoordinateSpace n) (𝓡 1)] {f : ∀ x, P x → Q x}
  {hf : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IU) (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1)) ∞
    (fiberwiseMap (F := Matrix.unitaryGroup k ℂ) (F' := Circle) f)}
  (hfφ : ∀ x (p : P x) (u : Matrix.unitaryGroup k ℂ), f x (op u • p) = op (detCircle u) • f x p)
  {ι : Type*} [Fintype ι]
  (B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IU (Matrix.unitaryGroup k ℂ)) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ]
      AdjointBundle IU (Matrix.unitaryGroup k ℂ) P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

include hfφ in
/-- **Fixing the central part is fixing the determinant connection.** The slice with fixed central
part of a unitary bundle consists of the classes of the smooth one-forms `η` for which `Θ + η` is in
Coulomb gauge relative to `Θ` and has the curvature and the determinant connection of `Θ`. -/
theorem mem_sobolevDerivedLevelSlice_iff_pushforwardForm_detCircle_eq {a : B.sobolevSpace s} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IU U) hΘ ⊤
    a ∈ sobolevDerivedLevelSlice β hΘ B s ↔ ∃ η : adTensorialForms U P I₀ IU 1,
      (covariantDerivative (F := AdjointModule IU U) Θ).smoothFormalAdjoint
        (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
      gaugeCurvature β (Θ + (η : SmoothForm _ _ EU 1)) = gaugeCurvature β Θ ∧
      pushforwardForm IU (𝓡 1) f hf detCircle (Θ + (η : SmoothForm _ _ EU 1)) =
        pushforwardForm IU (𝓡 1) f hf detCircle Θ ∧
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a := by
  refine (mem_sobolevDerivedLevelSlice β hΘ B).trans <| exists_congr fun η ↦ ?_
  have h := pushforwardForm_detCircle_add_eq_iff_adCenterProjection_eq (hf := hf) hΘ hfφ
    (c := 0) (map_zero _) η
  rw [ZeroMemClass.coe_zero, add_zero] at h
  rw [h]

include hβ hfφ in
/-- **Completeness of the slice with fixed determinant connection.** Let `Θ` have central curvature
and let `R` be a neighbourhood of `0` in the slice with fixed determinant connection, for instance
the range of a chart (`TauCeti.SymplecticSubspaceChart.range_mem_nhdsWithin`). Every smooth
connection `Θ + ζ` with the curvature and the determinant connection of `Θ`, and with `ζ` small in
`H^s`, is equivalent under a gauge transformation of determinant `1` to a connection `Θ + η` with
`η` in `R`. -/
theorem eventually_exists_mem_of_mem_nhdsWithin_sobolevDerivedLevelSlice [IU.Boundaryless]
    [IsIsometricSMul (Matrix.unitaryGroup k ℂ) (AdjointModule IU (Matrix.unitaryGroup k ℂ))]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0) {R : Set (B.sobolevSpace s)}
    (hR : R ∈ 𝓝[sobolevDerivedLevelSlice β hΘ B s] 0) :
    ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms U P I₀ IU 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
      gaugeCurvature β (Θ + ζ.val) = gaugeCurvature β Θ →
      pushforwardForm IU (𝓡 1) f hf detCircle (Θ + ζ.val) =
        pushforwardForm IU (𝓡 1) f hf detCircle Θ →
      ∃ η : adTensorialForms U P I₀ IU 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ R ∧
        ∃ u ∈ detOneGaugeGroup k P I₀ IU, u • (Θ + ζ.val) = Θ + η.val := by
  obtain ⟨V, hV, hVR⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hR
  filter_upwards [eventually_exists_detCircle_eq_one_and_smul_eq_and_smoothFormalAdjoint_eq_zero
    (hf := hf) hβ hΘ hF hfφ B hs hV] with a ha ζ hζa hζ hζd
  obtain ⟨η, hηV, hη, hηF, hηd, u, hu, h⟩ := ha ζ hζa hζ 0 (zero_mem _) (map_zero _)
    (by rwa [ZeroMemClass.coe_zero, add_zero])
  rw [pushforwardForm_detCircle_add_eq_iff_adCenterProjection_eq hΘ hfφ (map_zero _)] at hηd
  exact ⟨η, hVR ⟨hηV, (ofContMDiffSection_mem_sobolevDerivedLevelSlice_iff β hΘ B).2
    ⟨hη, hηF, hηd⟩⟩, u, mem_detOneGaugeGroup_iff.2 hu, h⟩

/-- The norm of `H^s` on the trace-free harmonic one-forms; instance search is slow to find it. -/
local instance : NormedAddCommGroup (sobolevDerivedHarmonicOneForms hΘ B s) :=
  Submodule.normedAddCommGroup _

/-- The companion for scalar multiplication. -/
local instance : NormedSpace ℝ (sobolevDerivedHarmonicOneForms hΘ B s) :=
  Submodule.normedSpace _

variable [IU.Boundaryless]
  [IsIsometricSMul (Matrix.unitaryGroup k ℂ) (AdjointModule IU (Matrix.unitaryGroup k ℂ))]
  {κ : EU →L[ℝ] EU →L[ℝ] ℝ}
  (hκ : ∀ (u : Matrix.unitaryGroup k ℂ) (a b : EU),
    κ (Lie.adjointContinuousLinearMap (I := IU) u a)
      (Lie.adjointContinuousLinearMap (I := IU) u b) = κ a b)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)) (hκs : ∀ a b, κ a b = κ b a)

include hκs hfφ in
/-- **The symplectic local model of a unitary bundle with fixed determinant connection.** Let `Θ` be
a connection form with central curvature on a principal `U(n)`-bundle `P` over a closed oriented
Riemannian surface, with `H⁰_Θ(𝔰𝔲(n), P) = 0`, let `f : P → Q` be a smooth map to a principal
`U(1)`-bundle which is equivariant along the determinant, and let `κ` be a symmetric nondegenerate
`Ad`-invariant bilinear form on `𝔲(n)`. For `s > 1` there is a symplectic chart `D`, by trace-free
harmonic one-forms and with the Atiyah–Bott form as symplectic form, of the space of connections
`Θ + η` near `Θ` in Coulomb gauge relative to `Θ` with the curvature and the determinant connection
of `Θ` (`mem_sobolevDerivedLevelSlice_iff_pushforwardForm_detCircle_eq`), with the following
properties.

* Every smooth connection `Θ + ζ` with the curvature and the determinant connection of `Θ`, and with
  `ζ` small in `H^s`, is equivalent to a connection of the chart under a gauge transformation of
  determinant `1`.
* A gauge transformation of determinant `1` fixes a connection `Θ + η` of the chart if and only if
  it fixes `Θ` and `η`.
* Two connections `Θ + η` and `Θ + η'` of the chart are equivalent under a gauge transformation of
  determinant `1` if and only if `η` and `η'` are related by one that fixes `Θ`.

If the surface is connected, only finitely many gauge transformations of determinant `1` fix `Θ`
(`TauCeti.PrincipalBundle.finite_gaugeStabilizer_inf_detOneGaugeGroup`), so in the chart the
equivalence of connections is given by a finite group. -/
theorem exists_symplecticSubspaceChart_pushforwardForm_detCircle
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (hκ' : ∀ a, (∀ b, κ a b = 0) → a = 0)
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥) :
    ∃ D : SymplecticSubspaceChart (sobolevAtiyahBottForm (P := P) hκ o B hs)
        (sobolevDerivedHarmonicOneForms hΘ B s) (sobolevDerivedLevelSlice β hΘ B s),
      (∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms U P I₀ IU 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
        gaugeCurvature β (Θ + ζ.val) = gaugeCurvature β Θ →
        pushforwardForm IU (𝓡 1) f hf detCircle (Θ + ζ.val) =
          pushforwardForm IU (𝓡 1) f hf detCircle Θ →
        ∃ η : adTensorialForms U P I₀ IU 1,
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ range D ∧
            ∃ u ∈ detOneGaugeGroup k P I₀ IU, u • (Θ + ζ.val) = Θ + η.val) ∧
      ∀ η : adTensorialForms U P I₀ IU 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ range D →
        gaugeStabilizer (Θ + η.val) ⊓ detOneGaugeGroup k P I₀ IU =
          gaugeStabilizer Θ ⊓ detOneGaugeGroup k P I₀ IU ⊓ gaugeStabilizer η.val ∧
        ∀ η' : adTensorialForms U P I₀ IU 1,
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η') ∈ range D →
          ((∃ u ∈ detOneGaugeGroup k P I₀ IU, u • (Θ + η.val) = Θ + η'.val) ↔
            ∃ u ∈ gaugeStabilizer Θ ⊓ detOneGaugeGroup k P I₀ IU, u • η.val = η'.val) := by
  obtain ⟨D, hD⟩ := exists_symplecticSubspaceChart_forall_subgroup_exists_mem_smul_add_eq_iff hΘ B
    hκ o hκs hβ hs hκ' hF hss
  exact ⟨D, eventually_exists_mem_of_mem_nhdsWithin_sobolevDerivedLevelSlice hβ hΘ hfφ B hs hF
    D.range_mem_nhdsWithin, hD (detOneGaugeGroup k P I₀ IU)⟩

end TauCeti.AssociatedBundle
