/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Unitary
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.DeterminantOne
public import TauCeti.Geometry.Symplectic.AtiyahBott.LocalModel.DerivedPart
public import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.Geometry.Lie.Subgroup.Unitary.Center
import TauCeti.Geometry.Symplectic.AtiyahBott.LocalModel.Unitary

/-!
# The symplectic local model of a unitary bundle with fixed determinant connection

Let `P → Σ` be a principal `U(n)`-bundle over a closed connected oriented Riemannian surface of
genus `g`, of any degree, with a map `f : P → Q` to a principal `U(1)`-bundle which is equivariant
along the determinant, for instance the determinant bundle. Let `Θ` be a connection form on `P` with
central curvature, for instance of constant central curvature, such that `H⁰_Θ(𝔰𝔲(n), P) = 0`. This
file proves ingredients at `Θ` of the local theorem for the moduli space of connections with the
curvature of `Θ` and with the determinant connection of `Θ`, its pushforward to `Q`, modulo gauge
transformations of determinant `1`: a symplectic chart, its dimension, the description of gauge
equivalence in the chart by the residual group, and the completeness of the chart. The open
embedding of the quotient of the chart by the residual group in the moduli space is not proved
here.

* The connections `Θ + η` near `Θ` with the curvature and the determinant connection of `Θ`, in
  Coulomb gauge relative to `Θ`, form a symplectic manifold. Its charts are the charts
  `TauCeti.AssociatedBundle.DerivedSymplecticChart`, which exist by
  `TauCeti.AssociatedBundle.nonempty_derivedSymplecticChart`: for `U(n)` the condition `p_𝔷 η = 0`
  says that `Θ + η` and `Θ` have the same determinant connection
  (`ofContMDiffSection_mem_sobolevDerivedCurvatureSlice_iff_pushforwardForm_detCircle`, in the
  namespace `TauCeti.AssociatedBundle`).
* The model is the space of trace-free harmonic one-forms, of dimension `(2g - 2)(n² - 1)`. The
  central part of `H¹`, of dimension `2g`, which is present when the determinant connection varies,
  is absent.
* The residual group, the stabilizer of `Θ` in the group of gauge transformations of determinant
  `1`, is finite (`TauCeti.PrincipalBundle.finite_gaugeStabilizer_inf_detOneGaugeGroup`). Near `Θ`
  it alone accounts for the gauge equivalences between points of the chart,
  and every connection near `Θ` with the curvature and the determinant connection of `Θ` is moved
  into the chart by a gauge transformation of determinant `1`.

If only the constant scalars fix `Θ`, then distinct points of the chart near `Θ` are not gauge
equivalent, by
`TauCeti.AssociatedBundle.DerivedSymplecticChart.exists_isOpen_forall_eq_of_mem_orbit`.

## Main results

All in the namespace `TauCeti.AssociatedBundle`.

* `DerivedSymplecticChart.exists_isOpen_forall_detOneGaugeGroup_smul_add_eq_iff`: the residual group
  describes gauge equivalence in the chart, and the chart is complete.
* `finrank_sobolevDerivedHarmonicOneForms_unitaryGroup_add_eq`: the dimension of the chart.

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

/-! ### The chart and the residual group -/

section Chart

variable {ι : Type*} [Fintype ι] {k : Type*} [Fintype k] [DecidableEq k]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EU : Type*} [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU} [IU.Boundaryless]
  [ChartedSpace HU (Matrix.unitaryGroup k ℂ)] [LieGroup IU ∞ (Matrix.unitaryGroup k ℂ)]
  {P : M → Type*} [TopologicalSpace (TotalSpace (Matrix.unitaryGroup k ℂ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (Matrix.unitaryGroup k ℂ) P]
  [∀ x, MulAction (Matrix.unitaryGroup k ℂ)ᵐᵒᵖ (P x)] [PrincipalBundle (Matrix.unitaryGroup k ℂ) P]
  [ContMDiffFiberBundle ∞ (Matrix.unitaryGroup k ℂ) P 𝓘(ℝ, CoordinateSpace n) IU]
  [ContMDiffVectorBundle ∞ (AdjointModule IU (Matrix.unitaryGroup k ℂ))
    (AdjointBundle IU (Matrix.unitaryGroup k ℂ) P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EU →L[ℝ] EU →L[ℝ] EU}
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IU)
    (ManifoldTotalSpace (Matrix.unitaryGroup k ℂ) P) EU 1}
  (hΘ : IsConnectionForm Θ)
  (B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IU (Matrix.unitaryGroup k ℂ)) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ]
      AdjointBundle IU (Matrix.unitaryGroup k ℂ) P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}
  {Q : M → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q 𝓘(ℝ, CoordinateSpace n) (𝓡 1)] {f : ∀ x, P x → Q x}
  {hf : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IU) (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1)) ∞
    (fiberwiseMap (F := Matrix.unitaryGroup k ℂ) (F' := Circle) f)}
  (hfφ : ∀ x (p : P x) (u : Matrix.unitaryGroup k ℂ), f x (op u • p) = op (detCircle u) • f x p)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "U" => Matrix.unitaryGroup k ℂ

omit [IU.Boundaryless] in
include hfφ in
/-- **The slice with fixed determinant connection.** For a unitary bundle, the class of a smooth
one-form `η` is in the derived curvature slice at `Θ` if and only if `Θ + η` is in Coulomb gauge
relative to `Θ` and has the curvature and the determinant connection of `Θ`. -/
theorem ofContMDiffSection_mem_sobolevDerivedCurvatureSlice_iff_pushforwardForm_detCircle
    {η : adTensorialForms U P I₀ IU 1} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IU U) hΘ ⊤
    B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
        sobolevDerivedCurvatureSlice β hΘ B s ↔
      (covariantDerivative (F := AdjointModule IU U) Θ).smoothFormalAdjoint
          (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
        gaugeCurvature β (Θ + η.val) = gaugeCurvature β Θ ∧
        pushforwardForm IU (𝓡 1) f hf detCircle (Θ + η.val) =
          pushforwardForm IU (𝓡 1) f hf detCircle Θ := by
  rw [ofContMDiffSection_mem_sobolevDerivedCurvatureSlice_iff,
    pushforwardForm_detCircle_add_eq_self_iff_adCenterProjection_eq_zero hΘ hfφ]

variable [IsIsometricSMul (Matrix.unitaryGroup k ℂ) (AdjointModule IU (Matrix.unitaryGroup k ℂ))]
  (hβ : ∀ a b : GroupLieAlgebra IU (Matrix.unitaryGroup k ℂ), β a b = ⁅a, b⁆)
  {κ : EU →L[ℝ] EU →L[ℝ] ℝ}
  {hκ : ∀ (u : Matrix.unitaryGroup k ℂ) (v w : EU),
    κ (Lie.adjointContinuousLinearMap (I := IU) u v)
      (Lie.adjointContinuousLinearMap (I := IU) u w) = κ v w}
  {o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2)}

include hβ hfφ in
/-- **Gauge equivalence in a chart with fixed determinant connection.** Let `Θ` be a connection form
with central curvature on a principal `U(n)`-bundle `P` over a closed connected oriented Riemannian
surface, and let `f : P → Q` be a smooth map to a principal `U(1)`-bundle which is equivariant along
the determinant. Let `D` be a symplectic chart of the connections in Coulomb gauge relative to `Θ`
with the curvature and the determinant connection of `Θ`, and let `Γ` be the residual group, the
stabilizer of `Θ` in the group of gauge transformations of determinant `1`. It is finite when
`H⁰_Θ(𝔰𝔲(n), P) = 0`, by `TauCeti.PrincipalBundle.finite_gaugeStabilizer_inf_detOneGaugeGroup`.
There is an open neighbourhood `W` of `0` in `H^s` with the following properties.

* The points of the slice in `W` are in the range of the chart `D`, and `Γ` preserves them.
* For `η` and `η'` in the slice and in `W`, a gauge transformation of determinant `1` carries
  `Θ + η` to `Θ + η'` if and only if it is in `Γ` and carries `η` to `η'`.
* Every smooth connection `Θ + ζ` with the curvature and the determinant connection of `Θ` and with
  `ζ` small in `H^s` is moved to a connection `Θ + η` with `η` in the slice and in `W` by a gauge
  transformation of determinant `1`. -/
theorem DerivedSymplecticChart.exists_isOpen_forall_detOneGaugeGroup_smul_add_eq_iff
    [PreconnectedSpace M] {hs : finrank ℝ (CoordinateSpace n) < 2 * s}
    (D : DerivedSymplecticChart β hΘ hκ o B hs)
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0) :
    ∃ W : Set (B.sobolevSpace s), IsOpen W ∧ 0 ∈ W ∧
      W ∩ sobolevDerivedCurvatureSlice β hΘ B s ⊆ range D ∧
      (∀ u ∈ gaugeStabilizer Θ ⊓ detOneGaugeGroup I₀ IU P,
        ∀ a ∈ W ∩ sobolevDerivedCurvatureSlice β hΘ B s,
          sobolevGaugeTransform hΘ B s u a ∈ W ∩ sobolevDerivedCurvatureSlice β hΘ B s) ∧
      (∀ η η' : adTensorialForms U P I₀ IU 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
          W ∩ sobolevDerivedCurvatureSlice β hΘ B s →
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection η') ∈
          W ∩ sobolevDerivedCurvatureSlice β hΘ B s →
        ∀ u ∈ detOneGaugeGroup I₀ IU P, u • (Θ + η.val) = Θ + η'.val ↔
          u ∈ gaugeStabilizer Θ ⊓ detOneGaugeGroup I₀ IU P ∧ u • η.val = η'.val) ∧
      ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms U P I₀ IU 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
        gaugeCurvature β (Θ + ζ.val) = gaugeCurvature β Θ →
        pushforwardForm IU (𝓡 1) f hf detCircle (Θ + ζ.val) =
          pushforwardForm IU (𝓡 1) f hf detCircle Θ →
        ∃ η : adTensorialForms U P I₀ IU 1,
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈
            W ∩ sobolevDerivedCurvatureSlice β hΘ B s ∧
          ∃ u : gaugeGroup U P I₀ IU, u ∈ detOneGaugeGroup I₀ IU P ∧
            u • (Θ + ζ.val) = Θ + η.val := by
  obtain ⟨W, hW, hW0, hWD, hWinv, h, hcomplete⟩ := D.exists_isOpen_forall_smul_add_eq_iff hβ hF
  refine ⟨W, hW, hW0, hWD,
    fun u hu ↦ hWinv u hu.1, fun η η' hη hη' u hu ↦ (h η η' hη hη' u).trans
      (and_congr_left fun _ ↦ (and_iff_left hu).symm), ?_⟩
  filter_upwards [hcomplete] with a ha ζ hζa hζ hζdet
  obtain ⟨ξ, η, hη, hξ, hexp⟩ := ha ζ hζa hζ
    ((pushforwardForm_detCircle_add_eq_self_iff_adCenterProjection_eq_zero hΘ hfφ ζ).1 hζdet)
  -- As `ξ` is trace-free, `exp ξ` has determinant `1`.
  refine ⟨η, hη, (⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 ξ.property)⟩ :
    gaugeGroup U P I₀ IU)⁻¹, inv_mem (mem_detOneGaugeGroup.2 fun x ↦ ?_),
    (inv_smul_eq_mpullback _ _).trans hexp⟩
  exact detCircle_mulInvariantExp_eq_one_of_centerProjection_eq_zero <|
    Lie.centerProjection_apply_eq_zero_iff.2 (adCenterProjection_eq_zero_iff.1 hξ x 0)

end Chart

/-! ### The dimension -/

section Dimension

variable {ι : Type*} [Fintype ι] {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
  {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [PathConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {EU : Type} [NormedAddCommGroup EU] [InnerProductSpace ℝ EU] [FiniteDimensional ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU} [IU.Boundaryless]
  [ChartedSpace HU (Matrix.unitaryGroup k ℂ)] [LieGroup IU ∞ (Matrix.unitaryGroup k ℂ)]
  {P : M → Type*} [TopologicalSpace (TotalSpace (Matrix.unitaryGroup k ℂ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (Matrix.unitaryGroup k ℂ) P]
  [∀ x, MulAction (Matrix.unitaryGroup k ℂ)ᵐᵒᵖ (P x)] [PrincipalBundle (Matrix.unitaryGroup k ℂ) P]
  [ContMDiffFiberBundle ∞ (Matrix.unitaryGroup k ℂ) P 𝓘(ℝ, CoordinateSpace n) IU]
  [IsIsometricSMul (Matrix.unitaryGroup k ℂ) (AdjointModule IU (Matrix.unitaryGroup k ℂ))]
  [ContMDiffVectorBundle ∞ (AdjointModule IU (Matrix.unitaryGroup k ℂ))
    (AdjointBundle IU (Matrix.unitaryGroup k ℂ) P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EU →L[ℝ] EU →L[ℝ] EU}
  (hβ : ∀ a b : GroupLieAlgebra IU (Matrix.unitaryGroup k ℂ), β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IU)
    (ManifoldTotalSpace (Matrix.unitaryGroup k ℂ) P) EU 1}
  (hΘ : IsConnectionForm Θ)
  (B : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IU (Matrix.unitaryGroup k ℂ)) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ]
      AdjointBundle IU (Matrix.unitaryGroup k ℂ) P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

/-- **The dimension of the symplectic local model with fixed determinant connection.** Over a closed
connected oriented Riemannian surface of genus `g`, at a connection form `Θ` with central curvature
on a principal `U(n)`-bundle, `n ≠ 0`, with `H⁰_Θ(𝔰𝔲(n), P) = 0`, the charts
`TauCeti.AssociatedBundle.DerivedSymplecticChart` have dimension `(2g - 2)(n² - 1)`, stated here
without subtraction. The surface enters through an isomorphism of its fundamental group with the
surface group of genus `g`. -/
theorem finrank_sobolevDerivedHarmonicOneForms_unitaryGroup_add_eq
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥) {b₀ : M} {g : ℕ}
    (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup M b₀) :
    finrank ℝ (sobolevDerivedHarmonicOneForms hΘ B s) + 2 * Fintype.card k ^ 2 + 2 * g =
      2 * g * Fintype.card k ^ 2 + 2 := by
  rw [finrank_sobolevDerivedHarmonicOneForms]
  exact finrank_adHarmonicOneForms_inf_ker_adCenterProjection_unitaryGroup_add_eq hβ hΘ hF hss e

end Dimension

end TauCeti.AssociatedBundle
