/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Unitary
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Residual
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Harmonic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel
public import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Lie.Subgroup.Unitary.Center
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.LocalModel.CentralPart
import TauCeti.Geometry.Symplectic.AtiyahBott.LocalModel
import TauCeti.Geometry.Symplectic.AtiyahBott.RegularLevel

/-!
# The local model of the moduli space of a unitary bundle at the central level

Let `P → Σ` be a principal `U(n)`-bundle, `n ≠ 0`, over a closed connected oriented Riemannian
surface of genus `g`. If its degree is not zero then `P` has no flat connection, since the
determinant bundle of a flat bundle has degree zero, and the place of the flat connections is taken
by the connections of constant central curvature. Let `Θ` be such a connection form. As its
curvature is central, the connection it induces on `ad(P)` is flat, and the deformation theory of
`Θ` is that of a flat connection, with one difference: the central part of the linearised curvature
`d_Θ η` is exact, so the harmonic central component of `Ω²(Σ; ad P)` is never reached
(`TauCeti.PrincipalBundle.range_adCovariantExtDeriv_ne_top_unitaryGroup`). The regularity assumption
is therefore only about the trace-free part: `H⁰_Θ(𝔰𝔲(n), P) = 0`, which by duality says
that the trace-free obstruction space `H²_Θ(𝔰𝔲(n), P)` vanishes. It holds if and only if `d_Θ` is
onto the two-forms with exact central part
(`TauCeti.PrincipalBundle.range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff`).

At such a point the connections `Θ + η` in Coulomb gauge relative to `Θ` with the curvature of `Θ`
form an analytic manifold near `Θ`, and every connection near `Θ` with the curvature of `Θ` is gauge
equivalent to one of them. There are two versions of the local model.

* **The determinant connection varies.** The manifold is modelled on all the harmonic one-forms
  `ℋ¹_Θ`, of dimension `(2g - 2) n² + 2`. These include the central ones, a space of dimension `2g`.
* **The determinant connection is fixed.** Let `f : P → Q` be a smooth map to a principal
  `U(1)`-bundle, equivariant along the determinant. The connections with the same pushforward to `Q`
  as `Θ` form a submanifold modelled on the trace-free harmonic one-forms, a space of dimension
  `(2g - 2)(n² - 1)`. Every connection near `Θ` with the curvature and the determinant connection of
  `Θ` is equivalent to one of them under a gauge transformation of determinant `1`, that is, one
  which acts trivially on the determinant bundle.

One chart gives both. It matches, for every central one-form `c`, the connections with the
determinant connection of `Θ + c` with the harmonic one-forms of central part `c`.

The statements do not mention the degree, and cover flat connections on bundles of degree zero as
well. They hold for every Lie group structure on the topological group `U(n)` whose model space is a
Euclidean space with `Ad`-invariant inner product.

The gauge transformation of determinant `1` is obtained as follows. A connection near `Θ` is moved
into the slice by `exp ξ` for a section `ξ` of `ad(P)`. If the determinant connection is that of `Θ`
before, then the one after has the form `Θ + η` with `p_𝔷 η = d_Θ (p_𝔷 ξ)`. This form is harmonic
and exact, hence zero. So the central part of `ξ` is parallel and can be removed without changing
the action on the given connection.

## Main results

All in the namespace `TauCeti.AssociatedBundle`.

* `exists_openPartialHomeomorph_pushforwardForm_detCircle_of_adDerivedCohomologyZero_eq_bot`: the
  chart, for a varying and for a fixed determinant connection, and its completeness up to gauge.
* `eventually_exists_detCircle_eq_one_and_smul_eq_and_smoothFormalAdjoint_eq_zero`: the completeness
  for a fixed determinant connection. Given a neighbourhood of `Θ`, for instance the domain of the
  chart, the connections sufficiently near `Θ` with the determinant connection of `Θ` are moved into
  the slice within this neighbourhood by gauge transformations of determinant `1`.
* `finrank_adHarmonicOneForms_unitaryGroup_add_eq`: `dim ℋ¹_Θ = (2g - 2) n² + 2`.
* `finrank_adHarmonicOneForms_inf_ker_adCenterProjection_unitaryGroup_add_eq`: the trace-free
  harmonic one-forms have dimension `(2g - 2)(n² - 1)`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§6 and 9.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Filter Module TauCeti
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

/-! ### The chart and the determinant connection -/

section Chart

variable {k : Type*} [Fintype k] [DecidableEq k]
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
  [IsIsometricSMul (Matrix.unitaryGroup k ℂ) (AdjointModule IU (Matrix.unitaryGroup k ℂ))]
  [ContMDiffVectorBundle ∞ (AdjointModule IU (Matrix.unitaryGroup k ℂ))
    (AdjointBundle IU (Matrix.unitaryGroup k ℂ) P) 𝓘(ℝ, CoordinateSpace n)]
  {β : EU →L[ℝ] EU →L[ℝ] EU}
  (hβ : ∀ a b : GroupLieAlgebra IU (Matrix.unitaryGroup k ℂ), β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IU)
    (ManifoldTotalSpace (Matrix.unitaryGroup k ℂ) P) EU 1}
  (hΘ : IsConnectionForm Θ)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "U" => Matrix.unitaryGroup k ℂ

/-- If a relation between two families matches the values of `q` for each value `c`, it matches the
families. -/
private theorem exists_iff_exists_of_forall {V W : Type*} {R S T : V → Prop} {j : V → W} {y z : W}
    {q : V → V}
    (h : ∀ c, (∃ v, R v ∧ q v = c ∧ j v = y) ↔ ∃ v, S v ∧ T v ∧ q v = c ∧ j v = z) :
    (∃ v, R v ∧ j v = y) ↔ ∃ v, S v ∧ T v ∧ j v = z :=
  ⟨fun ⟨v, hv, hy⟩ ↦ have ⟨w, h₁, h₂, _, h₃⟩ := (h _).1 ⟨v, hv, rfl, hy⟩; ⟨w, h₁, h₂, h₃⟩,
    fun ⟨v, h₁, h₂, h₃⟩ ↦ have ⟨w, hw, _, hy⟩ := (h _).2 ⟨v, h₁, h₂, rfl, h₃⟩; ⟨w, hw, hy⟩⟩

variable {Q : M → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q 𝓘(ℝ, CoordinateSpace n) (𝓡 1)] {f : ∀ x, P x → Q x}
  {hf : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IU) (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1)) ∞
    (fiberwiseMap (F := Matrix.unitaryGroup k ℂ) (F' := Circle) f)}

include hβ in
/-- **Completeness of the Coulomb slice with fixed determinant connection.** Let `Θ` be a connection
form with central curvature on a principal `U(n)`-bundle `P` over a compact Riemannian manifold `M`,
let `f : P → Q` be a smooth map to a principal `U(1)`-bundle which is equivariant along the
determinant, and let `dim M < 2 s`. Let `Θ + ζ` be a smooth connection with the curvature of `Θ` and
`ζ` small in `H^s`, whose determinant connection, the pushforward to `Q`, is that of `Θ + c` for a
harmonic one-form `c` with central values, for instance that of `Θ`. Then `Θ + ζ` is equivalent,
under a gauge transformation of determinant `1`, to a connection `Θ + η` in Coulomb gauge relative
to `Θ` with the same curvature and the same determinant connection, and with `η` small in `H^s`. -/
theorem eventually_exists_detCircle_eq_one_and_smul_eq_and_smoothFormalAdjoint_eq_zero
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hfφ : ∀ x (p : P x) (u : U), f x (op u • p) = op (detCircle u) • f x p)
    {κ : Type*} [Fintype κ]
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n →L[ℝ] AdjointModule IU U) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IU U P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {s : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {V : Set (B.sobolevSpace s)}
    (hV : V ∈ 𝓝 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IU U) hΘ ⊤
    ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms U P I₀ IU 1,
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
      gaugeCurvature β (Θ + (ζ : SmoothForm _ _ EU 1)) = gaugeCurvature β Θ →
      ∀ c ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M),
        adCenterProjection U P I₀ IU 1 c = c →
        pushforwardForm IU (𝓡 1) f hf detCircle (Θ + (ζ : SmoothForm _ _ EU 1)) =
          pushforwardForm IU (𝓡 1) f hf detCircle (Θ + (c : SmoothForm _ _ EU 1)) →
        ∃ η : adTensorialForms U P I₀ IU 1,
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ V ∧
          (covariantDerivative (F := AdjointModule IU U) Θ).smoothFormalAdjoint
              (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
          gaugeCurvature β (Θ + (η : SmoothForm _ _ EU 1)) = gaugeCurvature β Θ ∧
          pushforwardForm IU (𝓡 1) f hf detCircle (Θ + (η : SmoothForm _ _ EU 1)) =
            pushforwardForm IU (𝓡 1) f hf detCircle (Θ + (c : SmoothForm _ _ EU 1)) ∧
          ∃ u : gaugeGroup U P I₀ IU,
            (∀ x, detCircle ((u : ManifoldTotalSpace U P → U) x) = 1) ∧
              u • (Θ + (ζ : SmoothForm _ _ EU 1)) = Θ + (η : SmoothForm _ _ EU 1) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IU U) hΘ ⊤
  filter_upwards [eventually_exists_adCenterProjection_eq_zero_and_mpullback_gaugeMap_eq hβ hΘ hF B
    hs hV] with a ha ζ hζa hζ c hc hc' hζc
  rw [pushforwardForm_detCircle_add_eq_iff_adCenterProjection_eq hΘ hfφ hc'] at hζc
  obtain ⟨ξ, η, hηV, hη, hηF, hξ, hηζ, h⟩ := ha ζ hζa hζ (hζc ▸ hc)
  refine ⟨η, hηV, hη, hηF, (pushforwardForm_detCircle_add_eq_iff_adCenterProjection_eq hΘ hfφ hc'
    η).2 (hηζ.trans hζc), (⟨_, mulInvariantExp_mem_gaugeGroup
      (mem_adTensorialForms.1 ξ.property)⟩ : gaugeGroup U P I₀ IU)⁻¹, fun x ↦ ?_,
    (inv_smul_eq_mpullback _ _).trans h⟩
  rw [Subgroup.coe_inv, Pi.inv_apply, map_inv, inv_eq_one]
  exact detCircle_mulInvariantExp_eq_one_of_centerProjection_eq_zero <|
    (adCenterProjection_val_apply ξ x 0).symm.trans (by
      rw [hξ, Submodule.coe_zero]
      exact SmoothBundleForm.val_zero_apply x 0)

/-- **The local model of a unitary bundle at the central level.** Let `Θ` be a connection form with
central curvature on a principal `U(n)`-bundle `P` over a closed oriented Riemannian surface, with
`H⁰_Θ(𝔰𝔲(n), P) = 0`, and let `f : P → Q` be a smooth map to a principal `U(1)`-bundle which is
equivariant along the determinant, for instance the determinant bundle. For `s > 1` there is a local
homeomorphism `φ` of the space of `ad(P)`-valued one-forms of class `H^s` at `0`, analytic with
analytic inverse and tangent to the identity, with the following properties.

* A point `a` near `0` is a smooth `η` such that `Θ + η` is in Coulomb gauge relative to `Θ` and has
  the curvature of `Θ` if and only if `φ a` is a harmonic one-form. So these connections form an
  analytic submanifold, whose tangent space contains the central harmonic one-forms.
* For every one-form `c` with central values, those of these connections whose determinant
  connection, the pushforward to `Q`, is that of `Θ + c` correspond under `φ` to the harmonic
  one-forms with central part `c`. For `c = 0` these are the connections with the determinant
  connection of `Θ`, and `φ` maps them to the trace-free harmonic one-forms.
* Every smooth connection `Θ + ζ` with the curvature of `Θ` and `ζ` small in `H^s` is gauge
  equivalent to a connection `Θ + η` in this chart.

If `Θ + ζ` has the determinant connection of `Θ`, then `Θ + η` can be chosen with the same
determinant connection, and equivalent to `Θ + ζ` under a gauge transformation of determinant `1`:
see `eventually_exists_detCircle_eq_one_and_smul_eq_and_smoothFormalAdjoint_eq_zero`, for the
neighbourhood `V = φ.source` of `0`. -/
theorem exists_openPartialHomeomorph_pushforwardForm_detCircle_of_adDerivedCohomologyZero_eq_bot
    (o : Manifold.Orientation I₀ M (Fin 2))
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥)
    (hfφ : ∀ x (p : P x) (u : U), f x (op u • p) = op (detCircle u) • f x p)
    {κ : Type*} [Fintype κ]
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
      ((CoordinateSpace n →L[ℝ] AdjointModule IU U) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IU U P x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {s : ℝ} (hs : 1 < s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IU U) hΘ ⊤
    ∃ φ : OpenPartialHomeomorph (B.sobolevSpace s) (B.sobolevSpace s),
      0 ∈ φ.source ∧ φ 0 = 0 ∧ HasStrictFDerivAt φ (.id ℝ (B.sobolevSpace s)) 0 ∧
      ContDiff ℝ ω φ ∧ ContDiffOn ℝ ω φ.symm φ.target ∧
      (∀ a ∈ φ.source,
        (∃ ζ ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M),
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = φ a) ↔
        ∃ η : adTensorialForms U P I₀ IU 1,
          (covariantDerivative (F := AdjointModule IU U) Θ).smoothFormalAdjoint
              (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
          gaugeCurvature β (Θ + (η : SmoothForm _ _ EU 1)) = gaugeCurvature β Θ ∧
            B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a) ∧
      (∀ c : adTensorialForms U P I₀ IU 1, adCenterProjection U P I₀ IU 1 c = c →
        ∀ a ∈ φ.source,
          (∃ ζ ∈ adHarmonicOneForms hΘ (leviCivitaConnection I₀ M),
            adCenterProjection U P I₀ IU 1 ζ = c ∧
              B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = φ a) ↔
          ∃ η : adTensorialForms U P I₀ IU 1,
            (covariantDerivative (F := AdjointModule IU U) Θ).smoothFormalAdjoint
                (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
            gaugeCurvature β (Θ + (η : SmoothForm _ _ EU 1)) = gaugeCurvature β Θ ∧
            pushforwardForm IU (𝓡 1) f hf detCircle (Θ + (η : SmoothForm _ _ EU 1)) =
              pushforwardForm IU (𝓡 1) f hf detCircle (Θ + (c : SmoothForm _ _ EU 1)) ∧
              B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) = a) ∧
      ∀ᶠ a in 𝓝 (0 : B.sobolevSpace s), ∀ ζ : adTensorialForms U P I₀ IU 1,
        B.ofContMDiffSection s (adTensorialOneFormsEquivSection ζ) = a →
        gaugeCurvature β (Θ + (ζ : SmoothForm _ _ EU 1)) = gaugeCurvature β Θ →
        ∃ η : adTensorialForms U P I₀ IU 1,
          B.ofContMDiffSection s (adTensorialOneFormsEquivSection η) ∈ φ.source ∧
          (covariantDerivative (F := AdjointModule IU U) Θ).smoothFormalAdjoint
              (leviCivitaConnection I₀ M) (adTensorialOneFormsEquivSection η) = 0 ∧
          gaugeCurvature β (Θ + (η : SmoothForm _ _ EU 1)) = gaugeCurvature β Θ ∧
          Θ + (η : SmoothForm _ _ EU 1) ∈
            MulAction.orbit (gaugeGroup U P I₀ IU) (Θ + (ζ : SmoothForm _ _ EU 1)) := by
  have hs' : finrank ℝ (CoordinateSpace n) < 2 * s := by
    have hn : (finrank ℝ (CoordinateSpace n) : ℝ) = 2 := by
      rw [← o.card_eq, Fintype.card_fin, Nat.cast_ofNat]
    linarith
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hφc, hcomplete⟩ :=
    exists_openPartialHomeomorph_adCenterProjection_of_range_adCovariantExtDeriv_eq hβ hΘ hF
      ((range_adCovariantExtDeriv_eq_comap_adCenterExactForms_iff hβ o hΘ hF).2 hss) B hs'
  refine ⟨φ, h0, hφ0, hφ', hφ, hφs, fun a ha ↦ exists_iff_exists_of_forall fun c ↦ hφc c a ha,
    fun c hc a ha ↦ (hφc c a ha).trans (exists_congr fun η ↦ ?_), hcomplete⟩
  rw [pushforwardForm_detCircle_add_eq_iff_adCenterProjection_eq hΘ hfφ hc η]

end Chart

/-! ### Dimensions -/

section Dimension

variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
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

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "U" => Matrix.unitaryGroup k ℂ

/-- **The dimension of the local model of a unitary bundle.** Over a closed connected oriented
Riemannian surface of genus `g`, at a connection form `Θ` with central curvature on a principal
`U(n)`-bundle, `n ≠ 0`, with `H⁰_Θ(𝔰𝔲(n), P) = 0`, the harmonic one-forms have dimension
`(2g - 2) n² + 2`, stated here without subtraction. The surface enters through an isomorphism of its
fundamental group with the surface group of genus `g`. -/
theorem finrank_adHarmonicOneForms_unitaryGroup_add_eq
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥) {b₀ : M} {g : ℕ}
    (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup M b₀) :
    finrank ℝ (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)) + 2 * Fintype.card k ^ 2 =
      2 * g * Fintype.card k ^ 2 + 2 := by
  have h := finrank_adHarmonicOneForms_add_eq hβ hΘ hF hss
    (fun u _ hX ↦ Lie.adjointContinuousLinearMap_apply_eq_self_of_mem_center u hX) e
  rwa [finrank_model_unitaryGroup k IU, finrank_centerSubmodule_unitaryGroup, mul_one] at h

/-- **The dimension of the local model with fixed determinant connection.** In the setting of
`finrank_adHarmonicOneForms_unitaryGroup_add_eq`, the harmonic one-forms without central part, the
trace-free ones, have dimension `(2g - 2)(n² - 1)`, stated here without subtraction. -/
theorem finrank_adHarmonicOneForms_inf_ker_adCenterProjection_unitaryGroup_add_eq
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (hss : adDerivedCohomologyZero hβ hΘ = ⊥) {b₀ : M} {g : ℕ}
    (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup M b₀) :
    finrank ℝ (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) ⊓
        LinearMap.ker (adCenterProjection U P I₀ IU 1) :) + 2 * Fintype.card k ^ 2 + 2 * g =
      2 * g * Fintype.card k ^ 2 + 2 := by
  have h := finrank_adHarmonicOneForms_inf_ker_adCenterProjection_add_eq hβ hΘ hF hss
    (fun u _ hX ↦ Lie.adjointContinuousLinearMap_apply_eq_self_of_mem_center u hX) e
  rwa [finrank_model_unitaryGroup k IU, finrank_centerSubmodule_unitaryGroup, mul_one,
    mul_one] at h

end Dimension

end TauCeti.AssociatedBundle
