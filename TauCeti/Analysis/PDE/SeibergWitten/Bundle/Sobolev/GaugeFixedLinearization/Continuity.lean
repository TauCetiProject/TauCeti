/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.Configuration.Topology
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.Basic
import TauCeti.Analysis.Fredholm.ConstantNullity
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.SmoothData
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.InnerProduct

/-!
# Continuity of the gauge-fixed Seiberg–Witten linearization in the configuration

Let `X` be a closed Riemannian four-manifold with a smooth `Spinᶜ` structure. At a smooth
configuration `c = (A, ψ)` the gauge-fixed linearization is

`ℒ_c (θ, φ) = (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`.

This file proves that `ℒ_c : H^r(Λ¹) × H^r(W⁺) → H^t(ℝ ⊕ Λ⁺) × H^t(W⁻)` depends continuously on `c`
for the operator norm, when the configurations carry the `H^r` topology, `4 < 2 r` and `t + 1 ≤ r`.
It follows that the smooth configurations at which `ℒ_c` is injective, surjective or bijective on
smooth sections form open sets.

For a reference connection `A₀` and `A = A₀ + i a`, the components of `ℒ_c` in `Λ⁺` and `W⁻` are the
linearized Seiberg–Witten map with base connection `A₀`
(`TauCeti.SpinCStructure.sobolevMonopoleMapDeriv`) at `(a, ψ)`, which is continuous in `(a, ψ)`
(`TauCeti.SpinCStructure.continuous_sobolevMonopoleMapDeriv`). The component in `ℝ` depends on `c`
only through `Re⟪i ψ, φ⟫`, a bounded bilinear map on `H^r` by the Sobolev multiplication theorem.
Surjectivity is open among all operators between Banach spaces, and injectivity is open near the
Fredholm operator `ℒ_c`. By elliptic regularity both can be tested on smooth sections.

## Main results

* `TauCeti.SpinCStructure.continuous_sobolevGaugeFixedLinearizationL`: `c ↦ ℒ_c` is continuous.
* `TauCeti.SpinCStructure.isOpen_setOf_surjective_gaugeFixedLinearizationSection`,
  `TauCeti.SpinCStructure.isOpen_setOf_injective_gaugeFixedLinearizationSection`,
  `TauCeti.SpinCStructure.isOpen_setOf_bijective_gaugeFixedLinearizationSection`: surjectivity,
  injectivity and bijectivity of `ℒ_c` on smooth sections are open conditions on `c`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open Orientation.HalfSpinModel
open scoped ContDiff Manifold InnerProductSpace Topology

namespace TauCeti.SpinCStructure

/-! ### Operators given by their components -/

section Rows

variable {Y Z₀ Z₁ Z Z₄ : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z₄] [NormedSpace ℝ Z₄]

/-- The operator into `Z × Z₄`, `Z ≃ Z₀ × Z₁`, with components `S` in `Z₀` and `D` in
`Z₁ × Z₄`. -/
private def ofRows (e : Z ≃L[ℝ] Z₀ × Z₁) (S : Y →L[ℝ] Z₀) (D : Y →L[ℝ] Z₁ × Z₄) :
    Y →L[ℝ] Z × Z₄ :=
  (e.symm.toContinuousLinearMap ∘L S.prod (.fst ℝ Z₁ Z₄ ∘L D)).prod (.snd ℝ Z₁ Z₄ ∘L D)

/-- The operator with components `S` and `D` depends continuously on them. -/
private theorem continuous_ofRows {T : Type*} [TopologicalSpace T] (e : Z ≃L[ℝ] Z₀ × Z₁)
    {S : T → Y →L[ℝ] Z₀} {D : T → Y →L[ℝ] Z₁ × Z₄} (hS : Continuous S) (hD : Continuous D) :
    Continuous fun y ↦ ofRows e (S y) (D y) := by
  have h : Continuous fun y ↦ (S y).prod (.fst ℝ Z₁ Z₄ ∘L D y) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hS.prodMk (continuous_const.clm_comp hD))
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    ((continuous_const.clm_comp h).prodMk (continuous_const.clm_comp hD))

/-- A value of `ofRows e S D` is recognized by its components. -/
private theorem eq_ofRows_apply {e : Z ≃L[ℝ] Z₀ × Z₁} {S : Y →L[ℝ] Z₀} {D : Y →L[ℝ] Z₁ × Z₄}
    {u : Y} {z : Z} {z₄ : Z₄} (h : e z = (S u, (D u).1)) (h₄ : z₄ = (D u).2) :
    (z, z₄) = ofRows e S D u :=
  Prod.ext ((ContinuousLinearEquiv.eq_symm_apply e).2 h) h₄

end Rows

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_linearizationContinuityModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceLinearizationContinuity (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The bundle of one-forms `Λ¹ T*X`. -/
local notation "Λ¹X" => fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ 1,
  SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The topology on the dual of the negative half-spinor bundle. It is found here, but not when the
type of `P₄` below is elaborated. -/
local instance instTopologicalSpaceTotalSpaceNegativeSpinorDualLinearizationContinuity :
    TopologicalSpace (TotalSpace (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x) :=
  inferInstance

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelLinearizationContinuity {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) := InnerProductSpace.complexToReal

/-- The smooth variations `(θ, φ)` of a configuration. -/
local notation "Γ(Λ¹⊕W⁺)" => Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) ×
  o.HalfSpinModel hQ b ρ hρ 1, Λ¹X ×ᵇ SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-! ### Continuity on Sobolev spaces -/

variable {κ₀ κ₁ κ₂ κ₃ κ₄ κ₅ : Type*} [Fintype κ₀] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
  [Fintype κ₄] [Fintype κ₅]
  (P₀ : SquareChartPartition κ₀ 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₅ : SquareChartPartition κ₅ 𝓘(ℝ, CoordinateSpace n) (TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n)
    (ℝ × TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r t : ℝ}

/-- The pairing `(ψ, φ) ↦ Re⟪i ψ, φ⟫` on Sobolev spaces. -/
private def sobolevReInnerL (hr : finrank ℝ (CoordinateSpace n) < 2 * r) :
    P₂.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₀.sobolevSpace r :=
  P₀.sobolevInnerL P₂ hr ∘L P₂.sobolevComplexStructureL r

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- The defining formula of `sobolevReInnerL`, stated directly because rewriting with its generated
equation lemma exhausts the heartbeat limit. -/
private theorem sobolevReInnerL_apply (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (ψ φ : P₂.sobolevSpace r) :
    sobolevReInnerL P₀ P₂ hr ψ φ = P₀.sobolevInnerL P₂ hr (P₂.sobolevComplexStructureL r ψ) φ :=
  rfl

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- On smooth spinors, `sobolevReInnerL` is the pointwise pairing. -/
private theorem sobolevReInnerL_ofContMDiffSection (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (ψ φ : Γ(W⁺)) (f : Cₛ^∞⟮I₀; ℝ, Trivial X ℝ⟯)
    (hf : ∀ x, f x = (⟪Complex.I • ψ x, φ x⟫_ℂ).re) :
    sobolevReInnerL P₀ P₂ hr (P₂.ofContMDiffSection r ψ) (P₂.ofContMDiffSection r φ) =
      P₀.ofContMDiffSection r f := by
  rw [sobolevReInnerL_apply,
    SquareChartPartition.sobolevComplexStructureL_ofContMDiffSection,
    SquareChartPartition.sobolevInnerL_ofContMDiffSection]
  refine congrArg _ (ContMDiffSection.ext fun x ↦ ?_)
  rw [hf, ContMDiffSection.clmApply_apply, ContMDiffSection.clmApply_apply,
    ContMDiffRiemannianMetric.toBilinearSection_apply,
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner, inner_real_eq_re_inner ℂ,
    ContMDiffSection.clmApply_apply]
  simp

/-- The three components of the gauge-fixed linearization at `(A, ψ)` on a smooth section `σ` with
components `θ` and `φ`, in terms of `T θ`, `d⁺θ` and `D_A⁺ φ`. -/
private theorem gaugeFixedLinearizationSection_components (A : s.DetConnection I₀) (ψ : Γ(W⁺))
    (σ : Γ(Λ¹⊕W⁺)) (x : X) :
    s.gaugeFixedLinearizationSection hs A.isConnectionForm ψ σ x =
      (((s.abelianDeformationSection o hQ b hs (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ σ) x).1
          + (⟪Complex.I • ψ x, (σ x).2⟫_ℂ).re,
        s.selfDualDerivSection o hQ b hs (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ σ) x -
          s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x (ψ x) (σ x).2),
        s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection I₀ X) rfl
            (isMetricCompatible_leviCivitaConnection I₀) A.isConnectionForm
            (ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ σ) x +
          s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (σ x).1 (ψ x)) := by
  rw [gaugeFixedLinearizationSection_apply, abelianDeformationSection_apply]
  simp only [ContMDiffSection.fstLinearMap_apply]

/-- The change of the connection in the Dirac operator on Sobolev spaces:
`D_A φ = D_{A₀} φ + (i / 2) c(a♯) φ` for `A = A₀ + i a`. -/
private theorem sobolevDiracL_eq_add_relativeOneForm (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (ht : t + 1 ≤ r) (htr : t ≤ r) (A₀ A : s.DetConnection I₀) (φ : P₂.sobolevSpace r) :
    sobolevDiracL hs ht (leviCivitaConnection I₀ X) (isMetricCompatible_leviCivitaConnection I₀)
        A.isConnectionForm rfl P₂ P₄ φ =
      sobolevDiracL hs ht (leviCivitaConnection I₀ X) (isMetricCompatible_leviCivitaConnection I₀)
          A₀.isConnectionForm rfl P₂ P₄ φ +
        P₄.inclusion htr (sobolevHalfCliffordOneFormL hs P₁ hr rfl P₂ P₄
          (P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection (relativeOneForm A₀ A)))
            φ) := by
  have key {B : SmoothForm (ModelWithCorners.prod I₀ (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
      (hB : IsConnectionForm B) {θ : SmoothForm I₀ X ℝ 1}
      (h : B = A₀.val + SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
          (SmoothForm.mapCoeff realToCircleLieAlgebra θ)) :
      sobolevDiracL hs ht (leviCivitaConnection I₀ X) (isMetricCompatible_leviCivitaConnection I₀)
          hB rfl P₂ P₄ φ =
        sobolevDiracL hs ht (leviCivitaConnection I₀ X)
            (isMetricCompatible_leviCivitaConnection I₀) A₀.isConnectionForm rfl P₂ P₄ φ +
          P₄.inclusion htr (sobolevHalfCliffordOneFormL hs P₁ hr rfl P₂ P₄
            (P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ)) φ) := by
    subst h
    exact sobolevDiracL_add_mpullback_proj_mapCoeff hs P₁ hr ht _ _ A₀.isConnectionForm θ hB rfl
      P₂ P₄ φ
  exact key A.isConnectionForm (coe_eq_add_mpullback_relativeOneForm A₀ A)

/-- The gauge-fixed linearization in the coordinates `y = (a, ψ)` of the configuration
`(A₀ + i a, ψ)`. Its components in `Λ⁺` and `W⁻` are the linearized Seiberg–Witten map with base
connection `A₀`, and its component in `ℝ` is `2 div θ♯ + Re⟪i ψ, φ⟫`. -/
private def linearizationInCoordinates (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (h : t + (1 : ℕ) ≤ r) (ht : t + 1 ≤ r) (htr : t ≤ r) (A₀ : s.DetConnection I₀)
    (y : P₁.sobolevSpace r × P₂.sobolevSpace r) :
    P₁.sobolevSpace r × P₂.sobolevSpace r →L[ℝ] P₃.sobolevSpace t × P₄.sobolevSpace t :=
  ofRows (P₀.sobolevSpaceProdEquiv P₅ P₃ t)
    (.fst ℝ _ _ ∘L (P₀.sobolevSpaceProdEquiv P₅ P₃ t).toContinuousLinearMap ∘L
      s.sobolevAbelianDeformationL hs P₁ P₃ h ∘L .fst ℝ _ _ +
        P₀.inclusion htr ∘L sobolevReInnerL P₀ P₂ hr y.2 ∘L .snd ℝ _ _)
    (sobolevMonopoleMapDeriv hs P₁ P₅ hr ht (leviCivitaConnection I₀ X)
      (isMetricCompatible_leviCivitaConnection I₀) A₀.isConnectionForm rfl P₂ P₄ y.1 y.2 ∘L
        .inl ℝ _ _)

/-- The gauge-fixed linearization is continuous in the coordinates of the configuration. -/
private theorem continuous_linearizationInCoordinates (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (h : t + (1 : ℕ) ≤ r) (ht : t + 1 ≤ r) (htr : t ≤ r) (A₀ : s.DetConnection I₀) :
    Continuous (linearizationInCoordinates hs P₀ P₅ P₁ P₂ P₃ P₄ hr h ht htr A₀) :=
  continuous_ofRows _
    (continuous_const.add
      (continuous_const.clm_comp
        (((sobolevReInnerL P₀ P₂ hr).continuous.comp continuous_snd).clm_comp continuous_const)))
    ((continuous_sobolevMonopoleMapDeriv hs P₁ P₅ hr ht (leviCivitaConnection I₀ X)
      (isMetricCompatible_leviCivitaConnection I₀) A₀.isConnectionForm rfl P₂ P₄).clm_comp
        continuous_const)

/-- A value of `linearizationInCoordinates` is recognized by its components. -/
private theorem eq_linearizationInCoordinates_apply (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (h : t + (1 : ℕ) ≤ r) (ht : t + 1 ≤ r) (htr : t ≤ r)
    (A₀ : s.DetConnection I₀) {a θ : P₁.sobolevSpace r} {ψ φ : P₂.sobolevSpace r}
    {z : P₃.sobolevSpace t} {z₄ : P₄.sobolevSpace t}
    (h₀ : (P₀.sobolevSpaceProdEquiv P₅ P₃ t z).1 = (P₀.sobolevSpaceProdEquiv P₅ P₃ t
        (s.sobolevAbelianDeformationL hs P₁ P₃ h θ)).1 +
      P₀.inclusion htr (sobolevReInnerL P₀ P₂ hr ψ φ))
    (h₁ : (P₀.sobolevSpaceProdEquiv P₅ P₃ t z).2 = sobolevSelfDualDerivL hs P₁ P₅ ht θ -
      P₅.inclusion htr (s.sobolevQuadraticTwoFormSelfDualPolarL P₂ P₅ hr ψ φ))
    (h₄ : z₄ = sobolevDiracL hs ht (leviCivitaConnection I₀ X)
        (isMetricCompatible_leviCivitaConnection I₀) A₀.isConnectionForm rfl P₂ P₄ φ +
      P₄.inclusion htr (sobolevHalfCliffordOneFormL hs P₁ hr rfl P₂ P₄ a φ +
        sobolevHalfCliffordOneFormL hs P₁ hr rfl P₂ P₄ θ ψ)) :
    (z, z₄) = linearizationInCoordinates hs P₀ P₅ P₁ P₂ P₃ P₄ hr h ht htr A₀ (a, ψ) (θ, φ) := by
  have hD := sobolevMonopoleMapDeriv_apply hs P₁ P₅ hr ht (leviCivitaConnection I₀ X)
    (isMetricCompatible_leviCivitaConnection I₀) A₀.isConnectionForm rfl P₂ P₄ a ψ ((θ, φ), 0)
  exact eq_ofRows_apply
    (Prod.ext h₀ (h₁.trans ((sub_zero _).symm.trans (congrArg Prod.fst hD).symm)))
    (h₄.trans (congrArg Prod.snd hD).symm)

/-- The component of the gauge-fixed linearization in `ℝ` on smooth sections. -/
private theorem ofContMDiffSection_gaugeFixedLinearizationSection_fst_fst
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (h : t + (1 : ℕ) ≤ r) (htr : t ≤ r)
    (A : s.DetConnection I₀) (ψ : Γ(W⁺)) (σ : Γ(Λ¹⊕W⁺)) :
    (P₀.sobolevSpaceProdEquiv P₅ P₃ t (P₃.ofContMDiffSection t
        (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _
          (s.gaugeFixedLinearizationSection hs A.isConnectionForm ψ σ)))).1 =
      (P₀.sobolevSpaceProdEquiv P₅ P₃ t (s.sobolevAbelianDeformationL hs P₁ P₃ h
          (P₁.ofContMDiffSection r (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ σ)))).1 +
        P₀.inclusion htr (sobolevReInnerL P₀ P₂ hr (P₂.ofContMDiffSection r ψ)
          (P₂.ofContMDiffSection r (ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ σ))) := by
  rw [SquareChartPartition.sobolevSpaceProdEquiv_ofContMDiffSection,
    sobolevAbelianDeformationL_ofContMDiffSection,
    SquareChartPartition.sobolevSpaceProdEquiv_ofContMDiffSection,
    sobolevReInnerL_ofContMDiffSection P₀ P₂ hr ψ _
      (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _
          (s.gaugeFixedLinearizationSection hs A.isConnectionForm ψ σ)) -
        ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ (s.abelianDeformationSection o hQ b hs
          (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ σ))) fun x ↦ ?_,
    SquareChartPartition.inclusion_ofContMDiffSection, map_sub, add_sub_cancel]
  rw [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.fstLinearMap_apply,
    ContMDiffSection.fstLinearMap_apply, ContMDiffSection.fstLinearMap_apply,
    ContMDiffSection.sndLinearMap_apply, gaugeFixedLinearizationSection_components hs A ψ σ x]
  exact add_sub_cancel_left _ _

/-- The component of the gauge-fixed linearization in `Λ⁺` on smooth sections. -/
private theorem ofContMDiffSection_gaugeFixedLinearizationSection_fst_snd
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (ht : t + 1 ≤ r) (htr : t ≤ r)
    (A : s.DetConnection I₀) (ψ : Γ(W⁺)) (σ : Γ(Λ¹⊕W⁺)) :
    (P₀.sobolevSpaceProdEquiv P₅ P₃ t (P₃.ofContMDiffSection t
        (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _
          (s.gaugeFixedLinearizationSection hs A.isConnectionForm ψ σ)))).2 =
      sobolevSelfDualDerivL hs P₁ P₅ ht
          (P₁.ofContMDiffSection r (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ σ)) -
        P₅.inclusion htr (s.sobolevQuadraticTwoFormSelfDualPolarL P₂ P₅ hr
          (P₂.ofContMDiffSection r ψ)
          (P₂.ofContMDiffSection r (ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ σ))) := by
  rw [SquareChartPartition.sobolevSpaceProdEquiv_ofContMDiffSection,
    sobolevSelfDualDerivL_ofContMDiffSection,
    sobolevQuadraticTwoFormSelfDualPolarL_ofContMDiffSection,
    SquareChartPartition.inclusion_ofContMDiffSection, ← map_sub]
  refine congrArg _ (ContMDiffSection.ext fun x ↦ ?_)
  rw [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.sndLinearMap_apply,
    ContMDiffSection.fstLinearMap_apply, gaugeFixedLinearizationSection_components hs A ψ σ x,
    ContMDiffSection.clmApply_apply, ContMDiffSection.clmApply_apply,
    bilinearSection_quadraticTwoFormSelfDualPolarL_apply, ContMDiffSection.sndLinearMap_apply]

/-- The component of the gauge-fixed linearization in `W⁻` on smooth sections. -/
private theorem ofContMDiffSection_gaugeFixedLinearizationSection_snd
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (ht : t + 1 ≤ r) (htr : t ≤ r)
    (A₀ A : s.DetConnection I₀) (ψ : Γ(W⁺)) (σ : Γ(Λ¹⊕W⁺)) :
    P₄.ofContMDiffSection t (ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _
        (s.gaugeFixedLinearizationSection hs A.isConnectionForm ψ σ)) =
      sobolevDiracL hs ht (leviCivitaConnection I₀ X) (isMetricCompatible_leviCivitaConnection I₀)
          A₀.isConnectionForm rfl P₂ P₄
          (P₂.ofContMDiffSection r (ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ σ)) +
        P₄.inclusion htr (sobolevHalfCliffordOneFormL hs P₁ hr rfl P₂ P₄
            (P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection (relativeOneForm A₀ A)))
            (P₂.ofContMDiffSection r (ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ σ)) +
          sobolevHalfCliffordOneFormL hs P₁ hr rfl P₂ P₄
            (P₁.ofContMDiffSection r (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ σ))
            (P₂.ofContMDiffSection r ψ)) := by
  rw [map_add, ← add_assoc, ← sobolevDiracL_eq_add_relativeOneForm hs P₁ P₂ P₄ hr ht htr A₀ A,
    sobolevDiracL_ofContMDiffSection, sobolevHalfCliffordOneFormL_ofContMDiffSection,
    SquareChartPartition.inclusion_ofContMDiffSection, ← map_add]
  refine congrArg _ (ContMDiffSection.ext fun x ↦ ?_)
  rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.sndLinearMap_apply,
    gaugeFixedLinearizationSection_components hs A ψ σ x]
  simp only [ContMDiffSection.coeFn_mk, ContMDiffSection.fstLinearMap_apply]

/-- On smooth sections, `linearizationInCoordinates` is the gauge-fixed linearization. -/
private theorem ofContMDiffSection_gaugeFixedLinearizationSection_eq
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (h : t + (1 : ℕ) ≤ r) (ht : t + 1 ≤ r)
    (htr : t ≤ r)
    (A₀ A : s.DetConnection I₀) (ψ : Γ(W⁺)) (σ : Γ(Λ¹⊕W⁺)) :
    (P₃.ofContMDiffSection t (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _
        (s.gaugeFixedLinearizationSection hs A.isConnectionForm ψ σ)),
      P₄.ofContMDiffSection t (ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _
        (s.gaugeFixedLinearizationSection hs A.isConnectionForm ψ σ))) =
      linearizationInCoordinates hs P₀ P₅ P₁ P₂ P₃ P₄ hr h ht htr A₀
        (P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection (relativeOneForm A₀ A)),
          P₂.ofContMDiffSection r ψ)
        (P₁.ofContMDiffSection r (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ σ),
          P₂.ofContMDiffSection r (ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ σ)) := by
  have h₀ := ofContMDiffSection_gaugeFixedLinearizationSection_fst_fst hs P₀ P₅ P₁ P₂ P₃ hr h htr
    A ψ σ
  have h₁ := ofContMDiffSection_gaugeFixedLinearizationSection_fst_snd hs P₀ P₅ P₁ P₂ P₃ hr ht htr
    A ψ σ
  have h₄ := ofContMDiffSection_gaugeFixedLinearizationSection_snd hs P₁ P₂ P₄ hr ht htr A₀ A ψ σ
  exact eq_linearizationInCoordinates_apply hs P₀ P₅ P₁ P₂ P₃ P₄ hr h ht htr A₀ h₀ h₁ h₄

/-- At the coordinates of a configuration `c`, `linearizationInCoordinates` is `ℒ_c`. -/
private theorem sobolevGaugeFixedLinearizationL_eq_linearizationInCoordinates
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (h : t + (1 : ℕ) ≤ r) (ht : t + 1 ≤ r)
    (htr : t ≤ r)
    (A₀ : s.DetConnection I₀) (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :
    s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ c.connection.isConnectionForm c.spinor h =
      linearizationInCoordinates hs P₀ P₅ P₁ P₂ P₃ P₄ hr h ht htr A₀
        (MonopoleConfiguration.sobolevCoordinates P₁ P₂ r A₀ c) := by
  refine SquareChartPartition.continuousLinearMap_prod_ext fun θ φ ↦ ?_
  have hσ := (ContMDiffSection.prodLinearEquiv ℝ I₀ _ _ ∞ _ _).apply_symm_apply (θ, φ)
  rw [ContMDiffSection.prodLinearEquiv_apply, Prod.mk.injEq] at hσ
  have h := ofContMDiffSection_gaugeFixedLinearizationSection_eq hs P₀ P₅ P₁ P₂ P₃ P₄ hr h ht htr
    A₀ c.connection c.spinor ((ContMDiffSection.prodLinearEquiv ℝ I₀ _ _ ∞ _ _).symm (θ, φ))
  rw [hσ.1, hσ.2, ← MonopoleConfiguration.sobolevCoordinates_fst P₁ P₂ r A₀ c,
    ← MonopoleConfiguration.sobolevCoordinates_snd P₁ P₂ r A₀ c] at h
  exact (sobolevGaugeFixedLinearizationL_ofContMDiffSection ..).trans h

/-- **The gauge-fixed linearization depends continuously on the configuration.** Give the smooth
configurations `c = (A, ψ)` the `H^r` topology, with `dim X = 4 < 2 r`. For `t + 1 ≤ r` the
linearization `ℒ_c : H^r(Λ¹) × H^r(W⁺) → H^t(ℝ ⊕ Λ⁺) × H^t(W⁻)` is continuous in `c` for the
operator norm. -/
theorem continuous_sobolevGaugeFixedLinearizationL (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (h : t + (1 : ℕ) ≤ r) :
    Continuous fun c' : MonopoleConfiguration.WithSobolevTopology P₁ P₂ r ↦
      let c := (MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm c'
      s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ c.connection.isConnectionForm c.spinor
        h := by
  obtain ⟨_, ⟨P₀⟩⟩ := exists_squareChartPartition (I := I₀) (F := ℝ →L[ℝ] ℝ)
    (V := fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P₅⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    (V := fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x)
  have ht : t + 1 ≤ r := by exact_mod_cast h
  have htr : t ≤ r := by linarith
  refine continuous_iff_continuousAt.2 fun c₀ ↦ ?_
  -- The connection of `c₀` is the reference connection near `c₀`.
  let A₀ := ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm c₀).connection
  exact (((continuous_linearizationInCoordinates hs P₀ P₅ P₁ P₂ P₃ P₄ hr h ht htr A₀).comp
    (MonopoleConfiguration.isInducing_sobolevCoordinates P₁ P₂ r A₀).continuous).congr fun _ ↦
      (sobolevGaugeFixedLinearizationL_eq_linearizationInCoordinates hs P₀ P₅ P₁ P₂ P₃ P₄ hr h ht
        htr A₀ _).symm).continuousAt

/-! ### Open conditions on the linearization -/

/-- A condition `p` on the smooth configurations is open in the `H^r` topology, for
`dim X = 4 < 2 r`, if for all square chart partitions `P₃` and `P₄` defining `H^(r - 1)` it is a
condition `q` on the operators `ℒ_c : H^r → H^(r - 1)` which holds near each `ℒ_c` with `p c`. -/
private theorem isOpen_preimage_setOf_of_sobolevGaugeFixedLinearizationL
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) {p : s.MonopoleConfiguration o hQ b ρ hρ I₀ → Prop}
    (hp : ∀ {n₃ n₄ : ℕ} (P₃ : SquareChartPartition (Fin n₃) I₀ (ℝ × Λ⁺ →L[ℝ] ℝ)
        fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ] DensityBundle I₀ X x)
      (P₄ : SquareChartPartition (Fin n₄) I₀ (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
        fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x)
      (h : r - 1 + (1 : ℕ) = r),
      ∃ q : (P₁.sobolevSpace r × P₂.sobolevSpace r →L[ℝ]
          P₃.sobolevSpace (r - 1) × P₄.sobolevSpace (r - 1)) → Prop,
        (∀ c, p c ↔ q (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄
          c.connection.isConnectionForm c.spinor h.le)) ∧
        ∀ c, p c → ∀ᶠ L in 𝓝 (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄
          c.connection.isConnectionForm c.spinor h.le), q L) :
    IsOpen ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm ⁻¹' {c | p c}) := by
  obtain ⟨_, ⟨P₃⟩⟩ := exists_squareChartPartition (I := I₀) (F := ℝ × Λ⁺ →L[ℝ] ℝ)
    (V := fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P₄⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x)
  have h : r - 1 + (1 : ℕ) = r := by simp
  obtain ⟨q, hpq, hq⟩ := hp P₃ P₄ h
  exact isOpen_iff_eventually.2 fun c hc ↦
    ((continuous_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hr h.le).continuousAt.eventually
      (hq _ hc)).mono fun c' hc' ↦ (hpq _).2 hc'

/-- **Surjectivity of the gauge-fixed linearization is an open condition**: the smooth
configurations at which `ℒ` is surjective on smooth sections form an open set in the `H^r` topology,
for `dim X = 4 < 2 r`. -/
theorem isOpen_setOf_surjective_gaugeFixedLinearizationSection
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) :
    IsOpen ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm ⁻¹'
      {c | Function.Surjective
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)}) :=
  isOpen_preimage_setOf_of_sobolevGaugeFixedLinearizationL hs P₁ P₂ hr fun P₃ P₄ h ↦
    ⟨fun L ↦ Function.Surjective L,
      fun _ ↦ (s.surjective_sobolevGaugeFixedLinearizationL_iff hs P₁ P₂ P₃ P₄ _ _ h).symm,
      fun _ hc ↦ TauCeti.isOpen_setOf_surjective_of_completeSpace.mem_nhds
        ((s.surjective_sobolevGaugeFixedLinearizationL_iff hs P₁ P₂ P₃ P₄ _ _ h).2 hc)⟩

/-- **Injectivity of the gauge-fixed linearization is an open condition**: the smooth configurations
at which `ℒ` is injective on smooth sections form an open set in the `H^r` topology, for
`dim X = 4 < 2 r`. -/
theorem isOpen_setOf_injective_gaugeFixedLinearizationSection
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) :
    IsOpen ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm ⁻¹'
      {c | Function.Injective
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)}) :=
  isOpen_preimage_setOf_of_sobolevGaugeFixedLinearizationL hs P₁ P₂ hr fun P₃ P₄ h ↦
    ⟨fun L ↦ Function.Injective L,
      fun _ ↦ (s.injective_sobolevGaugeFixedLinearizationL_iff hs P₁ P₂ P₃ P₄ _ _ h.le).symm,
      fun _ hc ↦ (s.isFredholm_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ _ _ h
        ).eventually_injective (T := id) continuousAt_id
          ((s.injective_sobolevGaugeFixedLinearizationL_iff hs P₁ P₂ P₃ P₄ _ _ h.le).2 hc)⟩

/-- **Bijectivity of the gauge-fixed linearization is an open condition**: the nondegenerate smooth
configurations form an open set in the `H^r` topology, for `dim X = 4 < 2 r`. -/
theorem isOpen_setOf_bijective_gaugeFixedLinearizationSection
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) :
    IsOpen ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm ⁻¹'
      {c | Function.Bijective
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)}) :=
  (isOpen_setOf_injective_gaugeFixedLinearizationSection hs P₁ P₂ hr).inter
    (isOpen_setOf_surjective_gaugeFixedLinearizationSection hs P₁ P₂ hr)

end TauCeti.SpinCStructure
