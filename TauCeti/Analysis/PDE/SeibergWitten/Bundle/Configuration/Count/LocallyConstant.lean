/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.Configuration.Topology
import TauCeti.Analysis.Normed.Operator.InvertibleSegment
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.CanonicalOrientation.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.Continuity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.Sign

/-!
# The canonical sign of a Seiberg–Witten configuration is locally constant

Let `X` be a closed almost Hermitian four-manifold and `s` a smooth `Spinᶜ` structure inducing its
orientation. The canonical sign `ε(c)` of a smooth configuration `c`
(`TauCeti.SpinCStructure.MonopoleConfiguration.canonicalSign`) is the sign of the gauge-fixed
linearization `ℒ_c` of the Seiberg–Witten equations. It is `1` or `-1` when `ℒ_c` is bijective. This
file proves that `ε` is constant near a configuration `c₀` with bijective `ℒ_{c₀}`, in the `H^r`
topology for `dim X < 2 r`.

**Proof.** The operator `ℒ_c : H^r → H^(r - 1)` depends continuously on `c` in the operator norm. So
for `c` near `c₀` all operators on the segment from `ℒ_{c₀}` to `ℒ_c` are invertible. They are
compact perturbations of one complex-linear operator, which orients their determinant lines, and the
sign is constant along such a segment
(`TauCeti.IsSectionElliptic.detLineSign_sobolevCanonicalDetLineOrientation_eq_of_forall_bijective`).

## Main results

* `TauCeti.SpinCStructure.MonopoleConfiguration.eventually_canonicalSign_eq`: the canonical sign is
  constant near a configuration with bijective linearization.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace Topology

namespace TauCeti.SpinCStructure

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
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCountLocallyConstant :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceCountLocallyConstant :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_countLocallyConstantModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceCountLocallyConstant (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
  (hjo : j.IsCompatibleOrientation oX)

/-- The topology on the dual of the negative half-spinor bundle. It is found here, but not when the
type of a partition is elaborated. -/
local instance instTopologicalSpaceTotalSpaceNegativeSpinorDualCountLocallyConstant :
    TopologicalSpace (TotalSpace (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x) :=
  inferInstance

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r t : ℝ}

namespace MonopoleConfiguration

section Segment

variable {κ₃ κ₄ ι κ : Type*} [Fintype κ₃] [Fintype κ₄] [Fintype ι] [Fintype κ]
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n) (ℝ × TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

/-! The linearizations are given short private names. Unification then compares these names, and not
the instances on the bundles. -/

/-- The linearization `ℒ_c : H^r(Λ¹) × H^r(W⁺) → H^t(ℝ ⊕ Λ⁺) × H^t(W⁻)`. -/
private def pairL (h : t + (1 : ℕ) ≤ r) (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :
    P₁.sobolevSpace r × P₂.sobolevSpace r →L[ℝ] P₃.sobolevSpace t × P₄.sobolevSpace t :=
  s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ c.connection.isConnectionForm c.spinor h

/-- The linearization `ℒ_c : H^r(Λ¹ ⊕ W⁺) → H^t((ℝ ⊕ Λ⁺) ⊕ W⁻)`. -/
private def sumL (h : t + (1 : ℕ) ≤ r) (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :
    P.sobolevSpace r →L[ℝ] P'.sobolevSpace t :=
  P.sobolevDifferentialOperatorCLM P'
    (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs
      c.connection.isConnectionForm c.spinor) h

/-- **The canonical sign along invertible segments**, on sections of the direct sums. -/
private theorem canonicalSign_eq_of_forall_bijective_sumL (h : t + (1 : ℕ) = r)
    (c₀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀)
    (hb : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Function.Bijective
      (sumL hs P P' h.le c₀ + τ • (sumL hs P P' h.le c - sumL hs P P' h.le c₀))) :
    c.canonicalSign hs hso hjo = c₀.canonicalSign hs hso hjo := by
  -- Both linearizations are compared with the complex-linear operator at the connection of `c₀`.
  rw [← c.detLineSign_gaugeFixedLinearizationCanonicalOrientation hs hso hjo P P' h,
    ← c₀.detLineSign_gaugeFixedLinearizationCanonicalOrientation hs hso hjo P P' h,
    s.gaugeFixedLinearizationCanonicalOrientation_eq hs hso hjo c.connection.isConnectionForm P P'
      c₀.connection.isConnectionForm c.spinor (ψ' := 0) (fun x v ↦ by simp) h,
    s.gaugeFixedLinearizationCanonicalOrientation_eq hs hso hjo c₀.connection.isConnectionForm P P'
      c₀.connection.isConnectionForm c₀.spinor (ψ' := 0) (fun x v ↦ by simp) h]
  exact IsSectionElliptic.detLineSign_sobolevCanonicalDetLineOrientation_eq_of_forall_bijective
    P P' _ _ _ _ _ _ _ h _ _ _ hb

/-- The two realizations of `ℒ_c` correspond under the isomorphisms with pairs of sections. -/
private theorem pairL_apply_sobolevSpaceProdEquiv (h : t + (1 : ℕ) ≤ r)
    (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) (u : P.sobolevSpace r) :
    pairL hs P₁ P₂ P₃ P₄ h c (P₁.sobolevSpaceProdEquiv P₂ P r u) =
      P₃.sobolevSpaceProdEquiv P₄ P' t (sumL hs P P' h c u) :=
  s.sobolevGaugeFixedLinearizationL_sobolevSpaceProdEquiv hs P₁ P₂ P₃ P₄
    c.connection.isConnectionForm P P' c.spinor h u

/-- The segment between two linearizations on sections of the direct sums is conjugate to the
segment between the linearizations on pairs of sections. -/
private theorem bijective_sumL_add_smul_sub (h : t + (1 : ℕ) ≤ r)
    (c₀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀) {τ : ℝ}
    (hb : Function.Bijective (pairL hs P₁ P₂ P₃ P₄ h c₀ +
      τ • (pairL hs P₁ P₂ P₃ P₄ h c - pairL hs P₁ P₂ P₃ P₄ h c₀))) :
    Function.Bijective (sumL hs P P' h c₀ + τ • (sumL hs P P' h c - sumL hs P P' h c₀)) :=
  (ContinuousLinearMap.bijective_add_smul_sub_iff_of_conj (E := P.sobolevSpace r)
    (F := P'.sobolevSpace t) (E' := P₁.sobolevSpace r × P₂.sobolevSpace r)
    (F' := P₃.sobolevSpace t × P₄.sobolevSpace t)
    (P₁.sobolevSpaceProdEquiv P₂ P r) (P₃.sobolevSpaceProdEquiv P₄ P' t)
    (pairL_apply_sobolevSpaceProdEquiv hs P₁ P₂ P₃ P₄ P P' h c₀)
    (pairL_apply_sobolevSpaceProdEquiv hs P₁ P₂ P₃ P₄ P P' h c) τ).1 hb

end Segment

/-- **The canonical sign is locally constant at nondegenerate configurations.** If the gauge-fixed
linearization is bijective on smooth sections at `c₀`, then the configurations near `c₀` in the
`H^r` topology, `dim X < 2 r`, have the canonical sign of `c₀`. -/
theorem eventually_canonicalSign_eq (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (c₀ : s.MonopoleConfiguration o hQ b ρ hρ I₀)
    (h₀ : Function.Bijective
      (s.gaugeFixedLinearizationSection hs c₀.connection.isConnectionForm c₀.spinor)) :
    ∀ᶠ c in 𝓝 (withSobolevTopologyEquiv P₁ P₂ r c₀),
      ((withSobolevTopologyEquiv P₁ P₂ r).symm c).canonicalSign hs hso hjo =
        c₀.canonicalSign hs hso hjo := by
  obtain ⟨_, ⟨P₃⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := ℝ × TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    (V := fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P₄⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    (V := fun x : X ↦ ((TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
        s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P'⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ] DensityBundle I₀ X x)
  have h : r - 1 + (1 : ℕ) = r := by simp
  have hinv : (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ c₀.connection.isConnectionForm
      c₀.spinor h.le).IsInvertible := ContinuousLinearMap.isInvertible_iff_bijective.2
    ⟨(s.injective_sobolevGaugeFixedLinearizationL_iff hs P₁ P₂ P₃ P₄ _ _ h.le).2 h₀.1,
      (s.surjective_sobolevGaugeFixedLinearizationL_iff hs P₁ P₂ P₃ P₄ _ _ h).2 h₀.2⟩
  have hc := (continuous_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hr h.le).tendsto
    (withSobolevTopologyEquiv P₁ P₂ r c₀)
  simp only [Equiv.symm_apply_apply] at hc
  filter_upwards [hc.eventually hinv.eventually_forall_isInvertible_add_smul_sub] with c hc
  exact canonicalSign_eq_of_forall_bijective_sumL hs hso hjo P P' h c₀ _ fun τ hτ ↦
    bijective_sumL_add_smul_sub hs P₁ P₂ P₃ P₄ P P' h.le c₀ _ (hc τ hτ).bijective

end MonopoleConfiguration

end TauCeti.SpinCStructure
