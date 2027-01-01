/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.CanonicalOrientation
public import TauCeti.Analysis.PDE.SeibergWitten.ConjugationSign.Canonical

/-!
# Two orientations of the gauge-fixed linearized Seiberg–Witten equations

Let `X` be a closed almost Hermitian four-manifold with almost complex structure `j`, and let `s` be
a smooth `Spinᶜ` structure on `X` inducing the orientation of `j`. The determinant line of the
gauge-fixed linearization `ℒ_ψ` of the Seiberg–Witten equations at a connection `A` and a positive
spinor `ψ` has two orientations.

* `TauCeti.SpinCStructure.gaugeFixedLinearizationOrientation` depends on an element `x ≠ 0` of the
  determinant line of the abelian deformation operator `T θ = (2 div θ♯, d⁺θ)`, that is on a
  homology orientation of `X`, and is transported from `ℒ_0 = T ⊕ D_A⁺`. It is defined on every
  four-manifold.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationCanonicalOrientation` depends on `j`, and is
  transported from the complex-linear end `L₁` of Taubes's homotopy. It is the orientation for which
  the linearization at a large multiple of the canonical spinor has sign `+1`.

The almost complex structure also orients `det T`, since `T` is a compact perturbation of the
complex-linear operator `T₁`, the end of the homotopy `T_t` of abelian deformation operators. This
is `TauCeti.SpinCStructure.abelianDeformationCanonicalOrientation`. The main result
(`TauCeti.SpinCStructure.`
`detLineSign_gaugeFixedLinearizationCanonicalOrientation_eq_gaugeFixedLinearizationOrientation`)
says that **the two orientations of `det ℒ_ψ` give the same sign when `x` lies in this canonical
orientation of `det T`**. So a sign computed with `j` is the sign for the homology orientation given
by `j` through `T₁`. This is Taubes's canonical homology orientation
`TauCeti.SeibergWitten.canonicalHomologyOrientation`, by
`TauCeti.SpinCStructure.map_abelianDeformationCanonicalOrientation_eq_canonicalHomologyOrientation`
in `TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.`
`CanonicalOrientation.HomologyOrientation`.

The two orientations are defined on different realizations of `ℒ_ψ`: the first on pairs of Sobolev
sections of `Λ¹` and `W⁺`, the second on Sobolev sections of `Λ¹ ⊕ W⁺`. They are compared through
the isomorphism of these spaces, which intertwines the two realizations
(`TauCeti.SpinCStructure.sobolevGaugeFixedLinearizationL_sobolevSpaceProdEquiv`).

## Main definitions

* `TauCeti.SpinCStructure.abelianDeformationCanonicalOrientation`: the orientation of `det T` given
  by an almost complex structure.

## Main results

* `TauCeti.SpinCStructure.isCompactOperator_sobolevAbelianDeformationL_sub`: `T` is a compact
  perturbation of `T₁` on Sobolev spaces.
* `TauCeti.SpinCStructure.sobolevGaugeFixedLinearizationL_sobolevSpaceProdEquiv`: the two
  realizations of `ℒ_ψ` correspond.
* `TauCeti.SpinCStructure.`
  `detLineSign_gaugeFixedLinearizationCanonicalOrientation_eq_gaugeFixedLinearizationOrientation`:
  the two orientations of `det ℒ_ψ` have the same determinant sign.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup MeasureTheory
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace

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
  (s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceSobolevCanonicalOrientation :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceSobolevCanonicalOrientation :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_sobolevCanonicalOrientationModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceSobolevCanonicalOrientation (x : X) :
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
local instance instTopologicalSpaceTotalSpaceNegativeSpinorDualSobolevCanonicalOrientation :
    TopologicalSpace (TotalSpace (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x) :=
  inferInstance

variable {κ₁ κ₂ κ₃ κ₄ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Fintype κ₄]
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

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
  (hjo : j.IsCompatibleOrientation oX) (hA' : IsConnectionForm A')

/-! ### The canonical orientation of the abelian deformation operator -/

/-- The operator `T : H^r(Λ¹) → H^t(ℝ ⊕ Λ⁺)` is a compact perturbation of `T₁`. -/
theorem isCompactOperator_sobolevAbelianDeformationL_sub (h : t + (1 : ℕ) ≤ r) :
    IsCompactOperator ⇑(s.sobolevAbelianDeformationL hs P₁ P₃ h -
      P₁.sobolevDifferentialOperatorCLM P₃
        (s.abelianDeformationHomotopySection_mem_differentialOperators_one hs hso hjo 1) h) := by
  rw [sobolevAbelianDeformationL_def]
  exact P₁.isCompactOperator_sobolevDifferentialOperatorCLM_sub P₃ _ _
    (sub_mem_comm_iff.1
      (s.abelianDeformationHomotopySection_sub_mem_differentialOperators_zero hs hso hjo 1))
    h h (by push_cast at h ⊢; linarith)

/-- **The canonical orientation of the determinant line of the abelian deformation operator** `T`,
given by an almost complex structure `j`: the operator `T θ = (2 div θ♯, d⁺θ)` on Sobolev spaces is
a compact perturbation of the operator `T₁` at the end of Taubes's homotopy, which is complex linear
and Fredholm, and the complex orientation of `det T₁` is transported to `det T`. Since `dim ker T =
b₁` and `dim coker T = b₀ + b₂⁺`, this is a homology orientation given by `j` through `T₁`. It
is `TauCeti.SeibergWitten.canonicalHomologyOrientation`, by
`TauCeti.SpinCStructure.map_abelianDeformationCanonicalOrientation_eq_canonicalHomologyOrientation`.
-/
def abelianDeformationCanonicalOrientation (h : t + (1 : ℕ) = r) :
    ContinuousLinearMap.DetLineOrientation (E := P₁.sobolevSpace r) (F := P₃.sobolevSpace t)
      (s.sobolevAbelianDeformationL hs P₁ P₃ h.le) :=
  IsComplexLinearMap.canonicalDetLineOrientation (E := P₁.sobolevSpace r) (F := P₃.sobolevSpace t)
    (P₁.isComplexLinearMap_sobolevDifferentialOperatorCLM P₃
      j.covectorSectionComplexStructure_mem_differentialOperators_zero
      (s.abelianDeformationTargetComplexStructure_mem_differentialOperators_zero hs hso hjo)
      (s.abelianDeformationHomotopySection_mem_differentialOperators_one hs hso hjo 1)
      (s.isComplexLinearMap_abelianDeformationHomotopySection_one hs hso hjo) h.le)
    ((s.isSectionElliptic_abelianDeformationHomotopySection hs hso hjo 1
      ).isFredholm_sobolevDifferentialOperatorCLM P₁ P₃ h)
    (s.isCompactOperator_sobolevAbelianDeformationL_sub hs P₁ P₃ hso hjo h.le)

/-- The canonical orientation of `det T` is the canonical orientation
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`) of `T` as a compact perturbation of the
complex-linear operator `T₁`. -/
theorem abelianDeformationCanonicalOrientation_def (h : t + (1 : ℕ) = r) :
    s.abelianDeformationCanonicalOrientation hs P₁ P₃ hso hjo h =
      IsComplexLinearMap.canonicalDetLineOrientation (E := P₁.sobolevSpace r)
        (F := P₃.sobolevSpace t)
        (P₁.isComplexLinearMap_sobolevDifferentialOperatorCLM P₃
          j.covectorSectionComplexStructure_mem_differentialOperators_zero
          (s.abelianDeformationTargetComplexStructure_mem_differentialOperators_zero hs hso hjo)
          (s.abelianDeformationHomotopySection_mem_differentialOperators_one hs hso hjo 1)
          (s.isComplexLinearMap_abelianDeformationHomotopySection_one hs hso hjo) h.le)
        ((s.isSectionElliptic_abelianDeformationHomotopySection hs hso hjo 1
          ).isFredholm_sobolevDifferentialOperatorCLM P₁ P₃ h)
        (s.isCompactOperator_sobolevAbelianDeformationL_sub hs P₁ P₃ hso hjo h.le) :=
  (rfl)

/-! ### The two realizations of the linearization -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (P : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

/-- **The gauge-fixed linearization on sections of the direct sums and on pairs of sections**: the
isomorphisms `H^r(Λ¹ ⊕ W⁺) ≃ H^r(Λ¹) × H^r(W⁺)` and
`H^t((ℝ ⊕ Λ⁺) ⊕ W⁻) ≃ H^t(ℝ ⊕ Λ⁺) × H^t(W⁻)` intertwine the two realizations of `ℒ_ψ`. -/
theorem sobolevGaugeFixedLinearizationL_sobolevSpaceProdEquiv (ψ : Γ(W⁺)) (h : t + (1 : ℕ) ≤ r)
    (u : P.sobolevSpace r) :
    s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h (P₁.sobolevSpaceProdEquiv P₂ P r u) =
      P₃.sobolevSpaceProdEquiv P₄ P' t (P.sobolevDifferentialOperatorCLM P'
        (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) h u) := by
  rw [sobolevGaugeFixedLinearizationL_def]
  exact (P₁.sobolevSpaceProdEquiv_sobolevDifferentialOperatorCLM P₂ P P₃ P₄ P' _ h u).symm

/-! ### Comparison of the two orientations

The spaces, the operators and the complex structures of the realization on direct sums are given
short private names. Unification then compares these names, and not the instances on the bundles. -/

/-- The isomorphism `H^r(Λ¹ ⊕ W⁺) ≃ H^r(Λ¹) × H^r(W⁺)`. -/
private def pairDomainEquiv (r : ℝ) :
    P.sobolevSpace r ≃L[ℝ] P₁.sobolevSpace r × P₂.sobolevSpace r :=
  P₁.sobolevSpaceProdEquiv P₂ P r

/-- The isomorphism `H^t((ℝ ⊕ Λ⁺) ⊕ W⁻) ≃ H^t(ℝ ⊕ Λ⁺) × H^t(W⁻)`. -/
private def pairCodomainEquiv (t : ℝ) :
    P'.sobolevSpace t ≃L[ℝ] P₃.sobolevSpace t × P₄.sobolevSpace t :=
  P₃.sobolevSpaceProdEquiv P₄ P' t

/-- The complex structure of `H^r(Λ¹ ⊕ W⁺)`. -/
private def pairDomainJ (r : ℝ) : AlmostComplexStructure (P.sobolevSpace r) :=
  P.sobolevSpaceComplexStructure
    (s.variationComplexStructure_mem_differentialOperators_zero (j := j)) r

/-- The complex structure of `H^t((ℝ ⊕ Λ⁺) ⊕ W⁻)`. -/
private def pairCodomainJ (t : ℝ) : AlmostComplexStructure (P'.sobolevSpace t) :=
  P'.sobolevSpaceComplexStructure
    (s.gaugeFixedTargetComplexStructure_mem_differentialOperators_zero hs hso hjo) t

/-- The complex structure of `H^t(ℝ ⊕ Λ⁺)`. -/
private def abelianCodomainJ (t : ℝ) : AlmostComplexStructure (P₃.sobolevSpace t) :=
  P₃.sobolevSpaceComplexStructure
    (s.abelianDeformationTargetComplexStructure_mem_differentialOperators_zero hs hso hjo) t

/-- The complex-linear operator `T₁ : H^r(Λ¹) → H^t(ℝ ⊕ Λ⁺)`. -/
private def abelianL₁ (h : t + (1 : ℕ) ≤ r) : P₁.sobolevSpace r →L[ℝ] P₃.sobolevSpace t :=
  P₁.sobolevDifferentialOperatorCLM P₃
    (s.abelianDeformationHomotopySection_mem_differentialOperators_one hs hso hjo 1) h

/-- The complex-linear operator `L₁ : H^r(Λ¹ ⊕ W⁺) → H^t((ℝ ⊕ Λ⁺) ⊕ W⁻)` at the zero spinor. -/
private def pairL₁ (h : t + (1 : ℕ) ≤ r) : P.sobolevSpace r →L[ℝ] P'.sobolevSpace t :=
  P.sobolevDifferentialOperatorCLM P'
    (s.gaugeFixedLinearizationHomotopySection_mem_differentialOperators_one hs hso hjo hA' 1
      (0 : Γ(W⁺))) h

/-- The linearization `ℒ_ψ : H^r(Λ¹ ⊕ W⁺) → H^t((ℝ ⊕ Λ⁺) ⊕ W⁻)`. -/
private def pairL (ψ : Γ(W⁺)) (h : t + (1 : ℕ) ≤ r) :
    P.sobolevSpace r →L[ℝ] P'.sobolevSpace t :=
  P.sobolevDifferentialOperatorCLM P'
    (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) h

/-- The canonical orientation of `det ℒ_ψ`, on sections of the direct sums, is that of a compact
perturbation of the complex-linear operator `L₁` at the zero spinor. -/
private theorem
    detLineSign_gaugeFixedLinearizationCanonicalOrientation_eq_of_forall_canonicalDetLineOrientation
    (ψ : Γ(W⁺)) (h : t + (1 : ℕ) = r) {σ : SignType}
    (hσ : ∀ (hA : IsComplexLinearMap (s.pairDomainJ (j := j) P r)
          (s.pairCodomainJ hs hso hjo P' t) (s.pairL₁ hs hso hjo hA' P P' h.le).toLinearMap)
        (hAF : (s.pairL₁ hs hso hjo hA' P P' h.le).IsFredholm)
        (hB : IsCompactOperator ⇑(s.pairL hs hA' P P' ψ h.le -
          s.pairL₁ hs hso hjo hA' P P' h.le)),
      (hA.canonicalDetLineOrientation hAF hB).detLineSign = σ) :
    (s.gaugeFixedLinearizationCanonicalOrientation hs hso hjo hA' P P' ψ h).detLineSign = σ := by
  rw [s.gaugeFixedLinearizationCanonicalOrientation_eq hs hso hjo hA' P P' hA' ψ (ψ' := 0)
      (fun x v ↦ by simp) h, IsSectionElliptic.sobolevCanonicalDetLineOrientation_def]
  exact hσ _ _ _

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- The isomorphism `H^r(Λ¹ ⊕ W⁺) ≃ H^r(Λ¹) × H^r(W⁺)` is complex linear. -/
private theorem isComplexLinearMap_pairDomainEquiv :
    IsComplexLinearMap (s.pairDomainJ (j := j) P r)
      ((P₁.sobolevSpaceComplexStructure
        j.covectorSectionComplexStructure_mem_differentialOperators_zero r).prod
          (P₂.sobolevAlmostComplexStructure r))
      (s.pairDomainEquiv P₁ P₂ P r).toLinearEquiv.toLinearMap :=
  (isComplexLinearMap_iff_apply _ _ _).2 <|
    P₁.sobolevSpaceProdEquiv_sobolevSpaceComplexStructure_ofComplexModule P₂ P
      (s.variationComplexStructure_def j) _ _

/-- The isomorphism `H^t((ℝ ⊕ Λ⁺) ⊕ W⁻) ≃ H^t(ℝ ⊕ Λ⁺) × H^t(W⁻)` is complex linear. -/
private theorem isComplexLinearMap_pairCodomainEquiv :
    IsComplexLinearMap (s.pairCodomainJ hs hso hjo P' t)
      ((s.abelianCodomainJ hs P₃ hso hjo t).prod (P₄.sobolevAlmostComplexStructure t))
      (s.pairCodomainEquiv P₃ P₄ P' t).toLinearEquiv.toLinearMap :=
  (isComplexLinearMap_iff_apply _ _ _).2 <|
    P₃.sobolevSpaceProdEquiv_sobolevSpaceComplexStructure_ofComplexModule P₄ P'
      (s.gaugeFixedTargetComplexStructure_def hs hso hjo) _ _

/-- At the zero spinor the complex-linear operator `L₁` is `T₁ ⊕ D_A⁺`, on pairs of sections. -/
private theorem prodMap_sobolevSpaceProdEquiv (h : t + (1 : ℕ) ≤ r) (h' : t + 1 ≤ r)
    (u : P.sobolevSpace r) :
    ((P₁.sobolevDifferentialOperatorCLM P₃
      (s.abelianDeformationHomotopySection_mem_differentialOperators_one hs hso hjo 1) h).prodMap
        (sobolevDiracL hs h' (leviCivitaConnection I₀ X)
          (isMetricCompatible_leviCivitaConnection I₀) hA' rfl P₂ P₄))
        (P₁.sobolevSpaceProdEquiv P₂ P r u) =
      P₃.sobolevSpaceProdEquiv P₄ P' t (P.sobolevDifferentialOperatorCLM P'
        (s.gaugeFixedLinearizationHomotopySection_mem_differentialOperators_one hs hso hjo hA' 1
          (0 : Γ(W⁺))) h u) := by
  rw [P₁.sobolevSpaceProdEquiv_sobolevDifferentialOperatorCLM P₂ P P₃ P₄ P' _ h u]
  refine DFunLike.congr_fun (SquareChartPartition.continuousLinearMap_prod_ext fun θ φ ↦ ?_) _
  rw [P₁.sobolevDifferentialOperatorProdCLM_ofContMDiffSection P₂ P₃ P₄,
    gaugeFixedLinearizationHomotopySection_zero_spinor]
  simp

/-- At the zero spinor the isomorphisms with pairs of sections intertwine `L₁` and `T₁ ⊕ D_A⁺`. -/
private theorem prodMap_comp_pairDomainEquiv (h : t + (1 : ℕ) ≤ r) (h' : t + 1 ≤ r) :
    (s.abelianL₁ hs P₁ P₃ hso hjo h).prodMap
        (sobolevDiracL hs h' (leviCivitaConnection I₀ X)
          (isMetricCompatible_leviCivitaConnection I₀) hA' rfl P₂ P₄) ∘L
        (s.pairDomainEquiv P₁ P₂ P r : P.sobolevSpace r →L[ℝ] _) =
      (s.pairCodomainEquiv P₃ P₄ P' t : P'.sobolevSpace t →L[ℝ] _) ∘L
        s.pairL₁ hs hso hjo hA' P P' h :=
  ContinuousLinearMap.ext (s.prodMap_sobolevSpaceProdEquiv hs P₁ P₂ P₃ P₄ hso hjo hA' P P' h h')

/-- The two realizations of `ℒ_ψ` correspond. -/
private theorem sobolevGaugeFixedLinearizationL_comp_pairDomainEquiv (ψ : Γ(W⁺))
    (h : t + (1 : ℕ) ≤ r) :
    s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h ∘L
        (s.pairDomainEquiv P₁ P₂ P r : P.sobolevSpace r →L[ℝ] _) =
      (s.pairCodomainEquiv P₃ P₄ P' t : P'.sobolevSpace t →L[ℝ] _) ∘L
        s.pairL hs hA' P P' ψ h :=
  ContinuousLinearMap.ext
    (s.sobolevGaugeFixedLinearizationL_sobolevSpaceProdEquiv hs P₁ P₂ P₃ P₄ hA' P P' ψ h)

/-- **The canonical orientation and the orientation given by the orientation of `det T` from `j`
have the same determinant sign.** Let `x ≠ 0` be an element of the determinant line of the abelian
deformation operator `T` which lies in the orientation of `det T` given by the almost complex
structure `j` through `T₁` (`TauCeti.SpinCStructure.abelianDeformationCanonicalOrientation`). Then
the determinant sign of the canonical orientation of the gauge-fixed linearization `ℒ_ψ`, which is
transported from the complex-linear end of Taubes's homotopy, is that of the orientation of
`det ℒ_ψ` given by `x` and by the complex orientation of the Dirac operator. -/
theorem
    detLineSign_gaugeFixedLinearizationCanonicalOrientation_eq_gaugeFixedLinearizationOrientation
    (ψ : Γ(W⁺)) (h : t + (1 : ℕ) = r) {x : (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).detLine}
    (hx : x ≠ 0)
    (hox : rayOfNeZero ℝ x hx = s.abelianDeformationCanonicalOrientation hs P₁ P₃ hso hjo h) :
    (s.gaugeFixedLinearizationCanonicalOrientation hs hso hjo hA' P P' ψ h).detLineSign =
      (s.gaugeFixedLinearizationOrientation hs P₁ P₂ P₃ P₄ hA' ψ h hx).detLineSign := by
  refine
    detLineSign_gaugeFixedLinearizationCanonicalOrientation_eq_of_forall_canonicalDetLineOrientation
      s hs hso hjo hA' P P' ψ h fun hA hAF hB ↦ ?_
  rw [abelianDeformationCanonicalOrientation_def] at hox
  rw [gaugeFixedLinearizationOrientation_def]
  -- The four spaces are given, so that unification does not have to compare their instances.
  exact SeibergWitten.detLineSign_canonicalDetLineOrientation_eq_splitDetLineOrientation
    (M := P₁.sobolevSpace r) (N := P₃.sobolevSpace t) (P := P₂.sobolevSpace r)
    (Q := P₄.sobolevSpace t) (T₁ := s.abelianL₁ hs P₁ P₃ hso hjo h.le)
    (JN := s.abelianCodomainJ hs P₃ hso hjo t)
    (s.isSplitDeformation_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h)
    (P₁.continuous_sobolevSpaceComplexStructure _ r)
    ((P₂.sobolevComplexStructureL r).continuous.congr fun φ ↦
      (P₂.sobolevAlmostComplexStructure_apply φ).symm) _ _ _ hx hox hA hAF hB
    (s.pairDomainEquiv P₁ P₂ P r) (s.pairCodomainEquiv P₃ P₄ P' t)
    ((isComplexLinearMap_iff_apply _ _ _).1 (s.isComplexLinearMap_pairDomainEquiv P₁ P₂ P))
    ((isComplexLinearMap_iff_apply _ _ _).1
      (s.isComplexLinearMap_pairCodomainEquiv hs P₃ P₄ hso hjo P'))
    (s.prodMap_comp_pairDomainEquiv hs P₁ P₂ P₃ P₄ hso hjo hA' P P' h.le _)
    (s.sobolevGaugeFixedLinearizationL_comp_pairDomainEquiv hs P₁ P₂ P₃ P₄ hA' P P' ψ h.le)

end TauCeti.SpinCStructure
