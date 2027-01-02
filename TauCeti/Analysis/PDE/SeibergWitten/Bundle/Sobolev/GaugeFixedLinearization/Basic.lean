/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation.Index
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Fredholm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Elliptic
public import TauCeti.Analysis.PDE.SeibergWitten.ConjugationSign.Orientation
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Prod

/-!
# The gauge-fixed linearized Seiberg–Witten equations on Sobolev spaces

Let `X` be a closed Riemannian four-manifold with a smooth `Spinᶜ` structure `s`, let `A` be a
connection on its determinant circle bundle and `ψ` a smooth positive spinor. The gauge-fixed
linearization of the Seiberg–Witten equations at `(A, ψ)`

`ℒ_ψ (θ, φ) = (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection`) is an elliptic operator of order one. This
file studies its realization

`ℒ_ψ : H^r(Λ¹) × H^r(W⁺) → H^t(ℝ ⊕ Λ⁺) × H^t(W⁻)`, `t + 1 ≤ r`,

on pairs of a Sobolev one-form and a Sobolev spinor
(`TauCeti.SpinCStructure.sobolevGaugeFixedLinearizationL`).

The terms of order zero are linear in `ψ`, so `ℒ_{c ψ} = ℒ_0 + c (ℒ_ψ - ℒ_0)` for real `c`. Scaling
the spinor to zero is therefore a continuous path from `ℒ_ψ` to `ℒ_0`, and for `t + 1 = r` all its
operators are Fredholm. The operator `ℒ_0` is the direct sum `T ⊕ D_A⁺` of the abelian deformation
operator `T θ = (2 div θ♯, d⁺θ)` and of the Dirac operator. Hence

`ind ℒ_ψ = ind_ℝ D_A⁺ - (b₀ - b₁ + b₂⁺)`,

the expected dimension of the moduli space of solutions, and the determinant line of `ℒ_ψ` can be
oriented by orientations of the kernels and cokernels of `T` and of `D_A⁺`.

## Main definitions

* `TauCeti.SpinCStructure.sobolevAbelianDeformationL`: the operator `T : H^r(Λ¹) → H^t(ℝ ⊕ Λ⁺)`.
* `TauCeti.SpinCStructure.sobolevGaugeFixedLinearizationL`: the operator `ℒ_ψ`.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationOrientation`: the orientation of the determinant
  line of `ℒ_ψ` given by an orientation of that of `T` and the complex orientation of `D_A⁺`.

## Main results

* `TauCeti.SpinCStructure.finrank_ker_sobolevAbelianDeformationL`,
  `TauCeti.SpinCStructure.finrank_quotient_range_sobolevAbelianDeformationL`: `dim ker T = b₁` and
  `dim coker T = b₀ + b₂⁺`, which is `1 + b₂⁺` for connected `X`
  (`TauCeti.SpinCStructure.finrank_quotient_range_sobolevAbelianDeformationL_of_connectedSpace`).
* `TauCeti.SpinCStructure.isFredholm_sobolevGaugeFixedLinearizationL`: `ℒ_ψ` is Fredholm.
* `TauCeti.SpinCStructure.injective_sobolevGaugeFixedLinearizationL_iff`,
  `TauCeti.SpinCStructure.surjective_sobolevGaugeFixedLinearizationL_iff`: `ℒ_ψ` is injective or
  surjective exactly when it is on smooth sections.
* `TauCeti.SpinCStructure.exists_antilipschitzWith_sobolevGaugeFixedLinearizationL`: `ℒ_ψ` is
  bounded below if it is injective on smooth sections.
* `TauCeti.SpinCStructure.sobolevGaugeFixedLinearizationL_zero`: `ℒ_0 = T ⊕ D_A⁺`.
* `TauCeti.SpinCStructure.continuous_sobolevGaugeFixedLinearizationL_smul`: the path
  `c ↦ ℒ_{c ψ}` is continuous.
* `TauCeti.SpinCStructure.index_sobolevGaugeFixedLinearizationL`: the index of `ℒ_ψ`.
* `TauCeti.SpinCStructure.isSplitDeformation_sobolevGaugeFixedLinearizationL`: `ℒ_ψ` is a Fredholm
  deformation of `T ⊕ D_A⁺`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1.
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
local instance instIsContinuousRiemannianBundleTangentSpaceSobolevLinearization :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceSobolevLinearization :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_sobolevLinearizationModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceSobolevLinearization (x : X) :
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
local instance instTopologicalSpaceTotalSpaceNegativeSpinorDualSobolevLinearization :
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

/-! ### The abelian deformation operator -/

/-- **The abelian deformation operator on Sobolev spaces** `T : H^r(Λ¹) → H^t(ℝ ⊕ Λ⁺)`,
`T θ = (2 div θ♯, d⁺θ)`, for `t + 1 ≤ r`. -/
def sobolevAbelianDeformationL (h : t + (1 : ℕ) ≤ r) : P₁.sobolevSpace r →L[ℝ] P₃.sobolevSpace t :=
  P₁.sobolevDifferentialOperatorCLM P₃
    (s.abelianDeformationSection_mem_differentialOperators_one hs) h

/-- The operator `T` is the action on Sobolev sections of the differential operator
`TauCeti.SpinCStructure.abelianDeformationSection`. -/
theorem sobolevAbelianDeformationL_def (h : t + (1 : ℕ) ≤ r) :
    s.sobolevAbelianDeformationL hs P₁ P₃ h =
      P₁.sobolevDifferentialOperatorCLM P₃
        (s.abelianDeformationSection_mem_differentialOperators_one hs) h :=
  (rfl)

/-- On smooth one-forms the operator `T` is the abelian deformation operator. -/
@[simp]
theorem sobolevAbelianDeformationL_ofContMDiffSection (h : t + (1 : ℕ) ≤ r)
    (θ : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ, Λ¹X⟯) :
    s.sobolevAbelianDeformationL hs P₁ P₃ h (P₁.ofContMDiffSection r θ) =
      P₃.ofContMDiffSection t (s.abelianDeformationSection o hQ b hs θ) :=
  P₁.sobolevDifferentialOperatorCLM_ofContMDiffSection P₃ _ h θ

/-- The abelian deformation operator is Fredholm on Sobolev spaces. -/
theorem isFredholm_sobolevAbelianDeformationL (h : t + (1 : ℕ) = r) :
    (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).IsFredholm :=
  (s.isSectionElliptic_abelianDeformationSection hs).isFredholm_sobolevDifferentialOperatorCLM P₁ P₃
    h

section Betti

variable (om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2)))
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)

include hom in
/-- The kernel of `T : H^r(Λ¹) → H^t(ℝ ⊕ Λ⁺)` has dimension `b₁`. -/
theorem finrank_ker_sobolevAbelianDeformationL (h : t + (1 : ℕ) ≤ r) :
    finrank ℝ (s.sobolevAbelianDeformationL hs P₁ P₃ h).ker =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) :=
  ((s.isSectionElliptic_abelianDeformationSection hs).finrank_ker_sobolevDifferentialOperatorCLM
    P₁ P₃ h).trans (finrank_ker_abelianDeformationSection hs hom)

include hom in
/-- The cokernel of `T : H^(t + 1)(Λ¹) → H^t(ℝ ⊕ Λ⁺)` has dimension `b₀ + b₂⁺`. -/
theorem finrank_quotient_range_sobolevAbelianDeformationL (h : t + (1 : ℕ) = r) :
    finrank ℝ (P₃.sobolevSpace t ⧸ (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).range) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) +
        finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms om).subtype) :=
  ((s.isSectionElliptic_abelianDeformationSection hs
    ).finrank_quotient_range_sobolevDifferentialOperatorCLM P₁ P₃ h).trans
      (finrank_quotient_range_abelianDeformationSection hs hom)

include hom in
/-- On a connected manifold the cokernel of `T : H^(t + 1)(Λ¹) → H^t(ℝ ⊕ Λ⁺)` has dimension
`1 + b₂⁺`. -/
theorem finrank_quotient_range_sobolevAbelianDeformationL_of_connectedSpace [ConnectedSpace X]
    (h : t + (1 : ℕ) = r) :
    finrank ℝ (P₃.sobolevSpace t ⧸ (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).range) =
      1 + finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
        (SmoothForm.selfDualForms om).subtype) := by
  rw [s.finrank_quotient_range_sobolevAbelianDeformationL hs P₁ P₃ om hom h,
    finrank_deRhamCohomology_zero]

end Betti

/-! ### The gauge-fixed linearization -/

variable (hA' : IsConnectionForm A')

/-- **The gauge-fixed linearization of the Seiberg–Witten equations on Sobolev spaces**, at a smooth
connection `A` on the determinant circle bundle and a smooth positive spinor `ψ`: the operator

`ℒ_ψ : H^r(Λ¹) × H^r(W⁺) → H^t(ℝ ⊕ Λ⁺) × H^t(W⁻)`, `t + 1 ≤ r`,

`ℒ_ψ (θ, φ) = ((2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ)), D_A⁺ φ + (i / 2) c(θ♯) ψ)`. -/
def sobolevGaugeFixedLinearizationL (ψ : Γ(W⁺)) (h : t + (1 : ℕ) ≤ r) :
    P₁.sobolevSpace r × P₂.sobolevSpace r →L[ℝ] P₃.sobolevSpace t × P₄.sobolevSpace t :=
  P₁.sobolevDifferentialOperatorProdCLM P₂ P₃ P₄
    (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) h

/-- The operator `ℒ_ψ` is the action on pairs of Sobolev sections of the differential operator
`TauCeti.SpinCStructure.gaugeFixedLinearizationSection`. -/
theorem sobolevGaugeFixedLinearizationL_def (ψ : Γ(W⁺)) (h : t + (1 : ℕ) ≤ r) :
    s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h =
      P₁.sobolevDifferentialOperatorProdCLM P₂ P₃ P₄
        (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) h :=
  (rfl)

/-- On smooth data the operator `ℒ_ψ` is the gauge-fixed linearization
`TauCeti.SpinCStructure.gaugeFixedLinearizationSection`. -/
@[simp]
theorem sobolevGaugeFixedLinearizationL_ofContMDiffSection (ψ : Γ(W⁺)) (h : t + (1 : ℕ) ≤ r)
    (θ : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ, Λ¹X⟯) (φ : Γ(W⁺)) :
    s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h
        (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r φ) =
      (P₃.ofContMDiffSection t (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _
          (s.gaugeFixedLinearizationSection hs hA' ψ
            ((ContMDiffSection.prodLinearEquiv ℝ I₀ _ _ ∞ _ _).symm (θ, φ)))),
        P₄.ofContMDiffSection t (ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _
          (s.gaugeFixedLinearizationSection hs hA' ψ
            ((ContMDiffSection.prodLinearEquiv ℝ I₀ _ _ ∞ _ _).symm (θ, φ))))) :=
  P₁.sobolevDifferentialOperatorProdCLM_ofContMDiffSection P₂ P₃ P₄ _ h θ φ

/-- **The gauge-fixed linearization is Fredholm on Sobolev spaces.** -/
theorem isFredholm_sobolevGaugeFixedLinearizationL (ψ : Γ(W⁺)) (h : t + (1 : ℕ) = r) :
    (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h.le).IsFredholm :=
  (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
    ).isFredholm_sobolevDifferentialOperatorProdCLM P₁ P₂ P₃ P₄ h

/-- The operator `ℒ_ψ : H^r → H^t`, `t + 1 ≤ r`, is injective exactly when it is injective on smooth
sections. -/
theorem injective_sobolevGaugeFixedLinearizationL_iff (ψ : Γ(W⁺)) (h : t + (1 : ℕ) ≤ r) :
    Function.Injective (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h) ↔
      Function.Injective (s.gaugeFixedLinearizationSection hs hA' ψ) :=
  (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
    ).injective_sobolevDifferentialOperatorProdCLM_iff P₁ P₂ P₃ P₄ h

/-- The operator `ℒ_ψ : H^(t + 1) → H^t` is surjective exactly when it is surjective on smooth
sections. -/
theorem surjective_sobolevGaugeFixedLinearizationL_iff (ψ : Γ(W⁺)) (h : t + (1 : ℕ) = r) :
    Function.Surjective (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h.le) ↔
      Function.Surjective (s.gaugeFixedLinearizationSection hs hA' ψ) :=
  (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
    ).surjective_sobolevDifferentialOperatorProdCLM_iff P₁ P₂ P₃ P₄ h

/-- **The gauge-fixed linearization is bounded below** on Sobolev sections, `t + 1 = r`, if it is
injective on smooth sections: it is then injective on `H^r` by elliptic regularity, and its range is
closed since it is Fredholm. -/
theorem exists_antilipschitzWith_sobolevGaugeFixedLinearizationL (ψ : Γ(W⁺))
    (ht : t + (1 : ℕ) = r)
    (hinj : Function.Injective (s.gaugeFixedLinearizationSection hs hA' ψ)) :
    ∃ K, AntilipschitzWith K (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ ht.le) := by
  rw [sobolevGaugeFixedLinearizationL_def]
  exact (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
    ).exists_antilipschitzWith_sobolevDifferentialOperatorProdCLM P₁ P₂ P₃ P₄ ht hinj

/-- **The split end**: at the zero spinor the gauge-fixed linearization is the direct sum
`T ⊕ D_A⁺` of the abelian deformation operator and the Dirac operator. -/
theorem sobolevGaugeFixedLinearizationL_zero (h : t + (1 : ℕ) ≤ r) :
    s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' 0 h =
      (s.sobolevAbelianDeformationL hs P₁ P₃ h).prodMap
        (sobolevDiracL hs (by exact_mod_cast h : t + 1 ≤ r) (leviCivitaConnection I₀ X)
          (isMetricCompatible_leviCivitaConnection I₀) hA' rfl P₂ P₄) :=
  SquareChartPartition.continuousLinearMap_prod_ext fun θ φ ↦ by
    rw [sobolevGaugeFixedLinearizationL_ofContMDiffSection, gaugeFixedLinearizationSection_def]
    simp

/-- The gauge-fixed linearization is affine in the spinor: `ℒ_{c ψ} = ℒ_0 + c (ℒ_ψ - ℒ_0)`. -/
theorem sobolevGaugeFixedLinearizationL_smul (ψ : Γ(W⁺)) (h : t + (1 : ℕ) ≤ r) (c : ℝ) :
    s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' (c • ψ) h =
      s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' 0 h +
        c • (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h -
          s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' 0 h) :=
  P₁.sobolevDifferentialOperatorProdCLM_add_smul_sub P₂ P₃ P₄ _ _ _ h <| by
    simp only [gaugeFixedLinearizationSection_def, gaugeFixedPotentialSection_smul,
      gaugeFixedPotentialSection_zero, add_zero, add_sub_cancel_left]

/-- Scaling the spinor is a continuous path of operators `c ↦ ℒ_{c ψ}`. -/
theorem continuous_sobolevGaugeFixedLinearizationL_smul (ψ : Γ(W⁺)) (h : t + (1 : ℕ) ≤ r) :
    Continuous fun c : ℝ ↦ s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' (c • ψ) h := by
  simp_rw [s.sobolevGaugeFixedLinearizationL_smul hs P₁ P₂ P₃ P₄ hA' ψ h]
  fun_prop

/-- **The gauge-fixed linearization is a Fredholm deformation of `T ⊕ D_A⁺`**, where `D_A⁺` is
complex linear: the operators on the segment from `T ⊕ D_A⁺` to `ℒ_ψ` are the linearizations
`ℒ_{c ψ}`. -/
theorem isSplitDeformation_sobolevGaugeFixedLinearizationL (ψ : Γ(W⁺)) (h : t + (1 : ℕ) = r) :
    SeibergWitten.IsSplitDeformation (s.sobolevAbelianDeformationL hs P₁ P₃ h.le)
      (sobolevDiracL hs (by exact_mod_cast h.le : t + 1 ≤ r) (leviCivitaConnection I₀ X)
        (isMetricCompatible_leviCivitaConnection I₀) hA' rfl P₂ P₄)
      (P₂.sobolevAlmostComplexStructure r) (P₄.sobolevAlmostComplexStructure t)
      (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h.le) where
  isFredholm_left := s.isFredholm_sobolevAbelianDeformationL hs P₁ P₃ h
  isFredholm_right := isFredholm_sobolevDiracL hs rfl P₂ P₄ (leviCivitaConnection I₀ X)
    (isMetricCompatible_leviCivitaConnection I₀) hA' (by exact_mod_cast h)
  isComplexLinearMap := isComplexLinearMap_sobolevDiracL hs _ (leviCivitaConnection I₀ X)
    (isMetricCompatible_leviCivitaConnection I₀) hA' rfl P₂ P₄
  isFredholm_segment c _ := by
    rw [← s.sobolevGaugeFixedLinearizationL_zero hs P₁ P₂ P₃ P₄ hA' h.le,
      ← s.sobolevGaugeFixedLinearizationL_smul hs P₁ P₂ P₃ P₄ hA' ψ h.le c]
    exact s.isFredholm_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' (c • ψ) h

/-- **The index of the gauge-fixed linearization** of the Seiberg–Witten equations is
`ind_ℝ D_A⁺ - (b₀ - b₁ + b₂⁺)`, on a closed four-manifold oriented by its `Spinᶜ` structure. Here
`ind_ℝ D_A⁺` is the real index of the Dirac operator, and `b₂⁺` is the dimension of the space of
harmonic self-dual two-forms. -/
theorem index_sobolevGaugeFixedLinearizationL (ψ : Γ(W⁺))
    (om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2)))
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    (h : t + (1 : ℕ) = r) :
    (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h.le).index =
      (sobolevDiracL hs (by exact_mod_cast h.le : t + 1 ≤ r) (leviCivitaConnection I₀ X)
          (isMetricCompatible_leviCivitaConnection I₀) hA' rfl P₂ P₄).index -
        (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) -
          finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
            finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
              (SmoothForm.selfDualForms om).subtype)) := by
  rw [(s.isSplitDeformation_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h).index_eq_add,
    ContinuousLinearMap.index_eq_finrank_sub,
    s.finrank_ker_sobolevAbelianDeformationL hs P₁ P₃ om hom h.le,
    s.finrank_quotient_range_sobolevAbelianDeformationL hs P₁ P₃ om hom h]
  push_cast
  ring

/-! ### The orientation of the determinant line -/

/-- **The orientation of the gauge-fixed linearization.** The orientation of the determinant line of
`ℒ_ψ : H^(t + 1) → H^t` given by an element `x ≠ 0` of the determinant line of the abelian
deformation operator `T` and by the complex orientation of the Dirac operator `D_A⁺`: these orient
the determinant line of `ℒ_0 = T ⊕ D_A⁺`, and the orientation is transported along `c ↦ ℒ_{c ψ}`.
Since `dim ker T = b₁` and `dim coker T = b₀ + b₂⁺`
(`TauCeti.SpinCStructure.finrank_ker_sobolevAbelianDeformationL`,
`TauCeti.SpinCStructure.finrank_quotient_range_sobolevAbelianDeformationL`), the element `x` is a
homology orientation of `X`, through the identification of `det T` with
`det H¹(X) ⊗ (det (H⁰(X) × H⁺))^*`
(`TauCeti.SpinCStructure.sobolevAbelianDeformationDeRhamDetLineEquiv`). -/
def gaugeFixedLinearizationOrientation (ψ : Γ(W⁺)) (h : t + (1 : ℕ) = r)
    {x : (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).detLine} (hx : x ≠ 0) :
    Module.Ray ℝ (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h.le).detLine :=
  SeibergWitten.splitDetLineOrientation
    (s.isSplitDeformation_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h) hx

/-- The orientation of `ℒ_ψ` is the orientation from the split end `T ⊕ D_A⁺`
(`TauCeti.SeibergWitten.splitDetLineOrientation`). In particular
`TauCeti.SeibergWitten.splitDetLineOrientation_units_smul` applies: opposite orientations of
`det T` give opposite orientations. -/
theorem gaugeFixedLinearizationOrientation_def (ψ : Γ(W⁺)) (h : t + (1 : ℕ) = r)
    {x : (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).detLine} (hx : x ≠ 0) :
    s.gaugeFixedLinearizationOrientation hs P₁ P₂ P₃ P₄ hA' ψ h hx =
      SeibergWitten.splitDetLineOrientation
        (L := s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h.le)
        (s.isSplitDeformation_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h) hx :=
  (rfl)

end TauCeti.SpinCStructure
